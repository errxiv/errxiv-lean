import Pivot
open Finset
namespace Pivot
noncomputable section
variable {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : Finset I) (S : Set (I → E))

def cap := ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ S, ∀ i ∈ s, ‖v i‖^2 ≤ K
def pivots := ∃ D : ℝ, 0 < D ∧ ∀ v ∈ S, residual s v D
def stable := ∃ D : ℝ, 0 < D ∧ ∀ v ∈ S, ∀ a, (∑ i ∈ s, (a i)^2) ≤ D * ‖sumV s v a‖^2
def coordinate := ∃ D : ℝ, 0 < D ∧ ∀ v ∈ S, ∀ a, ∀ i ∈ s, (a i)^2 ≤ D * ‖sumV s v a‖^2
def leaveOut := ∃ D : ℝ, 0 < D ∧ ∀ v ∈ S, ∀ i ∈ s, ∀ a, 1 ≤ D * ‖v i + sumV (s.erase i) v a‖^2

theorem combine (h : cap s S) : pivots s S → stable s S := by
  obtain ⟨K,hk,b⟩ := h
  rintro ⟨D,hd,t⟩
  exact ⟨price K D s.card,positive hk hd _,fun v hv a => peel s v a hk hd (b v hv) (t v hv)⟩

omit [LinearOrder I] in
theorem one : stable s S → coordinate s S := by
  rintro ⟨D,p,t⟩
  refine ⟨D,p,fun v hv a i hi => ?_⟩
  exact (single_le_sum (f:=fun j => (a j)^2) (fun _ _ => sq_nonneg _) hi).trans (t _ hv a)

theorem erase : coordinate s S → leaveOut s S := by
  rintro ⟨D,p,t⟩
  refine ⟨D,p,?_⟩
  intro v hv i hi a
  let b := fun j => if j = i then (1:ℝ) else a j
  have e : sumV s v b = v i + sumV (s.erase i) v a := by
    rw [sumV,← sum_erase_add _ _ hi,add_comm,show b i = 1 by simp [b],one_smul]
    congr 1
    exact sum_congr rfl fun j hj => by simp [b,(mem_erase.mp hj).1]
  have z := t v hv b i hi
  rw [e,show b i = 1 by simp [b],one_pow] at z
  exact z

theorem before : leaveOut s S → pivots s S := by
  rintro ⟨D,p,t⟩
  refine ⟨D,p,?_⟩
  intro v hv i hi a
  let b := fun j => if j < i then a j else 0
  have e : sumV (s.erase i) v b = sumV (earlier s i) v a := by
    have u : earlier s i = (s.erase i).filter (· < i) := by
      ext j
      simp only [earlier,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨h.2.ne,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rw [u,sumV,sumV,sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : j < i <;> simp [b,h]
  rw [← e]
  exact t _ hv i hi b

omit [LinearOrder I] in
theorem allWithoutCap : coordinate s S → stable s S := by
  rintro ⟨D,p,t⟩
  refine ⟨(s.card+1)*D,by positivity,fun v hv a => ?_⟩
  have h := sum_le_sum (t v hv a)
  rw [sum_const,nsmul_eq_mul] at h
  linarith [mul_nonneg p.le (sq_nonneg ‖sumV s v a‖)]

theorem recover : leaveOut s S → coordinate s S := by
  rintro ⟨D,p,t⟩
  refine ⟨D,p,?_⟩
  intro v hv a i hi
  have eq : sumV s v a = a i • v i + sumV (s.erase i) v a := by
    rw [sumV,← sum_erase_add _ _ hi,add_comm];rfl
  rw [eq]
  exact shift _ _ _ a _ D p (t v hv i hi)

theorem joint : pivots s S ∧ cap s S → stable s S :=
  fun h => combine s S h.2 h.1

end
end Pivot
