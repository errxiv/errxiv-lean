import GaugeModel
open Finset Sparse RangeCert WeakSpark
namespace GaugeModel
noncomputable section
variable (a b : ℝ)
theorem last (x : X) (e : A a b x = 0) (p : x ≠ 0) : x 2 ≠ 0 :=
  fun eq => p ((form a b x e).trans (by rw [eq,zero_smul]))

theorem light (pa : 1 ≤ a) : limit (A a b) 1 := by
  intro x e p
  have h := last a b x e p
  have t : x 0 = x 2 * a := congrFun (form a b x e) 0
  have u : ({0,2} : Finset (Fin 3)) ⊆ supp x := by
    simp [insert_subset_iff,Sparse.mem,t,h,show a ≠ 0 by linarith]
  exact le_trans (by decide) (card_le_card u)

theorem identify (pa : 1 ≤ a) (pb : 0 ≤ b) :
    SmallP.injective (A a b) 1 ↔ 0 < b := by
  rw [← SmallP.sparkRule]
  constructor
  · intro h
    by_contra! q
    have zero := le_antisymm q pb
    have t : supp (v a b) ⊆ ({0,2} : Finset (Fin 3)) := by
      intro i hi
      have ne := (Sparse.mem _ _).mp hi
      fin_cases i
      · decide
      · exact False.elim (ne ((coord a b).2.1.trans zero))
      · decide
    have s := h (v a b) (kernel a b) (nz a b)
    exact (not_le.mpr s) ((card_le_card t).trans (by decide))
  intro q x e ne
  have h := last a b x e ne
  have t : x 0 = x 2*a := congrFun (form a b x e) 0
  have u : x 1 = x 2*b := congrFun (form a b x e) 1
  have all : supp x = univ := by
    ext i
    rw [Sparse.mem,iff_true_intro (mem_univ i),iff_true]
    fin_cases i
    · exact t.symm ▸ mul_ne_zero h (by linarith : a ≠ 0)
    · exact u.symm ▸ mul_ne_zero h q.ne'
    · exact h
  rw [all];decide

theorem zero : ¬limit (A 0 0) 1 := by
  intro h
  have s : supp (v 0 0) ⊆ ({2} : Finset (Fin 3)) := by
    intro i hi
    have ne := (Sparse.mem _ _).mp hi
    fin_cases i
    · exact False.elim (ne (coord 0 0).1)
    · exact False.elim (ne (coord 0 0).2.1)
    · decide
  have p := h (v 0 0) (kernel 0 0) (nz 0 0)
  exact (not_lt.mpr p) ((card_le_card s).trans_lt (by decide))

def realizes (p w i l : Bool) := ∃ M : Sensor, Function.Surjective M ∧
  (rsp M 1 ↔ p) ∧ (optimal M 1 ↔ w) ∧ (SmallP.injective M 1 ↔ i) ∧ (limit M 1 ↔ l)

theorem model (pa : 1 ≤ a) (pb : 0 ≤ b) (ub : b ≤ 1) (p w i : Bool)
    (ep : a < 1+b ↔ p) (ew : a ≤ 1+b ↔ w) (ei : 0 < b ↔ i) :
    realizes p w i true := by
  refine ⟨A a b,onto a b,(strictBound a b pa pb ub).trans ep,?_,
    (identify a b pa pb).trans ei,by simp [light a b pa]⟩
  rw [← weak,threshold a b pa pb ub 1 zero_le_one,one_mul,ew]

theorem exactly (p w i l : Bool) : realizes p w i l ↔
    ((p → w ∧ i) ∧ (w → l) ∧ (i → l)) := by
  constructor
  · rintro ⟨M,_,e,f,g,h⟩
    rw [← e,← f,← g,← h]
    exact ⟨fun u => ⟨lower _ _ u,positiveRange _ _ u⟩,minimal _ _,strong _ _⟩
  · intro h
    cases p <;> cases w <;> cases i <;> cases l <;> simp at h ⊢
    · have o : ¬optimal (A 0 0) 1 := fun u => zero (minimal _ _ u)
      have j : ¬SmallP.injective (A 0 0) 1 := fun u => zero (strong _ _ u)
      have f : ¬rsp (A 0 0) 1 := fun u => o (lower _ _ u)
      exact ⟨A 0 0,onto 0 0,by simp [f],by simp [o],by simp [j],by simp [zero]⟩
    · apply model 2 0 <;> norm_num
    · apply model 4 1 <;> norm_num
    · apply model 1 0 <;> norm_num
    · apply model 2 1 <;> norm_num
    · apply model 1 1 <;> norm_num
end
end GaugeModel
