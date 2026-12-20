import Nonconvex
import Compression
open Sparse
namespace SmallP
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)
theorem reverseRule {p : ℝ} (hp : 0 < p) : exactP A k p → null A k p := by
  intro h x hx ne s hs
  let u := fun i => if i ∈ s then -x i else 0
  let v := fun i => if i ∈ s then 0 else x i
  have same : v-u = x := by ext i;by_cases m : i ∈ s <;> simp [u,v,m]
  have sub : supp u ⊆ s := by
    intro i hi
    by_contra bad
    exact (Sparse.mem u i).mp hi (by simp [u,bad])
  have eq : A v = A u := sub_eq_zero.mp (by rw [← map_sub,same,hx])
  have diff : v ≠ u := fun t => ne (by rw [← same,t,sub_self])
  have val := h _ ((Finset.card_le_card sub).trans hs) v eq diff
  have a : mass p u Finset.univ = mass p x s := by
    rw [mass,← Finset.sum_subset (Finset.subset_univ s)
      (fun i _ n => by simp [u,n,Real.zero_rpow hp.ne'])]
    exact Finset.sum_congr rfl (fun i hi => by simp [u,hi])
  have b : mass p v Finset.univ = mass p x sᶜ := by
    rw [mass,← Finset.sum_subset (Finset.subset_univ sᶜ)
      (fun i _ n => by simp [v,show i ∈ s from by simpa using n,Real.zero_rpow hp.ne'])]
    exact Finset.sum_congr rfl (fun i hi => by simp [v,Finset.mem_compl.mp hi])
  rw [a,b] at val
  exact val

theorem nullClassification {p : ℝ} (hp : 0 < p) (p1 : p ≤ 1) :
    exactP A k p ↔ null A k p := ⟨reverseRule A k hp,uniqueRule A k hp p1⟩

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (B : (I → ℝ) →L[ℝ] E)
def col (i : I) := B (Pi.single i 1)
theorem supportSum (x : I → ℝ) : Orders.W (col B) x (supp x) = B x := by
  have u : (∑ i ∈ supp x, x i • (Pi.single i 1 : I → ℝ)) = x := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Sparse.mem]
    by_cases h : x j = 0 <;> simp [h]
  unfold Orders.W col
  simp_rw [← map_smul]
  rw [← map_sum,u]

theorem fromRip {m : ℕ} {δ : ℝ} (hm : 2*k ≤ m) (hd : δ < 1)
    (h : Orders.RIP (col B) m δ) : spark B k := by
  intro x hx ne
  by_contra! bad
  have b := ((Orders.windowsRule _ _ _).mp h).2 (supp x) (bad.trans hm) x
  change B x = 0 at hx
  rw [supportSum,hx,norm_zero,zero_pow (by decide : 2 ≠ 0)] at b
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  change x j ≠ 0 at hj
  have pos : 0 < Orders.E x (supp x) := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨j,(Sparse.mem x j).mpr hj,sq_pos_of_ne_zero hj⟩
  exact not_le.mpr (mul_pos (sub_pos.mpr hd) pos) b

theorem corollary {δ : ℝ} (hd : δ < 1) (h : Orders.RIP (col B) (2*k+1) δ) :
    eventualExact B k :=
  earlyRule B k (powers B k (uniformMargin B k (fromRip k B (by omega) hd h)))
end
end
end SmallP
