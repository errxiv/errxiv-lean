import Risk
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight JointLocal JointLocal.Atom
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

theorem viaGram (g : good M x) : risk M x 2 := by
  intro h z bad
  let v := norm2 (supp x) h
  have vp : 0 ≤ v := Noisy.nonneg _ _
  obtain ⟨w,eq,c⟩ := correct M x g.1 g.2 h
  have u := payTail M x h z w c
  have ev : (∑ i ∈ supp x, h i * w (a M i)) = v^2 := by
    unfold v
    rw [Noisy.square,E]
    exact sum_congr rfl fun i hi => by rw [eq i hi,sq]
  rw [ev,abs_of_nonneg (sq_nonneg _)] at u
  rcases vp.eq_or_lt with zero|pos
  · exact zero.ge.trans (mul_nonneg (by norm_num) (abs_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left bad (show (0:ℝ) ≤ 2 by norm_num))
  exact le_of_mul_le_mul_right (by linarith) pos

omit [Fintype I] [DecidableEq I] in
theorem two_le_one (h : I → ℝ) (s : Finset I) : norm2 s h ≤ cost h s := by
  have pos : 0 ≤ cost h s := sum_nonneg fun _ _ => abs_nonneg _
  rw [norm2,Real.sqrt_le_iff]
  refine ⟨pos,?_⟩
  rw [sq (cost h s),cost,mul_sum,E]
  apply sum_le_sum
  intro i hi
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f:=fun j => |h j|) (fun _ _ => abs_nonneg _) hi) (abs_nonneg _)

theorem viaGlobal {k : ℕ} (size : (supp x).card ≤ k) (w : optimal M k) : risk M x 1 := by
  intro h z bad
  have m := (RangeCert.weak M k).mpr w h z (supp x) size
  rw [tail] at bad
  rw [one_mul] at *
  exact (two_le_one _ _).trans (m.trans bad)

omit [DecidableEq I] in
theorem viaSingle {i : I} (size : supp x = {i}) : risk M x 1 := by
  intro h _ _
  have nz : x i ≠ 0 := (Sparse.mem x i).mp (by simp [size])
  have f : |sign (x i)| = 1 := by
    rcases lt_or_gt_of_ne nz with a|a
    · simp [sign,a]
    · simp [sign,a,not_lt.mpr a.le]
  have eq : slope x h = sign (x i) * h i := by
    rw [slope,sum_eq_single i]
    · intro j _ n
      have v : x j = 0 := by
        by_contra u
        have mem := (Sparse.mem x j).mpr u
        simp [size,n] at mem
      simp [v,sign]
    · simp
  simp [eq,size,norm2,E,Real.sqrt_sq_eq_abs,abs_mul,f]

theorem singleExact {i : I} (size : supp x = {i}) :
    approximate M x ↔ strictDual M x := by
  refine ⟨?_,necessary M x⟩
  rintro ⟨e,q,he,hq,gap,n⟩
  exact guarantee M x n he hq (viaSingle M x size) (by linarith)

end
end PaperLab
