import JointNine
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
namespace Boundary
open Short
def read (r : ℝ) : H →ₗ[ℝ] ℝ where
  toFun z := r * (z 0 + z 1)
  map_add' z w := by simp; ring
  map_smul' c z := by simp; ring

theorem fit (e q : ℝ) (p : 0 ≤ e) (u : 0 ≤ q) (t : 1 ≤ q+e) :
    near (B 2) x e q := by
  let r := min q 1
  have a₀ : 0 ≤ r := le_min u zero_le_one
  have b : r ≤ q := min_le_left _ _
  have c : r ≤ 1 := min_le_right _ _
  have d : 1-e ≤ r := le_min (by linarith) (by linarith)
  refine ⟨read r,?_,?_⟩
  · have h : read r (a (B 2) 0) = r := by
      norm_num [read,a,B,readout,basis,Pi.single_apply,show (2:Fin 3) ≠ 0 by decide]
    simp only [members,norm2,E,sum_singleton,Real.sqrt_sq_eq_abs,h]
    norm_num [x,Fused.sign,abs_le]
    constructor <;> linarith
  · intro i hi
    rw [members,mem_singleton] at hi
    have h : read r (a (B 2) i) = -r := by
      fin_cases i <;> norm_num [read,a,B,readout,basis,Pi.single_apply,show (2:Fin 3) ≠ 0 by decide,
        show (2:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
        show (⟨2,by decide⟩:Fin 3)=2 by rfl] at *
    rwa [h,abs_neg,abs_of_nonneg a₀]

def universalGap (e q : ℝ) :=
    ∀ (I F : Type) [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (y : I → ℝ),
      (supp y).card ≤ k → optimal A k → near A y e q → strictDual A y

theorem sharp (e q : ℝ) (p : 0 ≤ e) (u : 0 ≤ q) :
    universalGap e q ↔ q+e < 1 := by
  constructor
  · intro h
    by_contra! no
    exact fails (h _ _ (B 2) 1 x small allweak (fit e q p u no))
  · intro g I F _ _ _ _ A k y s l n
    exact lift A k y s l p u g n

theorem failure (e q : ℝ) (p : 0 ≤ e) (u : 0 ≤ q) (t : 1 ≤ q+e) :
    optimal (B 2) 1 ∧ SmallP.injective (B 2) 1 ∧ good (B 2) x ∧
    near (B 2) x e q ∧ ¬ strictDual (B 2) x :=
  ⟨allweak,inj 2 (by norm_num),gram 2 (by norm_num) (by norm_num),fit e q p u t,fails⟩
end Boundary
end
end CompleteEight
