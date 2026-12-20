import EdgeGeometry
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace PaperLab.Edge
open ComplexCert
noncomputable section

def dual (s r u : ℝ) : Y →ₗ[ℂ] ℂ where
  toFun y := y 0 * (r:ℂ) / s + y 1 * (u:ℂ) / s
  map_add' y w := by simp;ring
  map_smul' c y := by simp;ring

def row (r u t : ℝ) : J → ℝ := ![r,u,-(r*t + u*(1-t))]
theorem reads (s r u t : ℝ) (nz : s ≠ 0) : realRow (columns s t) (row r u t) := by
  have z : (s:ℂ) ≠ 0 := by exact_mod_cast nz
  refine ⟨dual s r u,fun i => ?_⟩
  fin_cases i <;> simp [row,columns,pair,dual,last,show (⟨2,by decide⟩:J)=2 by rfl] <;>
    field_simp
  ring

theorem affordable (s t : ℝ) (nz : s ≠ 0) (v : t^2+(1-t)^2=4)
    (e q : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q) (p : 1 ≤ q+2*e) :
    paperNear (columns s t) S x e q := by
  let b := min e (1/2)
  have a : 0 ≤ b := le_min he (by norm_num)
  have r : b ≤ e := min_le_left _ _
  have l : b ≤ 1/2 := min_le_right _ _
  have k : (1-q)/2 ≤ b := le_min (by linarith) (by linarith)
  let y := 1-b*t/2
  let z := 1-b*(1-t)/2
  have price : y*t+z*(1-t) = 1-2*b := by
    unfold y z
    linarith [congrArg (fun u : ℝ => b*u) v]
  refine ⟨row y z t,reads _ _ _ _ nz,?_,?_⟩
  · have err : (y-1)^2+(z-1)^2=b^2 := by
      unfold y z
      linarith [congrArg (fun u : ℝ => b^2*u) v]
    rw [Noisy.norm2,Orders.E,S,sum_pair (by decide : (0:J) ≠ 1)]
    norm_num [x,Fused.sign,row]
    rw [err,Real.sqrt_sq_eq_abs,abs_of_nonneg a];exact r
  · intro i hi
    have f : i = 2 := by fin_cases i <;> simp [S] at *
    subst i
    rw [row,last,abs_neg,price,abs_of_nonneg (by linarith : 0 ≤ 1-2*b)]
    linarith

def t0 := (1+Real.sqrt 7)/2
theorem shape : t0^2+(1-t0)^2=4 ∧ t0 ≤ 2 ∧ -1 ≤ t0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have z := Real.sqrt_nonneg 7
  unfold t0
  refine ⟨by linarith,?_,by linarith⟩
  nlinarith

def full (e q : ℝ) :=
  ∀ (I F : Type) [Fintype I] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : I → F) (S : Finset I) (x : I → ℝ),
    (∀ i ∉ S, x i = 0) → inverseOn a S 2 → cross a S 1 →
    paperNear a S x e q → unique a (fun i => x i)

theorem sharp (e q : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q) : full e q ↔ q + 2*e < 1 := by
  constructor
  · intro h
    by_contra! fail
    obtain ⟨v,u,l⟩ := shape
    let s := Threshold.alpha
    have eq : s^2 = 1/2 := Threshold.half
    have nz : s ≠ 0 := Threshold.alphaNZ
    have z : ∀ i ∉ S, x i = 0 := by
      intro i hi
      fin_cases i <;> simp [x,S,last] at *
    have inv := good s t0 (by norm_num : (0:ℝ) ≤ 2) (by rw [eq];norm_num)
    have g : cross (columns s t0) S 1 := by
      apply off
      rw [v,eq,show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    exact tie s t0 u l (h _ _ _ S x z inv g (affordable s t0 nz v e q he hq fail))
  · intro gap I F _ _ _ a T y cy inv cross cert
    exact wider a T (fun i hi => by simp [cy i hi]) (by norm_num)
      ((inverseTranslation a T _).mp inv) cross (translateCert a T cert) (by simpa using gap)

end
end PaperLab.Edge
