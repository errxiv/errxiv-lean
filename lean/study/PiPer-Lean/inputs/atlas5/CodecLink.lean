import NativeMetric
import Lifting
open scoped RealInnerProductSpace
open RealSpace
namespace Pullback
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (d : Codec E H) (k : ℝ)
def paired := ∀ x y, ⟪d.A x,y⟫ = k*⟪x,d.S y⟫
def scaledAdjoint := ∃ a : ℝ, 0 < a ∧ paired d a
def asPair (h : paired d k) : Pair E H where
  L := d.A
  R := k • d.S
  adj x y := by rw [LinearMap.smul_apply,real_inner_smul_right,h]
def flipPair (u : Pair E H) : Pair H E where
  L := u.R
  R := u.L
  adj x y := by rw [real_inner_comm,← u.adj,real_inner_comm]

theorem born : nativeLip d → scaledAdjoint d := by
  intro h
  obtain ⟨o,c,p,r⟩ := (metric d).mp h
  have ip (x z : E) : ⟪d.A x,d.A z⟫ = c^2*⟪x,z⟫ := by
    have f := congrArg (fun a : ℝ => a^2) (r (x+z))
    dsimp only at f
    rw [map_add,norm_add_sq_real,r x,r z,mul_pow c ‖x+z‖,norm_add_sq_real] at f
    linarith
  refine ⟨c^2,pow_pos p _,fun x y => ?_⟩
  rw [real_inner_comm,← shortOrth d o,real_inner_comm]
  exact ip x (d.S y)

theorem lengthSq (h : paired d k) (x : E) : ‖d.A x‖^2 = k*‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,h,d.left,real_inner_self_eq_norm_sq]

theorem back : scaledAdjoint d → nativeLip d := by
  rintro ⟨c,p,h⟩
  apply native
  · apply (equivalent d).mpr
    intro y x
    rw [real_inner_comm,h,real_inner_comm (d.A x) y,h]
    change c*⟪x,d.S (d.A (d.S y))⟫ = _
    rw [d.left]
  · refine ⟨Real.sqrt c,Real.sqrt_pos.mpr p,fun x => ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow,Real.sq_sqrt p.le,lengthSq d c h]

theorem characterization : nativeLip d ↔ scaledAdjoint d := ⟨born d,back d⟩

theorem fixedScale (h : paired d k) : Lift.tight (flipPair (asPair d k h)) k := by
  intro x
  change (k • d.S) (d.A x) = _
  rw [LinearMap.smul_apply,d.left]

theorem available [Nontrivial E] (h : paired d k) : RealSpace.Contract (asPair d k h) ↔ k ≤ 1 := by
  constructor
  · intro t
    obtain ⟨x,p⟩ := exists_ne (0:E)
    have a : ‖d.A x‖ ≤ ‖x‖ := t x
    have e := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [lengthSq d k h] at e
    exact le_of_mul_le_mul_right (e.trans_eq (one_mul _).symm) (pow_pos (norm_pos_iff.mpr p) _)
  · intro t x
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖d.A x‖^2 ≤ _
    rw [lengthSq d k h]
    exact mul_le_of_le_one_left (sq_nonneg _) t

def fromLift (u : Pair H E) (p : 0 < k) (a : Lift.tight u k) : Codec E H where
  A := u.R
  S := k⁻¹ • u.L
  left x := by rw [LinearMap.smul_apply,a,inv_smul_smul₀ p.ne']

theorem rebuilt (u : Pair H E) (p : 0 < k) (a : Lift.tight u k) :
    paired (fromLift k u p a) k := by
  intro x y
  change ⟪u.R x,y⟫ = k*⟪x,(k⁻¹ • u.L) y⟫
  rw [LinearMap.smul_apply,real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul,
    real_inner_comm,← u.adj,real_inner_comm]

theorem transfer (u : Pair H E) (p : 0 < k) (a : Lift.tight u k) :
    nativeFirm (fromLift k u p a) :=
  (allNative _).mp (back _ ⟨k,p,rebuilt k u p a⟩)

theorem noScale [Nontrivial E] (h : paired d k) :
    Preserve (asPair d k h) ↔ k ≤ 1 := by
  rw [← available d k h]
  exact ⟨fun t => recover _ (gramBound _ (testIdentity _ t)),preserve _⟩
end
end Pullback
