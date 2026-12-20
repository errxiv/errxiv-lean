import Capacity
import Crosswalk
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
open Finset SmallP
namespace RangeCert
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ)

def basis (i : I) : I → ℝ := Pi.single i 1
def cost (x : I → ℝ) (s : Finset I) := ∑ i ∈ s, |x i|
def signedSum (s : Finset I) (c : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i ∈ s,c i * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
def ratio := ∀ x, A x = 0 → ∀ s : Finset I, s.card ≤ k → cost x s ≤ r * cost x sᶜ
def agrees (s : Finset I) (c : I → ℝ) (w : F →ₗ[ℝ] ℝ) :=
  ∀ i ∈ s, w (A (basis i)) = c i
def cert (s : Finset I) (c : I → ℝ) :=
  ∃ w : F →ₗ[ℝ] ℝ, agrees A s c w ∧ ∀ i ∈ sᶜ, |w (A (basis i))| ≤ r
def cube := ∀ s : Finset I, s.card ≤ k → ∀ c : I → ℝ, (∀ i ∈ s, |c i| ≤ 1) → cert A r s c
def signs := ∀ s : Finset I, s.card ≤ k → ∀ c : I → ℝ, (∀ i ∈ s, |c i| = 1) → cert A r s c
def rsp := ∀ s : Finset I, s.card ≤ k → ∀ c : I → ℝ, (∀ i ∈ s, |c i| = 1) →
  ∃ w : F →ₗ[ℝ] ℝ, agrees A s c w ∧ ∀ i ∈ sᶜ, |w (A (basis i))| < 1

omit [Fintype I] [DecidableEq I] in
theorem factor (f : (I → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x, A x = 0 → f x = 0) :
    ∃ w : F →ₗ[ℝ] ℝ, ∀ x, w (A x) = f x := by
  let u := A.toLinearMap
  have v : LinearMap.ker u ≤ LinearMap.ker f := fun x hx => h x hx
  let g := ((LinearMap.ker u).liftQ f v).comp u.quotKerEquivRange.symm.toLinearMap
  obtain ⟨w,b⟩ := g.exists_extend
  refine ⟨w,fun x => ?_⟩
  have t := LinearMap.congr_fun b (u.rangeRestrict x)
  change w (A x) = (LinearMap.ker u).liftQ f v
    (u.quotKerEquivRange.symm ⟨u x,_⟩) at t
  rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,
    Submodule.liftQ_apply] at t
  exact t

omit [Fintype I] [DecidableEq I] in
theorem bounded (s : Finset I) (c x : I → ℝ) (p : ∀ i ∈ s, |c i| ≤ 1) :
    signedSum s c x ≤ cost x s := by
  apply sum_le_sum
  intro i hi
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (p i hi))

theorem extend (p : 0 ≤ r) (a : ratio A k r) (s : Finset I) (b : s.card ≤ k)
    (c : I → ℝ) (e : ∀ i ∈ s, |c i| ≤ 1) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, (∀ x, A x = 0 → g x = signedSum s c x) ∧
    ∀ x, |g x| ≤ r * cost x sᶜ := by
  let f := (signedSum s c).toPMap (LinearMap.ker A.toLinearMap)
  let N := fun x => r * cost x sᶜ
  have hm (t : ℝ) (h : 0 < t) (x : I → ℝ) : N (t • x) = t * N x := by
    simp only [N,cost,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h,← mul_sum]
    ring
  have ha (x y : I → ℝ) : N (x+y) ≤ N x + N y := by
    unfold N cost
    rw [← mul_add,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => abs_add_le (x i) (y i)) p
  have hf (x : f.domain) : f x ≤ N x := (bounded s c x e).trans (a x x.property s b)
  obtain ⟨g,eq,le⟩ := exists_extension_of_le_sublinear f N hm ha hf
  refine ⟨g,fun x h => eq ⟨x,h⟩,fun x => abs_le.mpr ⟨?_,le x⟩⟩
  have u := le (-x)
  simp only [N,cost,map_neg,Pi.neg_apply,abs_neg] at u
  exact neg_le.mp u

theorem full (p : 0 ≤ r) : ratio A k r → cube A k r := by
  intro h s b c e
  obtain ⟨g,eq,le⟩ := extend A k r p h s b c e
  obtain ⟨w,t⟩ := factor A (signedSum s c - g) (fun x hx => by simp [eq x hx])
  refine ⟨w,?_,?_⟩
  · intro i hi
    have a := le (basis i)
    simp [cost,basis,Pi.single_apply,apply_ite abs,hi] at a
    change g (basis i) = 0 at a
    rw [t,LinearMap.sub_apply,a,sub_zero]
    simp [signedSum,basis,Pi.single_apply,hi]
  · intro i hi
    have a := le (basis i)
    have u := mem_compl.mp hi
    rw [t,LinearMap.sub_apply,show signedSum s c (basis i) = 0 by
      simp [signedSum,basis,Pi.single_apply,u],zero_sub,abs_neg]
    simpa [cost,basis,Pi.single_apply,apply_ite abs,u] using a
end
end RangeCert
