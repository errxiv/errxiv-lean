import Repair
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Noise
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

def boundedBy (w : F →ₗ[ℝ] ℝ) (B : ℝ) := ∀ z, |w z| ≤ ‖z‖ * B

def weighted (e q B : ℝ) (z : (I → ℝ) × F) := envelope x e q z.1 + ‖z.2‖ * B

theorem hom (e q B : ℝ) (t : ℝ) (p : 0 < t) (z : (I → ℝ) × F) :
    weighted x e q B (t • z) = t * weighted x e q B z := by
  simp only [weighted,envelope,Prod.smul_fst,Prod.smul_snd,scaleNorm,scaleTail,norm_smul,
    Real.norm_eq_abs,abs_of_pos p]
  ring

omit [InnerProductSpace ℝ F] in
theorem subadd {e q B : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hb : 0 ≤ B)
    (v z : (I → ℝ) × F) :
    weighted x e q B (v+z) ≤ weighted x e q B v + weighted x e q B z := by
  simp only [weighted,envelope,Prod.fst_add,Prod.snd_add]
  linarith only [mul_le_mul_of_nonneg_right (triangle (supp x) v.1 z.1) he,
    mul_le_mul_of_nonneg_right (addTail x v.1 z.1) hq,
    mul_le_mul_of_nonneg_right (norm_add_le v.2 z.2) hb]

def graph : Submodule ℝ ((I → ℝ) × F) where
  carrier := {z | M z.1 = z.2}
  zero_mem' := map_zero M
  add_mem' {v w} a b := (map_add M v.1 w.1).trans (congrArg₂ (·+·) a b)
  smul_mem' t v a := (map_smul M t v.1).trans (congrArg (t • ·) a)

theorem decompose (u : (I → ℝ) →ₗ[ℝ] ℝ)
    {e q B : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hb : 0 ≤ B)
    (b : ∀ h, |u h| ≤ envelope x e q h + ‖M h‖ * B) :
    ∃ (g : (I → ℝ) →ₗ[ℝ] ℝ) (w : F →ₗ[ℝ] ℝ),
       (∀ h, u h = g h + w (M h)) ∧ (∀ h, |g h| ≤ envelope x e q h) ∧ boundedBy w B := by
  let f := (u.comp (LinearMap.fst ℝ (I → ℝ) F)).toPMap (graph M)
  let N : (I → ℝ) × F → ℝ := weighted x e q B
  have base (z : f.domain) : f z ≤ N z := by
    change u z.val.1 ≤ envelope x e q z.val.1 + ‖z.val.2‖ * B
    have a : M z.val.1 = z.val.2 := z.property
    rw [← a]
    exact (le_abs_self _).trans (b _)
  obtain ⟨G,eq,le⟩ := exists_extension_of_le_sublinear f N (hom x e q B) (subadd x he hq hb) base
  have cap (z : (I → ℝ) × F) : |G z| ≤ N z := by
    refine abs_le.mpr ⟨?_,le z⟩
    have d := le ((-1:ℝ) • z)
    rw [neg_one_smul,map_neg] at d
    have symm : N (-z) = N z := by
      unfold N weighted envelope
      rw [Prod.fst_neg,Prod.snd_neg,norm_neg,← neg_one_smul ℝ z.1,scaleNorm,scaleTail]
      simp
    rw [symm] at d
    exact neg_le.mp d
  refine ⟨G.comp (LinearMap.inl ℝ (I → ℝ) F),G.comp (LinearMap.inr ℝ (I → ℝ) F),?_,?_,?_⟩
  · intro h
    change u h = G (h,0) + G (0,M h)
    rw [← map_add, show (h,(0:F))+(0,M h)=(h,M h) by simp]
    exact (eq ⟨(h,M h),rfl⟩).symm
  · intro h
    change |G (h,0)| ≤ _
    simpa [N,weighted] using cap (h,0)
  · intro z
    change |G (0,z)| ≤ _
    simpa [N,weighted,envelope,norm2,E,outside] using cap (0,z)

end Noise
end
end PaperLab
