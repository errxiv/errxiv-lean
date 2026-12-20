import PolarRows
open Finset
namespace PolarRows
noncomputable section
variable {𝕜 H I : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable (x y : H)
theorem wrongRadius (hy : ‖y‖ = 1) {c : ℝ} (hc : 0 < c) :
    ‖scale (𝕜 := 𝕜) c y‖^2 = c ↔ c = 1 := by
  rw [size,hy,one_pow,mul_one]
  constructor
  · intro e
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show c*(c-1)=0 by nlinarith)).resolve_left hc.ne')
  · rintro rfl;norm_num
theorem target (hy : ‖y‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    ‖scale (𝕜 := 𝕜) (Real.sqrt c) y‖^2 = c := by
  rw [size,hy,one_pow,mul_one,Real.sq_sqrt hc]
theorem scalarFailure :
    ‖scale (𝕜 := ℝ) 4 (1:ℝ)‖^2 = 16 ∧ ‖scale (𝕜 := ℝ) 2 (1:ℝ)‖^2 = 4 ∧
    (∀ z : ℝ, ‖z‖^2 = 4 → ‖(1:ℝ)-2‖^2 ≤ ‖(1:ℝ)-z‖^2) := by
  refine ⟨by norm_num [scale],by norm_num [scale],?_⟩
  intro z e
  simp only [Real.norm_eq_abs,sq_abs] at e ⊢
  have h : z ≤ 2 := by nlinarith
  nlinarith

variable [Fintype I] (u v : I → H) (d t : I → ℝ)
def colLoss (K : Type) [RCLike K] [InnerProductSpace K H] (u v : I → H) (d t : I → ℝ) :=
  ∑ i, ‖scale (𝕜 := K) (d i) (u i) - scale (𝕜 := K) (t i) (v i)‖^2
def colBest (K : Type) [RCLike K] [InnerProductSpace K H] (u v : I → H) (d t : I → ℝ) :=
  ∀ z : I → H, (∀ i, ‖z i‖ = 1) → colLoss K u v d t ≤ colLoss K u z d t
include 𝕜 in
theorem colGap (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    colLoss 𝕜 u v d t = (∑ i,(d i-t i)^2) + ∑ i,d i*t i*‖u i-v i‖^2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => gap (𝕜 := 𝕜) _ _ (hu i) (hv i) _ _
theorem column (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hd : ∀ i, 0 ≤ d i) (ht : ∀ i, 0 < t i) :
    colBest 𝕜 u v d t ↔ agrees u v d := by
  have pos (z : I → H) : ∀ i ∈ univ, 0 ≤ d i*t i*‖u i-z i‖^2 :=
    fun i _ => mul_nonneg (mul_nonneg (hd i) (ht i).le) (sq_nonneg _)
  constructor
  · intro h i hi
    have a := h u hu
    rw [colGap u v d t hu hv,colGap u u d t hu hu] at a
    have b := le_of_add_le_add_left a
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sum_const_zero] at b
    have e := (sum_eq_zero_iff_of_nonneg (pos v)).mp (le_antisymm b (sum_nonneg (pos v))) i (mem_univ i)
    have h0 := (mul_eq_zero.mp e).resolve_left (mul_pos hi (ht i)).ne'
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  · intro h w hw
    rw [colGap u v d t hu hv,colGap u w d t hu hw]
    apply add_le_add le_rfl
    refine le_trans ?_ (sum_nonneg (pos w))
    apply le_of_eq
    apply sum_eq_zero
    intro i _
    rcases (hd i).eq_or_lt with z|p
    · rw [← z,zero_mul,zero_mul]
    · simp [h i p]
end
end PolarRows
