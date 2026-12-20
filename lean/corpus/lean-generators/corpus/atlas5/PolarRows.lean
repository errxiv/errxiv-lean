import RankOne
open Finset
namespace PolarRows
noncomputable section
variable {𝕜 H I : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable (u v : I → H) (d : I → ℝ) (s : ℝ)
def scale (r : ℝ) (x : H) := (r : 𝕜) • x
include 𝕜 in
theorem size (x : H) (r : ℝ) : ‖scale (𝕜 := 𝕜) r x‖ ^ 2 = r^2 * ‖x‖^2 := by
  simp [scale,norm_smul,mul_pow]
theorem gap (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r t : ℝ) :
    ‖scale (𝕜 := 𝕜) r x - scale (𝕜 := 𝕜) t y‖^2 =
      (r-t)^2 + r*t*‖x-y‖^2 := by
  rw [norm_sub_sq (𝕜 := 𝕜),size,size,norm_sub_sq (𝕜 := 𝕜),hx,hy]
  unfold scale
  rw [inner_smul_real_left,inner_smul_real_right,RCLike.smul_re,RCLike.smul_re]
  ring
def tight (K : Type) [RCLike K] [InnerProductSpace K H] (x : I → H) (α : ℝ) :=
  (∀ i, ‖x i‖^2 = α) ∧ ∀ i j, i ≠ j → inner (𝕜 := K) (x i) (x j) = 0
def rows (K : Type) [RCLike K] [InnerProductSpace K H] (x : I → H) (r : ℝ) :=
  fun i => scale (𝕜 := K) r (x i)
theorem valid (hu : Orthonormal 𝕜 u) : tight 𝕜 (rows 𝕜 u s) (s^2) := by
  constructor
  · intro i
    rw [rows,size,hu.norm_eq_one];ring
  · intro i j ne
    simp only [rows,scale,inner_smul_real_left,inner_smul_real_right,hu.inner_eq_zero ne,smul_zero]
theorem wrong [Nonempty I] (hu : Orthonormal 𝕜 u) (hs : 0 < s) :
    tight 𝕜 (rows 𝕜 u s) s ↔ s = 1 := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    have e := ((valid u s hu).1 i).symm.trans (h.1 i)
    exact (mul_eq_zero.mp (show s*(s-1)=0 by nlinarith)).resolve_left hs.ne' |> sub_eq_zero.mp
  · intro h
    simpa [h] using valid u s hu
theorem counter : ¬ tight ℝ (rows ℝ (fun _ : Unit => (1:ℝ)) 4) 4 := by
  intro h
  have b := h.1 ()
  norm_num [rows,scale] at b

theorem normalize (hs : 0 < s) (h : tight 𝕜 u (s^2)) :
    ∃ v : I → H, Orthonormal 𝕜 v ∧ rows 𝕜 v s = u := by
  refine ⟨rows 𝕜 u s⁻¹,⟨?_,?_⟩,?_⟩
  · intro i
    have t := size (𝕜 := 𝕜) (u i) s⁻¹
    rw [h.1 i,← mul_pow,inv_mul_cancel₀ hs.ne',one_pow] at t
    unfold rows
    nlinarith [norm_nonneg (scale (𝕜 := 𝕜) s⁻¹ (u i))]
  · intro i j ne
    simp only [rows,scale,inner_smul_real_left,inner_smul_real_right,h.2 i j ne,smul_zero]
  · funext i
    simp only [rows,scale,smul_smul,← RCLike.ofReal_mul,mul_inv_cancel₀ hs.ne',RCLike.ofReal_one,one_smul]

variable [Fintype I]
def distSq (K : Type) [RCLike K] [InnerProductSpace K H] (x y : I → H) (a : I → ℝ) (t : ℝ) :=
  ∑ i, ‖scale (𝕜 := K) (a i) (x i) - scale (𝕜 := K) t (y i)‖^2
def best (K : Type) [RCLike K] [InnerProductSpace K H] (x y : I → H) (a : I → ℝ) (t : ℝ) :=
  ∀ z : I → H, Orthonormal K z → distSq K x y a t ≤ distSq K x z a t
def agrees := ∀ i, 0 < d i → v i = u i
theorem split (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    distSq 𝕜 u v d s = (∑ i, (d i - s)^2) + ∑ i,d i * s * ‖u i - v i‖^2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => gap (𝕜 := 𝕜) _ _ (hu.norm_eq_one i) (hv.norm_eq_one i) _ _
theorem polar (hu : Orthonormal 𝕜 u) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) :
    best 𝕜 u u d s := by
  intro z hz
  rw [split u u d s hu hu,split u z d s hu hz]
  apply add_le_add le_rfl
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sum_const_zero]
  exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hd i) hs.le) (sq_nonneg _)
theorem equal (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) :
    distSq 𝕜 u v d s = ∑ i, (d i - s)^2 ↔ agrees u v d := by
  rw [split u v d s hu hv,add_eq_left]
  have pos : ∀ i ∈ univ, 0 ≤ d i * s * ‖u i - v i‖^2 :=
    fun i _ => mul_nonneg (mul_nonneg (hd i) hs.le) (sq_nonneg _)
  rw [sum_eq_zero_iff_of_nonneg pos]
  constructor
  · intro h i hi
    have h0 := (mul_eq_zero.mp (h i (mem_univ i))).resolve_left (mul_pos hi hs).ne'
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  · intro h i _
    rcases (hd i).eq_or_lt with z|p
    · rw [← z,zero_mul,zero_mul]
    · simp [h i p]
theorem iff_loss (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) :
    best 𝕜 u v d s ↔ distSq 𝕜 u v d s = ∑ i, (d i - s)^2 := by
  have p := polar u d s hu hd hs
  have z := (equal u u d s hu hu hd hs).mpr fun _ _ => rfl
  rw [← z]
  exact ⟨fun h => le_antisymm (h _ hu) (p _ hv),fun e w hw => e.le.trans (p w hw)⟩
theorem exactRule (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) :
    best 𝕜 u v d s ↔ agrees u v d :=
  (iff_loss u v d s hu hv hd hs).trans (equal u v d s hu hv hd hs)
omit [Fintype I] in
theorem flip (hu : Orthonormal 𝕜 u) (k : I) :
    ∃ w : I → H, Orthonormal 𝕜 w ∧ w ≠ u ∧ ∀ i, i ≠ k → w i = u i := by
  classical
  let w (i : I) : H := if i = k then -u i else u i
  refine ⟨w,⟨fun i => ?_,?_⟩,?_,fun i hi => if_neg hi⟩
  · unfold w
    split <;> simp [hu.norm_eq_one]
  · intro i j h
    unfold w
    split <;> split <;> simp [inner_neg_left,inner_neg_right,hu.inner_eq_zero h]
  · intro e
    have t : -u k = u k := by simpa [w] using congrFun e k
    have z : (2:𝕜) • u k = 0 := by rw [two_smul,← neg_add_cancel (u k)];exact congrArg (· + u k) t.symm
    have a := (smul_eq_zero.mp z).resolve_left (two_ne_zero' 𝕜)
    simpa [a] using hu.norm_eq_one k
theorem unique (hu : Orthonormal 𝕜 u) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) :
    (∀ v : I → H, Orthonormal 𝕜 v → best 𝕜 u v d s → v = u) ↔ ∀ i, 0 < d i := by
  constructor
  · intro h i
    by_contra hn
    obtain ⟨w,hw,ne,eq⟩ := flip u hu i
    apply ne
    exact h w hw ((exactRule u w d s hu hw hd hs).mpr fun j hj => eq j (by rintro rfl;exact hn hj))
  · intro h v hv b
    exact funext fun i => (exactRule u v d s hu hv hd hs).mp b i (h i)
end
end PolarRows
