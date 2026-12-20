import LocalGap
open Set Filter
open scoped Topology
namespace LocalGap
noncomputable section
variable (f g h : ℝ → ℝ) (C : ℝ)

theorem interval (d : ∀ x, HasDerivAt f (g x) x) (dd : ∀ x, HasDerivAt g (h x) x)
    (t : ℝ) (p : 0 ≤ t) (b : ∀ x ∈ Ico 0 t, h x ≤ C) :
    f t ≤ f 0 + g 0*t + C/2*t^2 := by
  let L := fun x => g 0 + C * x
  have e (x : ℝ) : HasDerivAt L C x := by
    simpa [L] using (((hasDerivAt_id' x).const_mul C).const_add (g 0))
  have a := image_le_of_deriv_right_le_deriv_boundary
    (show ContinuousOn g (Icc 0 t) from fun x _ => (dd x).continuousAt.continuousWithinAt)
    (fun x _ => (dd x).hasDerivWithinAt) (show g 0 ≤ L 0 by simp [L])
    (fun x _ => (e x).continuousAt.continuousWithinAt)
    (fun x _ => (e x).hasDerivWithinAt) b
  let B := fun x => f 0 + g 0*x + C/2*x^2
  have u (x : ℝ) : HasDerivAt B (L x) x := by
    have id := hasDerivAt_id' x
    convert ((id.const_mul (g 0)).const_add (f 0)).add ((id.pow 2).const_mul (C/2)) using 1
    simp [L];ring
  exact image_le_of_deriv_right_le_deriv_boundary
    (show ContinuousOn f (Icc 0 t) from fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt) (show f 0 ≤ B 0 by simp [B])
    (fun x _ => (u x).continuousAt.continuousWithinAt)
    (fun x _ => (u x).hasDerivWithinAt) (fun _ q => a (Ico_subset_Icc_self q)) (right_mem_Icc.mpr p)

theorem initial (d : HasDerivAt f (g 0) 0) (s : g 0 < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo 0 δ, f y < f 0 := by
  have v : ∀ᶠ y in 𝓝[>] (0:ℝ), f y < f 0 := by
    filter_upwards [self_mem_nhdsWithin,d.tendsto_slope_zero_right.eventually (gt_mem_nhds s)] with y p a
    change 0 < y at p
    change y⁻¹ • (f (0+y) - f 0) < (0:ℝ) at a
    simpa using (show f (0+y) - f 0 < (0:ℝ) from by simpa [inv_mul_lt_iff₀ p] using a)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp v

theorem level (d : ∀ x, HasDerivAt f (g x) x) (dd : ∀ x, HasDerivAt g (h x) x)
    (p : 0 < C) (s : g 0 < 0) (b : ∀ x, 0 ≤ x → f x ≤ f 0 → h x ≤ C) :
    ∀ y ∈ Ioc 0 (-g 0 / C), f y < f 0 := by
  obtain ⟨δ,hδ,q⟩ := initial f g (d 0) s
  intro y yy
  by_contra! bad
  have he : δ ≤ y := le_of_not_gt fun lt => not_lt.mpr bad (q y ⟨yy.1,lt⟩)
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have cp := (isCompact_Icc (a:=δ) (b:=y)).inter_right
    (isClosed_le (continuous_const (y:=f 0)) cont)
  obtain ⟨t,⟨⟨ht,ty⟩,ft⟩,first⟩ := cp.exists_isLeast ⟨y,⟨he,le_rfl⟩,bad⟩
  have pos := hδ.trans_le ht
  have bound : ∀ x ∈ Ico 0 t, h x ≤ C := by
    rintro x ⟨u,v⟩
    apply b x u
    rcases u.eq_or_lt with z|w
    · exact le_of_eq (congrArg f z.symm)
    rcases lt_or_ge x δ with lt|ge
    · exact (q x ⟨w,lt⟩).le
    · exact le_of_not_gt fun lt => not_le.mpr v (first ⟨⟨ge,v.le.trans ty⟩,lt.le⟩)
  have a := interval f g h C d dd t pos.le bound
  have top := (le_div_iff₀ p).mp (ty.trans yy.2)
  change f 0 ≤ f t at ft
  nlinarith [mul_le_mul_of_nonneg_right top pos.le,mul_neg_of_neg_of_pos s pos]

theorem line (d : ∀ x, HasDerivAt f (g x) x) (dd : ∀ x, HasDerivAt g (h x) x)
    (p : 0 < C) (s : g 0 < 0) (b : ∀ x, 0 ≤ x → f x ≤ f 0 → h x ≤ C)
    (m : ℝ) (min : ∀ x, 0 ≤ x → f x ≤ f 0 → f m ≤ f x) :
    (g 0)^2 / (2*C) ≤ f 0 - f m := by
  have pos := div_pos (neg_pos.mpr s) p
  have v := level f g h C d dd p s b
  have w := min _ pos.le (v _ ⟨pos,le_rfl⟩).le
  have a := interval f g h C d dd _ pos.le (by
    rintro x ⟨u,z⟩
    apply b x u
    rcases u.eq_or_lt with t|t
    · rw [← t]
    · exact (v x ⟨t,z.le⟩).le)
  have e : f 0 + g 0 * (-g 0 / C) + C/2 * (-g 0 / C)^2 = f 0 - (g 0)^2/(2*C) := by
    field_simp; ring
  linarith
end
end LocalGap
