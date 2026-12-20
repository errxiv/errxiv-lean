import SpikeLaw
open Real Filter Set Topology MeasureTheory
namespace SpikeLaw
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : (r : ℕ) → Fin (count r) → Ω → ℝ) (σ : ℕ → Ω → ℝ)
def miss (r : ℕ) (i : Fin (count r)) := {w | |Z r i w| ≠ a (r+1)}
def law := ∀ r i, μ.real (miss Z r i) = 1-p (r+1)
def independent := ∀ r, μ.real (⋂ i, miss Z r i) = ∏ i, μ.real (miss Z r i)
def dominates := ∀ r i w, |Z r i w| / √(n r) ≤ σ r w
theorem upper (l : law μ Z) (h : independent μ Z) (d : dominates Z σ) (r : ℕ) :
    μ.real {w | σ r w < 4} ≤ exp (-(2^r/32)) := by
  have sub : {w | σ r w < 4} ⊆ ⋂ i, miss Z r i := by
    intro w hw
    refine mem_iInter.mpr (fun i bad => ?_)
    have b := d r i w
    change |Z r i w| = _ at bad
    rw [bad,normalize] at b
    exact (not_lt.mpr b) hw
  apply (measureReal_mono sub).trans
  rw [h]
  unfold law at l
  simpa [l] using chance r
theorem vanish : Tendsto (fun r : ℕ => exp (-(2^r/32))) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  refine Real.tendsto_exp_atBot.comp (f := fun r : ℕ => -((2:ℝ)^r/32)) ?_
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [t.eventually (eventually_ge_atTop (-32*b))] with r hr
  change -32*b ≤ (2:ℝ)^r at hr
  linarith
theorem fail (l : law μ Z) (h : independent μ Z) (d : dominates Z σ) :
    μ {w | Tendsto (fun r => σ r w) atTop (𝓝 (1 + √2))} = 0 := by
  let S : ℕ → Set Ω := fun m => {w | ∀ r ≥ m, σ r w < 4}
  have each (m : ℕ) : μ (S m) = 0 := by
    have le : μ.real (S m) ≤ 0 := by
      apply ge_of_tendsto vanish
      filter_upwards [eventually_ge_atTop m] with r hr
      exact (measureReal_mono (s₁:=S m) (s₂:={w | σ r w < 4}) (fun w hw => hw r hr)).trans
        (upper μ Z σ l h d r)
    exact (measureReal_eq_zero_iff (by finiteness)).mp (le.antisymm measureReal_nonneg)
  apply measure_mono_null (t := ⋃ m, S m) _ (measure_iUnion_null each)
  intro w hw
  have t : 1 + √2 < (4:ℝ) := by
    have : √2 < 3 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((show Tendsto _ _ _ from hw).eventually (gt_mem_nhds t))
  exact mem_iUnion.mpr ⟨m,hm⟩
end
end SpikeLaw
