import HalfNoise
open MeasureTheory Set
namespace NullRisk
noncomputable section
variable {E F Ω : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (A : E →L[ℝ] F) (z : Ω → F)

theorem force (h : ¬ Function.Injective A) (d : F → E) (t p : ℝ) (hp : p < 1) :
    ∃ x : E, p < μ.real {a | t ≤ ‖d (A x + z a) - x‖^2} := by
  obtain ⟨b,hb,r⟩ := Noise.tight μ (fun a => d (z a)) p hp
  have ne : LinearMap.ker A.toLinearMap ≠ ⊥ := fun e => h (LinearMap.ker_eq_bot.mp e)
  obtain ⟨w,e,n⟩ := (Submodule.ne_bot_iff _).mp ne
  change A w = 0 at e
  have q := norm_pos_iff.mpr n
  let x := ((b + Real.sqrt t) / ‖w‖) • w
  have xx : ‖x‖ = b + Real.sqrt t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ q.ne']
  have ax : A x = 0 := by unfold x;rw [map_smul,e,smul_zero]
  refine ⟨x,r.trans_le (measureReal_mono ?_)⟩
  intro a ha
  change ‖d (z a)‖ < b at ha
  change t ≤ ‖d (A x + z a)-x‖^2
  rw [ax,zero_add,norm_sub_rev]
  have u : Real.sqrt t ≤ ‖x-d (z a)‖ := by
    have v := norm_sub_le_norm_sub_add_norm_sub x (d (z a)) 0
    rw [sub_zero,sub_zero,xx] at v
    linarith
  exact Real.sqrt_le_iff.mp u |>.2

theorem worst (h : ¬ Function.Injective A) (d : F → E) (t : ℝ) :
    (⨆ x : E, μ.real {a | t ≤ ‖d (A x + z a) - x‖^2}) = 1 := by
  have u (x : E) : μ.real {a | t ≤ ‖d (A x + z a) - x‖^2} ≤ 1 := measureReal_le_one
  apply le_antisymm (ciSup_le u)
  by_contra! p
  obtain ⟨x,hx⟩ := force μ A z h d t _ p
  exact (not_lt_of_ge (le_ciSup (f:=fun x : E => μ.real {a | t ≤ ‖d (A x + z a) - x‖^2})
    ⟨1,by rintro _ ⟨j,rfl⟩;exact u j⟩ x)) hx

omit [IsProbabilityMeasure μ] in
theorem denom : 2*‖A‖^2 = 0 ↔ A = 0 := by simp

theorem nonzeroKernel [Nontrivial E] (d : F → E) (t : ℝ) :
    (⨆ x : E, μ.real {a | t ≤ ‖d ((0 : E →L[ℝ] F) x + z a) - x‖^2}) = 1 := by
  apply worst
  obtain ⟨w,h⟩ := exists_ne (0:E)
  exact fun r => h (r (by simp))


theorem common (h : ¬ Function.Injective A) (a : A ≠ 0) (σ : ℝ) (n : ℕ) (d : F → E) :
    0 < 2*‖A‖^2 ∧
    1 - Real.exp (-(n:ℝ)/16) ≤
      ⨆ x : E, μ.real {w | (1/(2*‖A‖^2))*(n:ℝ)*σ^2 ≤ ‖d (A x + z w) - x‖^2} := by
  rw [worst μ A z h d]
  exact ⟨by have p := norm_pos_iff.mpr a; positivity,sub_le_self _ (Real.exp_pos _).le⟩

end
end NullRisk
