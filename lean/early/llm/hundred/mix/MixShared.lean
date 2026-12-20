import Draft

open P004.OnlineSoftmax

namespace P004.Mixtral

/-- p.2 (1)(2), p.3 (3): ideal reals, fixed routing, fixed output coordinate. -/
theorem top2_shift_invariant (a b u v m : ℝ) :
    (Real.exp a * u + Real.exp b * v) / (Real.exp a + Real.exp b) =
    (Real.exp (a - m) * u + Real.exp (b - m) * v) /
      (Real.exp (a - m) + Real.exp (b - m)) := by
  have h : ∀ z : ℝ, Real.exp (z - m) = Real.exp z * Real.exp (-m) := fun z => by
    simpa using (exp_rescale z 0 m).symm
  have hd : Real.exp a + Real.exp b ≠ 0 :=
    (add_pos (Real.exp_pos a) (Real.exp_pos b)).ne'
  have hm : Real.exp (-m) ≠ 0 := (Real.exp_pos _).ne'
  rw [h a, h b, ← add_mul]
  field_simp [hd, hm]
  ring

end P004.Mixtral
