import HoeffdingStep
open Real Finset
namespace TensorTail
noncomputable section
theorem oneMGF (a : Law) (h : atom a) (v : ℝ) (p : 0 < v) :
    mgf a v ≤ target a v := by
  let f := fun u : ℝ => exp (-(a.V*u^2/8))
  let g := fun u : ℝ => -(u*(a.V/4))
  have d (u : ℝ) : HasDerivAt f (f u*g u) u := by
    unfold f g
    convert (((((hasDerivAt_id' u).pow 2).const_mul a.V).div_const 8).neg.exp) using 1
    ring
  have e (u : ℝ) (b : 0 ≤ u) : Y a u*f u + mgf a u*(f u*g u) ≤ 0 := by
    have t := mul_nonpos_of_nonpos_of_nonneg (first a h u b)
      (show 0 ≤ f u from (exp_pos _).le)
    unfold J at t
    unfold g
    linarith
  have t := decreasing _ _ (fun u => (dM a u).mul (d u))
    (by unfold f g Y mgf;fun_prop) e v p.le
  change mgf a v*f v ≤ mgf a 0*f 0 at t
  have m : mgf a 0 = 1 := by simp [mgf,a.total]
  have y : f 0 = 1 := by simp [f]
  rw [m,y,mul_one,show f v = (target a v)⁻¹ from Real.exp_neg _,
    ← div_eq_mul_inv,div_le_iff₀ (show 0 < target a v from exp_pos _),one_mul] at t
  exact t

inductive independent : Law → Prop where
  | single (a) (h : atom a) : independent a
  | sum (a b) (u : independent a) (v : independent b) : independent (combine a b)

theorem negAtom {a : Law} (h : atom a) : atom (flip a) := by
  obtain ⟨e,l,r,v,b⟩ := h
  refine ⟨?_, -r,-l,?_,?_⟩
  · simpa [centered,flip,mul_neg,sum_neg_distrib] using e
  · change a.V = _
    rw [v];ring
  · exact fun i hi => ⟨neg_le_neg (b i hi).2,neg_le_neg (b i hi).1⟩

theorem negSum (a b : Law) : flip (combine a b) = combine (flip a) (flip b) := by
  simp only [flip,combine,neg_add]

theorem sym : symmetric independent := by
  intro a h
  induction h with
  | single a b => exact .single _ (negAtom b)
  | sum a b _ _ i j => rw [negSum];exact .sum _ _ i j

theorem copies : replicate independent := fun _ h => .sum _ _ h h

theorem moment : exponential independent := by
  intro a h u p
  induction h with
  | single a b => exact oneMGF a b u p
  | sum a b _ _ i j =>
      rw [multiply,targetProduct]
      exact mul_le_mul i j (sum_nonneg fun x hx => mul_nonneg (b.prob x hx)
        (exp_pos _).le) (exp_pos _).le

theorem hoeffding : upper independent := chernoff independent moment
theorem twoSided : bilateral independent := both independent sym hoeffding

theorem thresholds (a : Law) (d : independent a) (n t : ℝ) (p : 0 < n) (q : 0 < t) :
    up a (n*t) ≤ exp (-(2*n^2*t^2)/a.V) ∧
    two a (n*t) ≤ 2*exp (-(2*n^2*t^2)/a.V) := by
  have e : rate a (n*t) = exp (-(2*n^2*t^2)/a.V) := by
    unfold rate;rw [mul_pow,mul_assoc]
  rw [← e]
  exact ⟨hoeffding _ d _ (mul_pos p q),twoSided _ d _ (mul_pos p q)⟩

theorem symmetricWidth (a : Law) (d : independent a) (t v : ℝ) (p : 0 < t)
    (h : a.V = 4*v) : two a t ≤ 2*exp (-(t^2)/(2*v)) := by
  have e : rate a t = exp (-(t^2)/(2*v)) := by
    have r : 0 < v := by linarith [a.pos]
    rw [rate,h];congr 1;field_simp
    ring
  rw [← e]
  exact twoSided _ d _ p
end
end TensorTail
