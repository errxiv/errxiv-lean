import BellMass
open Real
open scoped Topology
namespace BellMass
noncomputable section
variable (c v x : ℝ)
def second (t : ℝ) := 2*v+(1-v)*(2*t*z c t+(z c t)^2)
def third (t : ℝ) := (1-v)*((2-4*t^2)*z c t - 6*t*(z c t)^2-2*(z c t)^3)

theorem quotient (h : G c x ≠ 0) :
    HasDerivAt (z c) (-2*x*z c x-(z c x)^2) x := by
  convert (dg c x).div (dG c x) h using 1
  unfold z
  field_simp
  ring

theorem firstD (h : G c x ≠ 0) :
    deriv (psi c v) x = v*(2*x)-(1-v)*z c x := by
  have u := (((hasDerivAt_id' x).pow 2).const_mul v).sub (((dG c x).log h).const_mul (1-v))
  simpa [psi,z] using u.deriv

theorem secondD (h : G c x ≠ 0) :
    deriv (deriv (psi c v)) x = second c v x := by
  have a := (hasDerivAt_id' x).const_mul 2
  have u := (a.const_mul v).sub ((quotient c x h).const_mul (1-v))
  have f : HasDerivAt (deriv (psi c v)) (second c v x) x := by
    have w := u.congr_of_eventuallyEq (f₁:=deriv (psi c v))
      (((dG c x).continuousAt.eventually_ne h).mono fun t b => firstD c v t b)
    convert w using 1
    unfold second
    ring
  exact f.deriv

theorem thirdD (h : G c x ≠ 0) :
    deriv (deriv (deriv (psi c v))) x = third c v x := by
  have q := quotient c x h
  have a := ((hasDerivAt_id' x).const_mul 2).mul q
  have u := ((a.add (q.pow 2)).const_mul (1-v)).const_add (2*v)
  have f : HasDerivAt (deriv (deriv (psi c v))) (third c v x) x := by
    have w := u.congr_of_eventuallyEq (f₁:=deriv (deriv (psi c v)))
      (((dG c x).continuousAt.eventually_ne h).mono fun t b => secondD c v t b)
    convert w using 1
    unfold third
    ring
  exact f.deriv

def printed2 := 2*v*(1+x^2*(4*v)/(1-v))
def printed3 (t : ℝ) := (1-v)*((2-4*x^2)*t+6*x*t^2+2*t^2)
theorem mismatch (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ (∀ y, 0 < y → t ≠ y → psi c (1/3) t < psi c (1/3) y) ∧
      deriv (psi c (1/3)) t = 0 ∧ z c t = 2*(1/3)*t/(1-1/3) ∧
      printed2 (1/3) t < deriv (deriv (psi c (1/3))) t ∧
      deriv (deriv (deriv (psi c (1/3)))) t < printed3 (1/3) t (z c t) := by
  obtain ⟨t,a,b⟩ := root c hc
  have p := (pos c hc t a).ne'
  refine ⟨t,a,minimum c hc t a b,?_,?_,?_,?_⟩
  · rw [firstD c _ _ p,b];ring
  · rw [b];ring
  · rw [secondD c _ _ p]
    unfold printed2 second
    rw [b]
    norm_num
    nlinarith [pow_pos a 2]
  · rw [thirdD c _ _ p]
    unfold printed3 third
    rw [b]
    nlinarith [pow_pos a 3]

theorem corrected (p : 0 < x) (q : 0 ≤ v) (r : v < 1) (h : z c x = 2*v*x/(1-v)) :
    2*v ≤ second c v x ∧ second c v x = 2*v+4*x^2*v+4*x^2*v^2/(1-v) := by
  have t : 0 < 1-v := by linarith
  unfold second
  rw [h]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · field_simp;ring
end
end BellMass
