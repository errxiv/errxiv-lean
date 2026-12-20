import NoFlip
open Real Finset MeasureTheory
namespace TensorTail
noncomputable section

theorem decreasing (f g : ℝ → ℝ) (d : ∀ u, HasDerivAt f (g u) u)
    (c : Continuous g) (b : ∀ u, 0 ≤ u → g u ≤ 0) (v : ℝ) (p : 0 ≤ v) :
    f v ≤ f 0 := by
  have a : 0 ≤ ∫ x in (0:ℝ)..v,-g x := intervalIntegral.integral_nonneg p
    (fun x h => neg_nonneg.mpr (b _ h.1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=v) (fun x _ => d x) (c.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg,h] at a
  linarith

def Y (a : Law) (u : ℝ) := ∑ i ∈ a.s, a.w i * a.X i * exp (u*a.X i)
def Z (a : Law) (u : ℝ) := ∑ i ∈ a.s, a.w i * (a.X i)^2 * exp (u*a.X i)
theorem dM (a : Law) (u : ℝ) : HasDerivAt (mgf a) (Y a u) u := by
  unfold mgf Y
  apply HasDerivAt.sum
  intro i _
  convert (((hasDerivAt_id' u).mul_const (a.X i)).exp.const_mul (a.w i)) using 1
  ring

theorem dY (a : Law) (u : ℝ) : HasDerivAt (Y a) (Z a u) u := by
  unfold Y Z
  apply HasDerivAt.sum
  intro i _
  convert (((hasDerivAt_id' u).mul_const (a.X i)).exp.const_mul (a.w i*a.X i)) using 1
  ring

def atom (a : Law) := centered a ∧ ∃ l r : ℝ,
  a.V = (r-l)^2 ∧ ∀ i ∈ a.s, l ≤ a.X i ∧ a.X i ≤ r
def J (a : Law) (u : ℝ) := Y a u - u*(a.V/4)*mgf a u
def Jp (a : Law) (u : ℝ) := Z a u - (a.V/4)*mgf a u - u*(a.V/4)*Y a u

theorem dJ (a : Law) (u : ℝ) : HasDerivAt (J a) (Jp a u) u := by
  unfold J Jp
  convert (dY a u).sub (((hasDerivAt_id' u).mul_const (a.V/4)).mul (dM a u)) using 1
  ring

theorem capJ (a : Law) (l r : ℝ) (v : a.V = (r-l)^2)
    (m : ∀ i ∈ a.s, l ≤ a.X i ∧ a.X i ≤ r) (u : ℝ) :
    Jp a u ≤ (l+r-u*(a.V/4))*J a u := by
  have e : Z a u ≤ (l+r)*Y a u - l*r*mgf a u := by
    unfold Z Y mgf
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have w := mul_nonneg (a.prob i hi) (exp_pos (u*a.X i)).le
    have t := mul_nonneg (sub_nonneg.mpr (m i hi).1) (sub_nonneg.mpr (m i hi).2)
    linarith [mul_nonneg w t]
  have non : 0 ≤ mgf a u := sum_nonneg fun i hi => mul_nonneg (a.prob i hi) (exp_pos _).le
  have q : (l+r-u*(a.V/4))*(u*(a.V/4))-l*r ≤ a.V/4 := by
    have x := sq_nonneg (u*(a.V/4)-(l+r)/2)
    linarith
  have b := mul_le_mul_of_nonneg_right q non
  unfold J Jp
  linarith

theorem first (a : Law) (h : atom a) (t : ℝ) (p : 0 ≤ t) : J a t ≤ 0 := by
  obtain ⟨z,l,r,v,m⟩ := h
  let f := fun u : ℝ => exp (u^2*(a.V/8)-u*(l+r))
  let g := fun u : ℝ => u*(a.V/4)-(l+r)
  have der (u : ℝ) : HasDerivAt f (f u*g u) u := by
    unfold f g
    convert ((((hasDerivAt_id' u).pow 2).mul_const (a.V/8)).sub
      ((hasDerivAt_id' u).mul_const (l+r))).exp using 1
    ring
  have a1 : Continuous (Jp a) := by unfold Jp Z Y mgf;fun_prop
  have a2 : Continuous (J a) := by unfold J Y mgf;fun_prop
  have e : ∀ u : ℝ, 0 ≤ u → Jp a u*f u + J a u*(f u*g u) ≤ 0 := by
    intro u _
    have b := mul_le_mul_of_nonneg_right (capJ a l r v m u) (show 0 ≤ f u from (exp_pos _).le)
    unfold g
    linarith
  have b := decreasing _ _ (fun u => (dJ a u).mul (der u))
    (by unfold f g;fun_prop) e t p
  have c : J a 0 = 0 := by simpa [J,Y] using z
  change J a t*f t ≤ J a 0 * f 0 at b
  rw [c,zero_mul] at b
  exact nonpos_of_mul_nonpos_left b (show 0 < f t from exp_pos _)
end
end TensorTail
