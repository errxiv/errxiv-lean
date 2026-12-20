import FiniteLayer
open Real Finset
namespace TensorTail
noncomputable section
variable (D : Law → Prop)
def R (u : ℝ) (a : Law) := mgf a u / target a u

theorem amplify (s : replicate D) (u : ℝ) (a : Law) (h : D a) (d : ℝ) (p : 0 < d)
    (e : 1 + d ≤ R u a) (n : ℕ) :
    ∃ b, D b ∧ ∃ v : ℝ, 1 ≤ v ∧ b.M = v*a.M ∧
      1+v*(d + n*(d^2/2)) ≤ R u b := by
  induction n with
  | zero => exact ⟨a,h,1,le_rfl,by simp,by simpa using e⟩
  | succ n ih =>
    obtain ⟨b,k,v,r,t,l⟩ := ih
    have y : R u (combine b b) = (R u b)^2 := by
      rw [R,R,multiply,targetProduct,pow_two,div_mul_div_comm]
    refine ⟨combine b b,s _ k,2*v,?_,?_,?_⟩
    · linarith
    · change b.M+b.M = _
      rw [t];ring
    rw [y,Nat.cast_succ]
    let x := d + (n:ℝ)*(d^2/2)
    have g : d ≤ x := by unfold x;exact le_add_of_nonneg_right (by positivity)
    have z : 0 < v := by linarith
    have j := mul_le_mul_of_nonneg_left g z.le
    have f : v*d^2 ≤ (v*x)^2 := by
      rw [mul_pow]
      exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ p.le g _) (sq_nonneg _) (sq_nonneg _)
    have r1 : 1 + v*x ≤ R u b := l
    have r2 := pow_le_pow_left₀ (by have : 0 < x := p.trans_le g;positivity) r1 2
    change 1+2*v*(d+((n:ℝ)+1)*(d^2/2)) ≤ _
    have eq : d+((n:ℝ)+1)*(d^2/2) = x+d^2/2 := by unfold x;ring
    rw [eq]
    apply le_trans _ r2
    calc
      _ = (1+2*v*x)+v*d^2 := by ring
      _ ≤ (1+2*v*x)+(v*x)^2 := add_le_add_left f _
      _ = _ := by ring

theorem remove (s : replicate D) : prefactor D → exponential D := by
  rintro ⟨C,c,t⟩ a h u p
  by_contra! bad
  have pos (b : Law) : 0 < target b u := exp_pos _
  let d := R u a - 1
  have j : 0 < d := sub_pos.mpr ((one_lt_div (pos a)).mpr bad)
  obtain ⟨n,g⟩ := exists_nat_gt ((u*a.M*C)/(d^2/2))
  have r := (div_lt_iff₀ (by positivity : 0 < d^2/2)).mp g
  obtain ⟨b,k,v,z,e,l⟩ := amplify D s u a h d j (by unfold d;linarith) n
  have upper : R u b ≤ 1+u*b.M*C :=
    (div_le_iff₀ (pos b)).mpr (linearBound b C u c p (t b k))
  rw [e] at upper
  have b1 : 1+u*(v*a.M)*C < 1+v*(d+↑n*(d^2/2)) := by
    rw [show u*(v*a.M)*C = v*(u*a.M*C) by ring]
    exact add_lt_add_left (mul_lt_mul_of_pos_left
      (r.trans (lt_add_of_pos_left _ j)) (show 0 < v by linarith)) _
  exact (not_le.mpr b1) (l.trans upper)

theorem iffBoth (n : symmetric D) (s : replicate D) : upper D ↔ bilateral D :=
  ⟨both D n,fun h => chernoff D (remove D s (weaken D h))⟩
theorem iffExp (n : symmetric D) (s : replicate D) : upper D ↔ exponential D :=
  ⟨fun h => remove D s (weaken D (both D n h)),chernoff D⟩
end
end TensorTail
