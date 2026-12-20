import ExpLaw
open Finset
namespace ExpFamily
noncomputable section

def loss (k : ℕ) : ℝ := 3/(k:ℝ)
def large (k m n : ℕ) :=
  ∀ s ⊆ left n, s.card ≤ k →
  (1 - loss k) * (2*(k:ℝ)+m) * s.card ≤ (s.biUnion (edge k m)).card

theorem failure (C : ℝ) (hC : 1 < C) (k : ℕ) (hk : 3*C < k) :
    ∃ m n : ℕ, let d := 2*k + m
               d = k^2 ∧ (right d n).card < (left n).card ∧ d < (left n).card ∧
               1 / loss k < (left n).card ∧ 0 < loss k ∧ C*loss k < 1 ∧
               (∀ x ∈ left n, (edge k m x).card = d ∧ edge k m x ⊆ right d n) ∧
               large k m n ∧ (test k).card = k ∧ test k ⊆ left n ∧
               (∀ δ : ℝ, δ < 1 → (1+δ)*k < normalized k m n (test k)) := by
  have pk : 3 < k := by exact_mod_cast (show (3:ℝ) < k by linarith)
  have kp : (0:ℝ) < k := by linarith
  let m := k^2-2*k
  let d := 2*k+m
  let n := side d
  have w : d = k^2 := Nat.add_sub_of_le (by nlinarith)
  have kn : k ≤ d := by unfold d;omega
  have dℝ : 2*(k:ℝ)+m=(k:ℝ)^2 := by exact_mod_cast w
  have a : k ≤ n := kn.trans (less d).2.2.le
  have pn : 0 < n := by omega
  have e : 0 < loss k := by unfold loss;positivity
  have q := sparse k n a
  refine ⟨m,n,w,(less d).1,(less d).2.1,?_,e,?_,?_,?_,q.1,q.2,?_⟩
  · have u : (k:ℝ) < (left n).card := by exact_mod_cast kn.trans_lt (less d).2.1
    rw [loss,div_div_eq_mul_div]
    linarith
  · rw [loss,← mul_div_assoc,div_lt_iff₀ kp]
    linarith
  · exact fun x hx => ⟨degree k m x,fits k m n pn x hx⟩
  · intro s _ hs
    have v : (2*(k:ℝ)+m)*s.card ≤ ((s.biUnion (edge k m)).card:ℝ) + 3*k*s.card := by
      exact_mod_cast expand k m s hs
    have p : (1-loss k)*(2*(k:ℝ)+m) = 2*(k:ℝ)+m-3*k := by
      rw [dℝ,loss]
      field_simp
      ring
    rw [p]
    linarith
  · intro δ h
    rw [scaled,dℝ,lt_div_iff₀ (by positivity)]
    have u := mul_lt_mul_of_pos_right h (show (0:ℝ) < (k:ℝ)^3 by positivity)
    linarith [high k m n pn]

theorem noConstant (C : ℝ) (p : 1 < C) :
    ∃ k m n : ℕ, large k m n ∧ C*loss k < 1 ∧
    (test k).card = k ∧ test k ⊆ left n ∧
    (1+C*loss k)*k < normalized k m n (test k) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3*C)
  obtain ⟨m,n,_,_,_,_,_,h,_,a,b,c,f⟩ := failure C p k hk
  exact ⟨k,m,n,a,h,b,c,f _ h⟩

theorem firstPower (k m n : ℕ) (x : Pt) (p : 0 < n) (hx : x ∈ left n)
    (h : 4 < 2*k+m) :
    2 < ∑ r ∈ right (2*k+m) n, |count k m {x} r / Real.sqrt (2*k + (m:ℝ))| := by
  have u : (4:ℝ) < 2*(k:ℝ)+m := by exact_mod_cast h
  have a : 0 < 2*(k:ℝ)+m := by linarith
  have t : 2 < Real.sqrt (2*k + (m:ℝ)) := by
    nlinarith [Real.sq_sqrt a.le,Real.sqrt_nonneg (2*k + (m:ℝ))]
  have b : ∀ r ∈ edge k m x, count k m {x} r = 1 := by
    intro r hr
    rw [count,sum_singleton,if_pos hr]
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg (fits k m n p x hx) (fun _ _ _ => abs_nonneg _))
  rw [sum_congr rfl (fun r hr => congrArg (fun z => |z / Real.sqrt (2*k + (m:ℝ))|) (b r hr))]
  simp only [sum_const,nsmul_eq_mul,degree,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [abs_of_pos (by positivity),← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt a.le]

end
end ExpFamily
