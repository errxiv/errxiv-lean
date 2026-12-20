import GreedyEdge
open Finset Orders Greedy
open scoped RealInnerProductSpace
namespace GreedyEdge
noncomputable section
variable (k : ℕ) (x : J k → ℝ)
theorem quadratic (p : 0 < k) :
    gap (cols k) x univ * ((k:ℝ)+1) = (x none)^2 - en k x + 2*x none*total k x := by
  have u (y : V k) : ⟪W (cols k) x univ,y⟫ =
      ∑ i, x i * cor (cols k) y i := by
    rw [W,sum_inner];simp only [real_inner_smul_left,cor]
  rw [gap,← real_inner_self_eq_norm_sq,u,Fintype.sum_option,extraCor _ _ p,E,Fintype.sum_option]
  have part : (∑ i : Fin k, x (some i)*cor (cols k) (W (cols k) x univ) (some i)) =
      total k x * (x none / ((k:ℝ)+1)) + en k x * ((k:ℝ)/(k+1)) := by
    rw [total,en,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [goodCor _ _ p]
    ring
  rw [part]
  change (_ - ((x none)^2 + en k x)) * _ = _
  field_simp
  ring

theorem estimate {K t s d : ℝ} (p : 0 < K) (h : s^2 ≤ K*d) :
    (t^2 - d + 2*t*s)^2 ≤ (K+1) * (t^2+d)^2 := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg (K*(t^2-d)-2*t*s),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*t^2),
    mul_nonneg (sq_nonneg t) (mul_nonneg p.le (sub_nonneg.mpr h))]

theorem whole (p : 0 < k) :
    |gap (cols k) x univ| ≤ 1/Real.sqrt ((k:ℝ)+1)*E x univ := by
  have a : (0:ℝ) < k := by exact_mod_cast p
  have u : total k x ^2 ≤ (k:ℝ)*en k x := by
    simpa [total,en,E] using sumEstimate univ (fun i : Fin k => x (some i))
  have e : E x univ = (x none)^2 + en k x := Fintype.sum_option _
  have z := estimate (t:=x none) a u
  rw [← quadratic _ _ p,← e,mul_pow] at z
  have r : 0 < (k:ℝ)+1 := by positivity
  have w : 0 ≤ E x univ := sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,div_pow,one_pow,Real.sq_sqrt r.le,one_div,inv_mul_eq_div]
  apply (le_div_iff₀ r).mpr
  apply le_of_mul_le_mul_left _ r
  linarith

theorem restricted (p : 0 < k) : RIP (cols k) (k+1) (1/Real.sqrt ((k:ℝ)+1)) := by
  intro S _ x
  let y := fun i => if i ∈ S then x i else 0
  have e : E y univ = E x S := by simp [E,y,ite_pow,sum_ite_mem]
  have m : W (cols k) y univ = W (cols k) x S := by simp [W,y,ite_smul,sum_ite_mem]
  have h := whole k y p
  rwa [gap,e,m] at h

def trueSet := (univ : Finset (J k)).erase none
def input (j : J k) : ℝ := if j = none then 0 else 1

theorem length : (trueSet k).card = k := by
  rw [trueSet,card_erase_of_mem (mem_univ _),card_univ]
  simp [J]

theorem supported (i : J k) (h : i ∈ trueSet k) : input k i ≠ 0 := by
  rw [input,if_neg (mem_erase.mp h).1];exact one_ne_zero

theorem tie (p : 0 < k) (i : J k) :
    cor (cols k) (W (cols k) (input k) (trueSet k)) i = (k:ℝ)/(k+1) := by
  have e : W (cols k) (input k) (trueSet k) = W (cols k) (input k) univ := by
    apply sum_subset (subset_univ _)
    intro j _ h
    have q : j = none := by simpa [trueSet] using h
    simp [q,input]
  rw [e]
  cases i with
  | none =>
    rw [extraCor _ _ p]
    simp [total,input,div_eq_mul_inv]
  | some j =>
    rw [goodCor _ _ p]
    simp [input]

theorem fails (p : 0 < k) :
    RIP (cols k) (k+1) (1/Real.sqrt ((k:ℝ)+1)) ∧ (trueSet k).card = k ∧
    (∀ i ∈ trueSet k,input k i ≠ 0) ∧ (none : J k) ∉ trueSet k ∧
    ∀ i, |cor (cols k) (W (cols k) (input k) (trueSet k)) i| ≤
      |cor (cols k) (W (cols k) (input k) (trueSet k)) none| :=
  ⟨restricted k p,length k,supported k,by simp [trueSet],fun i => by rw [tie _ p,tie _ p]⟩

end
end GreedyEdge
