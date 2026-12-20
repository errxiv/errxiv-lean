import Wide
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Precise
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

omit [DecidableEq I] in
theorem distortion (h : I → ℝ) :
    |slope x h| ≤ Real.sqrt ((supp x).card : ℝ) * norm2 (supp x) h := by
  let d := fun i => sign (x i)
  have h1 : norm2 (supp x) d = Real.sqrt ((supp x).card : ℝ) := by
    have v (i : I) (hi : i ∈ supp x) : d i ^ 2 = 1 := by
      rcases lt_or_gt_of_ne ((Sparse.mem _ _).mp hi) with a|a
      · norm_num [d,sign,a]
      · norm_num [d,sign,a,not_lt.mpr a.le]
    unfold norm2 E
    rw [sum_congr rfl v]
    simp
  rw [← h1,slope, ← sum_subset (subset_univ (supp x)) (f := fun i => sign (x i) * h i)]
  · exact cs _ _ _
  · intro i _ hi
    simp [Sparse.mem] at hi
    simp [hi,sign]

/-- Below the dimensional floor, risk itself already enforces uniqueness. -/
theorem free {L : ℝ} (r : risk M x L) (small : ((supp x).card:ℝ)*L^2 < 1) :
    strictDual M x := by
  have bound : Real.sqrt ((supp x).card:ℝ) * L < 1 := by
    have a : (Real.sqrt ((supp x).card:ℝ) * L)^2 < 1 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact small
    nlinarith
  rw [← LocalCert.fixed,FibreTest.strict]
  intro h z ne
  change M h = 0 at z
  by_contra! bad
  have size := r h z bad
  have u := (distortion x h).trans (mul_le_mul_of_nonneg_left size (Real.sqrt_nonneg _))
  rw [← mul_assoc] at u
  have p : 0 < |slope x h| := by
    refine lt_of_le_of_ne (abs_nonneg _) ?_
    intro e
    rw [← e,mul_zero] at size
    exact ne (zero x h size (bad.trans e.ge))
  exact (not_lt_of_ge u) (by simpa using mul_lt_mul_of_pos_right bound p)

def fixedSize (k : ℕ) (L e q : ℝ) := ∀ (J Z : Type) [Fintype J] [DecidableEq J]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (N : (J → ℝ) →L[ℝ] Z) (y : J → ℝ),
    (supp y).card = k → risk N y L → near N y e q → strictDual N y

theorem empty (L e q : ℝ) : fixedSize 0 L e q := by
  intro _ _ _ _ _ _ N y k r _
  exact free N y r (by simp [k])

theorem many (n : ℕ) (L e q : ℝ) (hL : 0 ≤ L) (he : 0 ≤ e) (hq : 0 ≤ q) :
    fixedSize (n+2) L e q ↔ (n+2:ℝ)*L^2 < 1 ∨ q+L*e < 1 := by
  constructor
  · intro all
    by_contra! bad
    obtain ⟨v,r,_,f,h⟩ := border n L hL bad.1
    exact f (all _ _ _ _ (card n) ((r L).mpr le_rfl) ((h e q he hq).mpr bad.2))
  · intro a _ _ _ _ _ _ N y k r h
    rcases a with b|b
    · apply free N y r
      rw [k]
      push_cast
      exact b
    · exact guarantee N y h he hq r b

def one : Fin 2 → ℝ := ![1,0]
def v1 : Fin 2 → ℝ := ![1,1]
def measure := Project.instrument v1 1 1

theorem singleton (L e q : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q) :
    fixedSize 1 L e q ↔ L < 1 ∨ q+e < 1 := by
  constructor
  · intro all
    by_contra! bad
    have xs : supp one = {0} := by ext i;fin_cases i <;> simp [one,supp]
    have r : risk measure one L := by
      intro h z c
      exact (viaSingle measure one xs h z c).trans (by simpa using mul_le_mul_of_nonneg_right bad.1 (abs_nonneg (slope one h)))
    have l : line measure v1 := Project.kernel _ _ _ rfl one_ne_zero
    have f : |slope one v1| = 1 := by norm_num [slope,one,v1,sign,Fin.sum_univ_succ]
    have d : outside one v1 = 1 := by norm_num [outside,one,v1,Fin.sum_univ_succ]
    have a : norm2 (supp one) v1 = 1 := by norm_num [xs,norm2,E,v1]
    have j : near measure one e q := by rw [l.fit one he hq,f,d,a];linarith [bad.2]
    have z := all _ _ _ _ (by simp [xs]) r j
    simp [l.localStrict one,f,d] at z
  · intro d _ _ _ _ _ _ N y k r h
    obtain ⟨i,u⟩ := Finset.card_eq_one.mp k
    rcases d with b|b
    · have a : risk N y (max 0 L) := fun v z c => (r v z c).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      apply free N y a
      rw [k]
      norm_num
      rcases le_total 0 L with p|p
      · rw [max_eq_right p,abs_of_nonneg p]; exact b
      · rw [max_eq_left p];norm_num
    · exact guarantee N y h he hq (viaSingle N y u) (by linarith)

theorem arbitrary (L e q : ℝ) (hL : 0 ≤ L) (he : 0 ≤ e) (hq : 0 ≤ q) :
    Threshold.uniform L e q ↔ L = 0 ∨ q+L*e < 1 := by
  constructor
  · intro a
    by_cases h : L = 0
    · exact Or.inl h
    have pos := sq_pos_of_ne_zero h
    obtain ⟨n,p⟩ := exists_nat_gt (1/L^2)
    have t := (div_lt_iff₀ pos).mp p
    have u : fixedSize (n+2) L e q := fun J Z _ _ _ _ N y _ => a J Z N y
    exact Or.inr (((many n L e q hL he hq).mp u).resolve_left (by nlinarith))
  · intro b _ _ _ _ _ _ N y r c
    rcases b with z|g
    · exact free N y r (by simp [z])
    · exact guarantee N y c he hq r g

end Precise
end
end PaperLab
