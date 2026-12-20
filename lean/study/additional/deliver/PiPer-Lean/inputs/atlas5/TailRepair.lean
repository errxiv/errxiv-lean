import TailEvents
namespace TailRepair
noncomputable section
-- s is a nonnegative normalized singular value. r is sqrt(k/n).
def band (r s : ℝ) := 1-2*r ≤ s ∧ s ≤ 1+2*r
def sqBound (r : ℝ) := 4*r+4*r^2
def invBound (r : ℝ) := 1/(1-2*r)^2 - 1

theorem corr (r s : ℝ) (_p : 0 ≤ r) (q : r < 1/2) (h : band r s) :
    (1-2*r)^2 ≤ s^2 ∧ s^2 ≤ (1+2*r)^2 ∧
    1/(1+2*r)^2 ≤ 1/s^2 ∧ 1/s^2 ≤ 1/(1-2*r)^2 := by
  have u : 0 < 1-2*r := by linarith
  have v := u.trans_le h.1
  have a := pow_le_pow_left₀ u.le h.1 2
  have b := pow_le_pow_left₀ v.le h.2 2
  exact ⟨a,b,one_div_le_one_div_of_le (pow_pos v 2) b,one_div_le_one_div_of_le (pow_pos u 2) a⟩

theorem forward (r c : ℝ) (p : 0 ≤ r) :
    (∀ s, 0 ≤ s → band r s → |s^2-1| ≤ c) ↔ sqBound r ≤ c := by
  constructor
  · intro h
    have a := (abs_le.mp (h (1+2*r) (by linarith) ⟨by linarith,le_rfl⟩)).2
    unfold sqBound
    linarith
  · rintro a s v ⟨l,u⟩
    have b := pow_le_pow_left₀ v u 2
    unfold sqBound at a
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s-1)]

theorem backward (r c : ℝ) (p : 0 ≤ r) (q : r < 1/2) :
    (∀ s, 0 < s → band r s → |1/s^2-1| ≤ c) ↔ invBound r ≤ c := by
  have l : 0 < 1-2*r := by linarith
  constructor
  · intro h
    exact (abs_le.mp (h (1-2*r) l ⟨le_rfl,by linarith⟩)).2
  · intro a s _ h
    obtain ⟨_,_,b,d⟩ := corr r s p q h
    have t : 2 ≤ 1/(1-2*r)^2 + 1/(1+2*r)^2 := by
      have t1 : 1+4*r ≤ 1/(1-2*r)^2 := by
        rw [le_div_iff₀ (pow_pos l 2)]
        nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 3-4*r by linarith)]
      have t2 : 1-4*r ≤ 1/(1+2*r)^2 := by
        rw [le_div_iff₀ (pow_pos (show 0 < 1+2*r by linarith) 2)]
        nlinarith [mul_nonneg (sq_nonneg r) p]
      linarith
    unfold invBound at a
    rw [abs_le]
    constructor <;> linarith

theorem constants (r : ℝ) (p : 0 < r) (q : r < 1/2) :
    4*r < sqBound r ∧ 4*r < invBound r := by
  unfold sqBound invBound
  constructor
  · nlinarith
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (pow_pos (show 0 < 1-2*r by linarith) 2)]
    nlinarith [mul_pos (pow_pos p 2) (show 0 < 3-4*r by linarith)]

-- A downstream lower bound on the inverse uses only the *upper* singular tail.
theorem quarter (r : ℝ) (p : 0 ≤ r) :
    (∀ s : ℝ, 0 < s → s ≤ 1+2*r → 1/4 ≤ 1/s^2) ↔ r ≤ 1/2 := by
  constructor
  · intro h
    have u : 0 < 1+2*r := by linarith
    have a := (le_div_iff₀ (pow_pos u 2)).mp (h _ u le_rfl)
    nlinarith
  · intro q s a b
    rw [le_div_iff₀ (pow_pos a 2)]
    nlinarith
end
end TailRepair
