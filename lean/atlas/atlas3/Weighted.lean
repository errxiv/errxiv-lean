import Profiles

namespace Cost
structure Price where
  kernel : ℝ
  room : ℝ
  stable : ℝ
  preserve : ℝ
  k0 : 0 ≤ kernel
  r0 : 0 ≤ room
  s0 : 0 ≤ stable
  p0 : 0 ≤ preserve

noncomputable section
variable (c : Price)

def charge (e : Env) (s : Finset Atom) := (s.card:ℝ) +
  (if e.kernel then c.kernel else 0) + (if e.strictSize then c.room else 0) +
  (if e.stableSize then c.stable else 0) + (if e.sum then c.preserve else 0)
def value := 1 + min 2 (c.kernel + min 1 c.stable) + min 1 c.preserve
def choose : Env where
  kernel := decide (c.kernel + min 1 c.stable ≤ 2)
  strictSize := false
  stableSize := decide (c.kernel + min 1 c.stable ≤ 2 ∧ c.stable ≤ 1)
  sum := decide (c.preserve ≤ 1)

def joint (e : Env) : ℝ :=
  if e.kernel then c.kernel + (if e.stableSize then c.stable else 1)
  else 2 + (if e.stableSize then c.stable else 0)

theorem splitCost (e : Env) :
    charge c e (starters e) = 1 + joint c e + (if e.sum then c.preserve else 1) +
      (if e.strictSize then c.room else 0) := by
  unfold charge
  rw [(allProfiles e).2.1]
  rcases e with ⟨k,r,s,p⟩
  cases k <;> cases r <;> cases s <;> cases p <;>
    simp [required,joint] <;> ring

theorem entryBound (e : Env) : min 2 (c.kernel + min 1 c.stable) ≤ joint c e := by
  unfold joint
  split
  · refine (min_le_right _ _).trans (add_le_add_left ?_ _)
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  · refine (min_le_left _ _).trans (le_add_of_nonneg_right ?_)
    split
    · exact c.s0
    · exact le_rfl

theorem bound (e : Env) (s : Finset Atom) (h : achieves e s) : value c ≤ charge c e s := by
  have se : (starters e).card ≤ s.card := (allProfiles e).2.1.le.trans (minSize e s h)
  have lo : min 1 c.preserve ≤ (if e.sum then c.preserve else 1) := by
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  have rr : (0:ℝ) ≤ (if e.strictSize then c.room else 0) := by
    split
    · exact c.r0
    · exact le_rfl
  have overall : value c ≤ charge c e (starters e) := by
    rw [splitCost]
    unfold value
    linarith [entryBound c e]
  apply overall.trans
  unfold charge
  linarith [show ((starters e).card:ℝ) ≤ s.card by exact_mod_cast se]

theorem priceOpt : charge c (choose c) (starters (choose c)) = value c := by
  have left : joint c (choose c) = min 2 (c.kernel + min 1 c.stable) := by
    by_cases h : c.kernel + min 1 c.stable ≤ 2
    · rw [min_eq_right h]
      simp [joint,choose,h]
      split
      · rename_i t; exact (min_eq_right t).symm
      · rename_i t; exact (min_eq_left (le_of_not_ge t)).symm
    · rw [min_eq_left (le_of_not_ge h)]
      simp [joint,choose,h]
  have right : (if (choose c).sum then c.preserve else 1) = min 1 c.preserve := by
    by_cases h : c.preserve ≤ 1
    · simp [choose,h,min_eq_right h]
    · simp [choose,h,min_eq_left (le_of_not_ge h)]
  rw [splitCost,left,right]
  simp [value,choose]

theorem weightedMinimum :
    IsLeast {r : ℝ | ∃ e s, achieves e s ∧ charge c e s = r} (value c) := by
  refine ⟨⟨choose c,starters (choose c),achievesStarters _,priceOpt c⟩,?_⟩
  rintro _ ⟨e,s,h,rfl⟩
  exact bound c e s h
end
end Cost
