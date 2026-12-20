import MedianBound
open Finset RangeCert
namespace MedianBound
noncomputable section
variable (s k : ℕ)
abbrev X (s : ℕ) := Fin (2*s+1) → ℝ
def measure : X s →ₗ[ℝ] (Fin (2*s) → ℝ) where
  toFun x i := x i.succ - x 0
  map_add' x y := by ext; simp;ring
  map_smul' c x := by ext; simp;ring
theorem same (x : X s) (t : ℝ) : measure s (slide x t) = measure s x := by
  ext i;simp [measure,slide]
theorem fibre (x y : X s) (e : measure s y = measure s x) :
    ∃ t : ℝ, y = slide x t := by
  refine ⟨x 0-y 0,?_⟩
  funext i
  induction i using Fin.cases with
  | zero => simp [slide]
  | succ i =>
    have h := congrFun e i
    simp [measure] at h
    unfold slide
    linarith
def opt (x y : X s) := measure s y = measure s x ∧
    ∀ z, measure s z = measure s x → cost y univ ≤ cost z univ
theorem error (x : X s) (t : ℝ) :
    cost (x-slide x t) univ = (2*(s:ℝ)+1)*|t| := by
  simp [cost,slide]
theorem necessaryBest (x : X s) (t : ℝ) :
    opt s x (slide x t) ↔ best x t := by
  constructor
  · exact fun h u => h.2 _ (same _ _ u)
  · intro h
    refine ⟨same _ _ _,fun z e => ?_⟩
    obtain ⟨v,rfl⟩ := fibre _ _ _ e
    exact h v
def all (B : ℝ) := ∀ x y : X s, opt s x y → ∀ K : Finset (Fin (2*s+1)),
     K.card = k → cost (x-y) univ ≤ B * cost x Kᶜ
def binary (B : ℝ) := ∀ S K : Finset (Fin (2*s+1)), S.card = s+1 → K ⊆ S → K.card = k →
    ∀ x : X s, (∀ i, x i = if i ∈ S then 1 else 0) → ∀ y, opt s x y →
    cost (x-y) univ ≤ B * cost x Kᶜ
def limit (B : ℝ) := 2*(s:ℝ)+1 ≤ B*(s+1-(k:ℝ))

theorem focus (B : ℝ) : all s k B → binary s k B :=
  fun h _ K _ _ c x _ y opt => h x y opt K c

theorem recover (hk : k ≤ s) (B : ℝ) (p : 0 ≤ B) (q : limit s k B) : all s k B := by
  intro x y o K c
  obtain ⟨t,rfl⟩ := fibre s x y o.1
  have l := tail x t ((necessaryBest s x t).mp o) s (by simp) K (c.trans_le hk)
  rw [c] at l
  rw [error]
  refine (mul_le_mul_of_nonneg_right q (abs_nonneg t)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left l p
end
end MedianBound
