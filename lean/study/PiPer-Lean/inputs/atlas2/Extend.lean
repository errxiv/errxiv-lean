import Calculus

namespace ScalarExt
variable (P : ℝ → ℝ)
def orbit (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => P (orbit x n)
def telescope := ∀ x y, P y = y → ∀ n : ℕ,
  (orbit P x n-y)^2 + (∑ i ∈ Finset.range n, (orbit P x i-orbit P x (i+1))^2) ≤ (x-y)^2
theorem stepOrbit : steps P ↔ telescope P := by
  constructor
  · intro H x y hy n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [orbit] at ih ⊢
      linarith only [ih,H (orbit P x n) y hy]
  · intro H x y hy
    simpa [orbit] using H x y hy 1
end ScalarExt

namespace ZeroExt
def flat (f : ℝ → ℝ) := ∀ z, f 0 + 0 * (z-0) ≤ f z
def residualZero (P : ℝ → ℝ) := 0-P 0=0
theorem zeroSlope (f : ℝ → ℝ) : flat f ↔ Zero.MinAtZero f := by simp [flat,Zero.MinAtZero]
theorem vanishes (P : ℝ → ℝ) : residualZero P ↔ Zero.Fixed P := by
  simp [residualZero,Zero.Fixed]
end ZeroExt

namespace Atlas
open Sparse Uniform
variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)

-- Kernel-free restrictions. The ≤ convention remains meaningful when n < 2k.
def columns := ∀ S : Finset (Fin n), S.card ≤ 2*p.k →
    ∀ x, (∀ i, i ∉ S → x i = 0) → p.A x = 0 → x = 0
def onSupport := ∀ S : Finset (Fin n), S.card ≤ 2*p.k →
    ∀ x y, (∀ i, i ∉ S → x i = 0) → (∀ i, i ∉ S → y i = 0) → p.A x = p.A y → x = y
theorem independent : spark p ↔ columns p := by
  constructor
  · intro H S small x hx ha
    by_contra ne
    have sub : supp x ⊆ S := fun i hi => by
      by_contra h;exact (Sparse.mem _ _).mp hi (hx i h)
    exact (not_lt_of_ge ((Finset.card_le_card sub).trans small)) (H x ha ne)
  · intro H x ha ne
    by_contra! le
    exact ne (H (supp x) le x (fun i hi => by by_contra nz; exact hi ((Sparse.mem _ _).mpr nz)) ha)
theorem restriction : columns p ↔ onSupport p := by
  constructor
  · intro H S sm x y sx sy eq
    exact sub_eq_zero.mp (H S sm (x-y) (fun i hi => by simp [sx i hi,sy i hi])
      (by rw [map_sub,eq,sub_self]))
  · intro H S sm x sx eq
    exact H S sm x 0 sx (fun _ _ => rfl) (by rw [eq,map_zero])

-- H022/H025: on each affine fibre, the fixed points at all penalty scales
-- are exactly its minima, even without convexity, compactness or attainment.
def fixedScales (x : Fin n → ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ y, p.A y = p.A x →
    M Finset.univ x ≤ M Finset.univ y + r * (M Finset.univ (y-x))^2
def optimal (x : Fin n → ℝ) := ∀ y, p.A y = p.A x → M Finset.univ x ≤ M Finset.univ y

theorem fixedOptimal (x : Fin n → ℝ) : fixedScales p x ↔ optimal p x := by
  constructor
  · intro H y hy
    by_contra! bad
    let d := M Finset.univ x - M Finset.univ y
    let b := (M Finset.univ (y-x))^2
    have positive : 0 < b+1 := by linarith [show 0 ≤ b from sq_nonneg _]
    let r := d/(b+1)
    have hr : 0 < r := div_pos (sub_pos.mpr bad) positive
    have eq : r*(b+1)=d := div_mul_cancel₀ _ positive.ne'
    have h : M Finset.univ x ≤ M Finset.univ y + r*b := H r hr y hy
    unfold d at eq
    linarith
  · intro H r hr y hy
    exact (H y hy).trans (le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _)))

def fixedFibre := allS p fun S => ∀ x : Fin n → ℝ, (∀ i, i ∉ S → x i = 0) →
    fixedScales p x ∧ ∀ y, p.A y = p.A x → fixedScales p y → y = x
def minimumUnique := allS p fun S => ∀ x : Fin n → ℝ, (∀ i, i ∉ S → x i = 0) →
    optimal p x ∧ ∀ y, p.A y = p.A x → optimal p y → y = x
theorem fibres : fixedFibre p ↔ minimumUnique p := by
  simp only [fixedFibre,minimumUnique,fixedOptimal]
theorem uniquelyBest : noDescent p ↔ minimumUnique p := by
  rw [← descent,← perturb]
  unfold exactL1 Orbit.WUnique Recovery.Unique minimumUnique allS
  simp only [Recovery.mass,ReverseTV.penalty,one_mul]
  constructor
  · intro H S hs x hx
    have opt : optimal p x := by
      intro y hy
      by_cases e : y = x
      · rw [e]
      · exact (H S hs x hx y hy e).le
    refine ⟨opt,?_⟩
    intro y hy best
    by_contra ne
    exact not_lt_of_ge (best x hy.symm) (H S hs x hx y hy ne)
  · intro H S hs x hx y hy ne
    obtain ⟨opt,unique⟩ := H S hs x hx
    apply lt_of_not_ge
    intro le
    exact ne (unique y hy fun z hz => le.trans (opt z (hz.trans hy)))

-- Weighted and signed conditions, avoiding division even when one side vanishes.
def fraction := allS p fun S => ∀ h, p.A h = 0 → (p.C+1)*M S h ≤ M Finset.univ h
def margin := allS p fun S => ∀ h, p.A h = 0 →
    (p.C-1)*M Finset.univ h ≤ (p.C+1)*(M Sᶜ h-M S h)
theorem ratio : strong p ↔ fraction p := by
  constructor <;> intro H S s h ha <;> linarith only [H S s h ha,Uniform.split S h]
theorem robustMargin : fraction p ↔ margin p := by
  constructor <;> intro H S s h ha <;> have v := H S s h ha <;>
    rw [← Uniform.split S h] at v ⊢ <;> linarith only [v]

-- For every nonnegative target only the residual sign matters on its support.
def outsideOnly := allS p fun S => ∀ h, p.A h = 0 → (∀ i, i ∉ S → 0 ≤ h i) → h = 0
theorem escaping : escape p ↔ outsideOnly p := by
  constructor
  · intro H S s h ha pos
    by_contra ne
    obtain ⟨i,hi,neg⟩ := H S s h ha ne
    exact not_lt_of_ge (pos i hi) neg
  · intro H S s h ha hn
    by_contra! no
    exact hn (H S s h ha no)
end Atlas
