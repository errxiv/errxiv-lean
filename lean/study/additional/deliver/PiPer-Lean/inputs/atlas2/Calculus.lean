import Directions
import Mathlib.Tactic.FieldSimp

namespace CalcProx
-- W1983579205 Lemma 2.5 and W2006262045 Lemma 2.6, clauses (i)–(iv).
-- A single change of variables. No existence or uniqueness assumption.
def best (f : ℝ → ℝ) (x p : ℝ) := ∀ z, f p + (p-x)^2/2 ≤ f z + (z-x)^2/2

theorem change (f g : ℝ → ℝ) (x p a b c u v : ℝ) (ha : a ≠ 0)
    (hd : 0 < a^2+c)
    (formula : ∀ t, g (a*t+b) = f t + c*t^2/2 + u*t + v) :
    best g x (a*p+b) ↔ best (fun t => f t / (a^2+c)) ((a*(x-b)-u)/(a^2+c)) p := by
  let d := a^2+c
  let q := (a*(x-b)-u)/d
  have hn : d ≠ 0 := hd.ne'
  have eq (z : ℝ) :
      (g (a*z+b) + (a*z+b-x)^2/2) - (g (a*p+b) + (a*p+b-x)^2/2) =
        d * ((f z / d + (z-q)^2/2) - (f p / d + (p-q)^2/2)) := by
    rw [formula,formula]
    unfold q
    field_simp
    unfold d
    ring
  constructor
  · intro H z
    have h := sub_nonneg.mpr (H (a*z+b))
    rw [eq] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hd)
  · intro H y
    let z := (y-b)/a
    have yz : y = a*z+b := by unfold z;field_simp
    have h := mul_nonneg hd.le (sub_nonneg.mpr (H z))
    rw [yz]
    apply sub_nonneg.mp
    rw [eq]
    exact h

theorem quadratic (f : ℝ → ℝ) (x p c u v : ℝ) (hc : 0 ≤ c) :
    best (fun t => f t + c*t^2/2 + u*t + v) x p ↔
    best (fun t => f t / (1+c)) ((x-u)/(1+c)) p := by
  simpa using change f (fun t => f t + c*t^2/2 + u*t + v) x p 1 0 c u v
    one_ne_zero (by linarith) (by intro t; simp)
theorem shift (f : ℝ → ℝ) (x p b : ℝ) :
    best (fun t => f (t-b)) x (p+b) ↔ best f (x-b) p := by
  simpa using change f (fun t => f (t-b)) x p 1 b 0 0 0 one_ne_zero
    (by norm_num) (by intro t; simp)
theorem scale (f : ℝ → ℝ) (x p a : ℝ) (ha : a ≠ 0) :
    best (fun t => f (t/a)) x (a*p) ↔ best (fun t => f t / a^2) (x/a) p := by
  have e : a*x/a^2 = x/a := by field_simp;ring
  simpa [e] using change f (fun t => f (t/a)) x p a 0 0 0 0 ha
    (by simpa using sq_pos_of_ne_zero ha) (by intro t; simp [ha])
theorem reflect (f : ℝ → ℝ) (x p : ℝ) :
    best (fun t => f (-t)) x (-p) ↔ best f (-x) p := by
  simpa [div_neg] using scale f x p (-1) (by norm_num)
end CalcProx

namespace ScalarExt
open Proximal
variable (P : ℝ → ℝ)
def residualFirm := firm (fun x => x-P x)
def averaged := ∃ T : ℝ → ℝ, (∀ x y, |T x - T y| ≤ |x-y|) ∧ ∀ x, P x = (x+T x)/2
def increasingLip := Monotone P ∧ ∀ x y, |P x-P y| ≤ |x-y|
def residualGraph := ∀ x y, 0 ≤ (P x-P y)*((x-P x)-(y-P y))
def energyBound := ∀ x y, (P x-P y)^2 + ((x-P x)-(y-P y))^2 ≤ (x-y)^2
def nonexpansive := ∀ x y, |P x-P y| ≤ |x-y|
def steps := ∀ x y, P y = y → (P x-y)^2 + (x-P x)^2 ≤ (x-y)^2
theorem residual : firm P ↔ residualFirm P := by
  unfold residualFirm firm
  dsimp only
  constructor <;> intro H x y <;> linarith only [H x y]
theorem graph : firm P ↔ residualGraph P := by
  constructor <;> intro H x y <;> nlinarith only [H x y]
theorem energy : firm P ↔ energyBound P := by
  constructor <;> intro H x y <;> nlinarith only [H x y]
theorem average : reflected P ↔ averaged P := by
  constructor
  · intro H
    exact ⟨fun x => 2*P x-x,H,fun x => by ring⟩
  · rintro ⟨T,h,e⟩ x y
    have a : ∀ z, 2*P z-z = T z := fun z => by linarith [e z]
    rw [a,a]
    exact h x y
theorem inc : intervals P ↔ increasingLip P := by
  constructor
  · intro H
    have m := ((ordered_iff P).mpr H).1
    refine ⟨m,?_⟩
    intro x y
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (m h)),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [(H x y h).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr (m h)),abs_of_nonneg (sub_nonneg.mpr h)]
      exact (H y x h).2
  · rintro ⟨m,H⟩ x y h
    have a := H y x
    rw [abs_of_nonneg (sub_nonneg.mpr (m h)),abs_of_nonneg (sub_nonneg.mpr h)] at a
    exact ⟨sub_nonneg.mpr (m h),a⟩
theorem lip : increasingLip P → nonexpansive P := fun h => h.2
theorem step : energyBound P → steps P := by
  intro H x y h
  simpa only [h,sub_self,sub_zero] using H x y
theorem reflection_counter : nonexpansive (fun x => -x) ∧ ¬ firm (fun x => -x) := by
  constructor
  · intro x y
    rw [show -x - -y = -(x-y) by ring,abs_neg]
  · intro H
    have := H 1 0
    norm_num at this
end ScalarExt
