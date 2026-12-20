import Capacity
import Threshold
open SmallP Sparse
namespace Capacity
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (p : ℝ)
omit [Fintype I] [DecidableEq I] in
theorem triangle (hp : 0 < p) (p1 : p ≤ 1) (x y : I → ℝ) (s : Finset I) :
    mass p (x-y) s ≤ mass p x s + mass p y s := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp.le).trans
    (subadd (abs_nonneg _) (abs_nonneg _) hp p1)

theorem robust (hp : 0 < p) (p1 : p ≤ 1) : safe A k p → stable A k p := by
  rintro ⟨C,c,h⟩
  have pos : 0 < C-1 := by linarith
  refine ⟨2*(C+1)/(C-1),by have : 0 < C := (by linarith); positivity,?_⟩
  intro x y a b s l
  have i := triangle p hp p1 y (y-x) s
  rw [sub_sub_cancel] at i
  have j := triangle p hp p1 y x sᶜ
  have t := h (y-x) (by rw [map_sub,a,sub_self]) s l
  rw [← split p y s,← split p x s] at b
  rw [← split p (y-x) s,div_mul_eq_mul_div,le_div_iff₀ pos]
  have bd : mass p (y-x) sᶜ ≤ mass p (y-x) s + 2*mass p x sᶜ := by linarith
  have r := mul_le_mul_of_nonneg_left bd (by linarith : 0 ≤ C+1)
  linarith

theorem tailExact (hp : 0 < p) : stable A k p → exactP A k p := by
  rintro ⟨M,_,h⟩ x hx y e ne
  apply lt_of_not_ge
  intro q
  have bound := h x y e q (supp x) hx
  have z : mass p x (supp x)ᶜ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have r := not_not.mp ((Sparse.mem x i).mpr.mt (Finset.mem_compl.mp hi))
    rw [r,abs_zero,Real.zero_rpow hp.ne']
  rw [z,mul_zero] at bound
  exact not_le_of_gt (positive p _ (sub_ne_zero.mpr ne)) bound

theorem equivalent (hp : 0 < p) (p1 : p ≤ 1) : exactQ A k p ↔ stable A k p :=
  (normRule A k hp).symm.trans
    ⟨fun h => robust A k p hp p1 (safeRule A k p (uniform A k p hp
      ((halfRule A k p).mp (reverseRule _ _ hp h)))),tailExact A k p hp⟩

-- T3370: the expression in the denominator vanishes for exactly s = 1,2,3,4
-- among positive integer sparsities. This does not negate the separate theorem.
def index (s : ℕ) := ⌊Real.sqrt (3/2)*(s:ℝ)⌋₊
def denominator (s : ℕ) :=
  8*((index s:ℝ)-s)*(3*(s:ℝ)-2*index s)
theorem denominatorTest (s : ℕ) (hs : 0 < s) :
    denominator s = 0 ↔ s ≤ 4 := by
  let a := Real.sqrt (3/2)
  have ap : 0 < a := by unfold a; positivity
  have aq : a^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have l : (6:ℝ)/5 < a := by nlinarith
  have u : a < (5:ℝ)/4 := by nlinarith
  have x : (0:ℝ) < s := by exact_mod_cast hs
  have z : 0 ≤ a*(s:ℝ) := (mul_pos ap x).le
  have e : (index s:ℝ) ≤ a*(s:ℝ) := Nat.floor_le z
  have y : 0 < 3*(s:ℝ)-2*index s := by nlinarith
  unfold denominator
  rw [mul_eq_zero,or_iff_left y.ne',mul_eq_zero,or_iff_right (by norm_num : (8:ℝ) ≠ 0),
    sub_eq_zero,Nat.cast_inj,index,Nat.floor_eq_iff z]
  change ((s:ℝ) ≤ a*s ∧ a*s < (s:ℝ)+1) ↔ _
  constructor
  · intro w
    by_contra! r
    have r' : (5:ℝ) ≤ s := by exact_mod_cast (show 5 ≤ s by omega)
    nlinarith [w.2]
  · intro r
    have r' : (s:ℝ) ≤ 4 := by exact_mod_cast r
    constructor <;> nlinarith
end
end Capacity
