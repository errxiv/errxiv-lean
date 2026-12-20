import Hilbert
import Extend

namespace Allocation
variable {I J : Type} [Fintype I] [Fintype J]
-- Matrix columns carry demand d, rows have capacity b. No ordering needed.
def fits (b : I → ℝ) (d : J → ℝ) :=
  ∃ s : I → J → ℝ, (∀ i j, 0 ≤ s i j) ∧ (∀ j, ∑ i, s i j = d j) ∧
    ∀ i, ∑ j, s i j ≤ b i
theorem total (b : I → ℝ) (d : J → ℝ) (hb : ∀ i, 0 ≤ b i) (hd : ∀ j, 0 ≤ d j) :
    fits b d ↔ (∑ j, d j) ≤ ∑ i, b i := by
  constructor
  · rintro ⟨s,_,c,r⟩
    simp_rw [← c]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => r i
  · intro h
    by_cases pos : 0 < ∑ i, b i
    · refine ⟨fun i j => b i*d j/(∑ l, b l),fun i j =>
        div_nonneg (mul_nonneg (hb i) (hd j)) pos.le,?_,?_⟩
      · intro j
        rw [← Finset.sum_div,← Finset.sum_mul,mul_comm,mul_div_cancel_right₀ _ pos.ne']
      · intro i
        rw [← Finset.sum_div,← Finset.mul_sum,div_le_iff₀ pos]
        exact mul_le_mul_of_nonneg_left h (hb i)
    · refine ⟨fun _ _ => 0,fun _ _ => le_rfl,?_,fun i => by simpa using hb i⟩
      intro j
      have sj : d j ≤ ∑ k, d k := Finset.single_le_sum (f := d)
        (fun k _ => hd k) (Finset.mem_univ j)
      simp only [Finset.sum_const_zero]
      exact le_antisymm (hd j) (sj.trans (h.trans (le_of_not_gt pos)))

-- a is the middle block, d the last block, u=(leading mass + slack)/k.
theorem division (a : I → ℝ) (d : J → ℝ) (u : ℝ)
    (ha : ∀ i, a i ≤ u) (hd : ∀ j, 0 ≤ d j) :
    (∃ s : I → J → ℝ, (∀ i j, 0 ≤ s i j) ∧ (∀ j, ∑ i, s i j = d j) ∧
      ∀ i, a i + ∑ j, s i j ≤ u) ↔
      (∑ i, a i) + ∑ j, d j ≤ Fintype.card I * u := by
  have v := total (fun i => u-a i) d (fun i => sub_nonneg.mpr (ha i)) hd
  simp only [fits,le_sub_iff_add_le',Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at v
  exact v
end Allocation

namespace SparseQP
variable {I : Type} [Fintype I]
-- R is a nonnegative quadratic remainder. For least squares it is
-- ‖A h‖²/2. c is the correlation at the proposed solution x.
def budget (c x : I → ℝ) (w : ℝ) :=
  (∀ i, |c i| ≤ w) ∧ (∀ i, c i * x i = w * |x i|) ∧
  (∀ i, x i = 0 → |c i| < w)
def slack (c x h : I → ℝ) (w : ℝ) (i : I) :=
  w * |x i + h i| - w * |x i| - c i * h i
theorem strict (c x : I → ℝ) (w : ℝ) (b : budget c x w)
    (R : (I → ℝ) → ℝ) (pos : ∀ h, 0 ≤ R h)
    (rank : ∀ h, R h = 0 → (∀ i, x i = 0 → h i = 0) → h = 0) :
    ∀ h, h ≠ 0 → 0 < R h + ∑ i, slack c x h w i := by
  intro h hn
  have nonneg (i : I) : 0 ≤ slack c x h w i := by
    have m : c i * (x i+h i) ≤ w * |x i+h i| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (b.1 i) (abs_nonneg _)
    unfold slack
    rw [mul_add,b.2.1 i] at m
    linarith
  by_contra! fail
  have sum0 : 0 ≤ ∑ i, slack c x h w i := Finset.sum_nonneg fun i _ => nonneg i
  apply hn
  apply rank h (by linarith [pos h])
  intro i hi
  by_contra ne
  have low := Finset.single_le_sum (f := slack c x h w)
    (fun j _ => nonneg j) (Finset.mem_univ i)
  have lt : c i*h i < w*|h i| := by
    apply (le_abs_self _).trans_lt
    rw [abs_mul]
    exact mul_lt_mul_of_pos_right (b.2.2 i hi) (abs_pos.mpr ne)
  have p : 0 < slack c x h w i := by simpa [slack,hi,sub_pos] using lt
  linarith [pos h]
theorem objective (c x : I → ℝ) (w : ℝ) (b : budget c x w)
    (R cost : (I → ℝ) → ℝ) (pos : ∀ h, 0 ≤ R h)
    (rank : ∀ h, R h = 0 → (∀ i, x i = 0 → h i = 0) → h = 0)
    (expansion : ∀ h, cost (x+h) - cost x =
      R h - (∑ i, c i*h i) + w*((∑ i, |x i+h i|) - ∑ i, |x i|)) :
    ∀ y, y ≠ x → cost x < cost y := by
  intro y ne
  have e := strict c x w b R pos rank (y-x) (sub_ne_zero.mpr ne)
  simp only [slack,Finset.sum_sub_distrib,← Finset.mul_sum] at e
  have u := expansion (y-x)
  rw [add_sub_cancel] at u
  linarith
end SparseQP

open Lean Elab Command
run_cmd do
  for n in [`Allocation.total,`Allocation.division,`SparseQP.strict,`SparseQP.objective] do
    let axs ← collectAxioms n
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unexpected axioms"
    IO.println s!"CHECK {n}"

namespace SparseQP
-- For a linear programme the correlation is a dual witness and annihilates
-- the measurement kernel. A positive penalty away from the fibre permits
-- reusing the exact same strictly-positive-slack lemma.
variable {I F : Type} [Fintype I] [AddCommGroup F]
theorem basisPursuit (A : (I → ℝ) →+ F) (c x : I → ℝ) (b : budget c x 1)
    (dual : ∀ h, A h = 0 → (∑ i, c i*h i) = 0)
    (rank : ∀ h, A h = 0 → (∀ i, x i = 0 → h i = 0) → h = 0) :
    ∀ y, A y = A x → y ≠ x → (∑ i, |x i|) < ∑ i, |y i| := by
  classical
  intro y eq ne
  have z : A (y-x) = 0 := by rw [map_sub,eq,sub_self]
  let R (h : I → ℝ) : ℝ := if A h = 0 then 0 else 1
  have r0 (h) : 0 ≤ R h := by unfold R;split <;> norm_num
  have rr (h) (hr : R h = 0) : A h = 0 := by
    by_contra hn
    simp [R,hn] at hr
  have e := strict c x 1 b R r0 (fun h hr => rank h (rr h hr)) (y-x) (sub_ne_zero.mpr ne)
  simp only [R,z,if_true,zero_add,slack,one_mul,Finset.sum_sub_distrib,dual _ z,sub_zero,
    Pi.sub_apply,add_sub_cancel,sub_pos] at e
  have t := dual _ z
  simp only [Pi.sub_apply] at t
  rw [t,sub_pos] at e
  exact e
end SparseQP

namespace RestrictedGram
variable {E : Type} [NormedAddCommGroup E] (G J : E → E) (δ : ℝ)
def direct := ∀ x, (1-δ)*‖x‖ ≤ ‖G x‖ ∧ ‖G x‖ ≤ (1+δ)*‖x‖
def inverse := ∀ x, ‖x‖ / (1+δ) ≤ ‖J x‖ ∧ ‖J x‖ ≤ ‖x‖ / (1-δ)
theorem transport (left : ∀ x, J (G x) = x) (right : ∀ x, G (J x) = x)
    (lo : 0 ≤ δ) (hi : δ < 1) : direct G δ ↔ inverse J δ := by
  have a : 0 < 1+δ := by linarith
  have b : 0 < 1-δ := by linarith
  constructor
  · intro h x
    have e := h (J x)
    rw [right] at e
    rw [div_le_iff₀ a,le_div_iff₀ b]
    exact ⟨by linarith [e.2],by linarith [e.1]⟩
  · intro h x
    have e := h (G x)
    rw [left,div_le_iff₀ a,le_div_iff₀ b] at e
    exact ⟨by linarith [e.2],by linarith [e.1]⟩
end RestrictedGram

run_cmd do
  for n in [`SparseQP.basisPursuit,`RestrictedGram.transport] do
    let axs ← collectAxioms n
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unexpected axioms"
    IO.println s!"CHECK {n}"
