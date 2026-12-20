import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Mathematical reconstruction of Vaswani et al., arXiv:1706.03762v7.
    One score row at a time, with real arithmetic and a finite set of allowed keys. -/
noncomputable section
namespace Attention

variable {I : Type*}

def dot {d : ℕ} (q k : Fin d → ℝ) : ℝ := ∑ j, q j * k j

def logit {d : ℕ} (q k : Fin d → ℝ) : ℝ := dot q k / Real.sqrt d

def mass (A : Finset I) (z : I → ℝ) : ℝ := ∑ i ∈ A, Real.exp (z i)

def weight (A : Finset I) (z : I → ℝ) (i : I) : ℝ :=
  Real.exp (z i) / mass A z

/-- A single output coordinate. Restricting A models exact exclusion before softmax. -/
def readout (A : Finset I) (z v : I → ℝ) : ℝ := ∑ i ∈ A, weight A z i * v i

def head {d : ℕ} (A : Finset I) (q : Fin d → ℝ) (keys : I → Fin d → ℝ)
    (value : I → ℝ) : ℝ := readout A (fun i => logit q (keys i)) value

theorem mass_pos (A : Finset I) (h : A.Nonempty) (z : I → ℝ) : 0 < mass A z := by
  exact Finset.sum_pos (fun i _ => Real.exp_pos (z i)) h

theorem weights_sum_one (A : Finset I) (h : A.Nonempty) (z : I → ℝ) :
    ∑ i ∈ A, weight A z i = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (mass_pos A h z).ne'

theorem readout_le (A : Finset I) (h : A.Nonempty) (z v : I → ℝ)
    (U : ℝ) (bounded : ∀ i ∈ A, v i ≤ U) : readout A z v ≤ U := by
  calc
    readout A z v ≤ ∑ i ∈ A, weight A z i * U := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (bounded i hi) (div_nonneg (Real.exp_pos _).le (mass_pos A h z).le)
    _ = (∑ i ∈ A, weight A z i) * U := (Finset.sum_mul A (weight A z) U).symm
    _ = U := by rw [weights_sum_one A h, one_mul]

/-- Both the numerator and the normalizer depend only on visible positions. -/
theorem readout_congr (A : Finset I) (z z' v v' : I → ℝ)
    (hz : ∀ i ∈ A, z i = z' i) (hv : ∀ i ∈ A, v i = v' i) :
    readout A z v = readout A z' v' := by
  have hm : mass A z = mass A z' := Finset.sum_congr rfl (fun i hi => congrArg Real.exp (hz i hi))
  apply Finset.sum_congr rfl
  intro i hi
  simp only [weight, hz i hi, hm, hv i hi]

/-- Fixed query, causal mask: any changes to keys AND values after t are invisible. -/
theorem causal_head {n d : ℕ} (t : Fin n) (q : Fin d → ℝ)
    (K K' : Fin n → Fin d → ℝ) (V V' : Fin n → ℝ)
    (hK : ∀ i ≤ t, K i = K' i) (hV : ∀ i ≤ t, V i = V' i) :
    head (Finset.univ.filter (fun i => i ≤ t)) q K V =
    head (Finset.univ.filter (fun i => i ≤ t)) q K' V' := by
  apply readout_congr
  · intro i hi
    rw [hK i (Finset.mem_filter.mp hi).2]
  · intro i hi
    exact hV i (Finset.mem_filter.mp hi).2

/-- Positional encoding for one frequency and the fixed linear mixing of its two coordinates. -/
def pe (ω p : ℝ) := (Real.sin (ω*p), Real.cos (ω*p))
def shiftPE (ω k : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.1 * Real.cos (ω*k) + x.2 * Real.sin (ω*k),
              x.2 * Real.cos (ω*k) - x.1 * Real.sin (ω*k))
  map_add' a b := by apply Prod.ext <;> dsimp <;> ring
  map_smul' a b := by apply Prod.ext <;> dsimp <;> ring

theorem pe_shift (ω p k : ℝ) : pe ω (p+k) = shiftPE ω k (pe ω p) := by
  apply Prod.ext <;> simp [pe, shiftPE, mul_add, Real.sin_add, Real.cos_add]

/-- Fixed-width heads preserve the leading dot-product count under a partition of the width. -/
theorem head_dot_count (n h dHead dModel : ℕ) (width : h * dHead = dModel) :
    h * (n*n*dHead) = n*n*dModel := by rw [← width]; ring

/-- Comparison of the leading monomials in Table 1 (attention mixing vs recurrence). -/
theorem mixing_count_lt {n d : ℕ} (hn : 0 < n) (hd : n < d) :
    n*n*d < n*d*d := by
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hd hn) (hn.trans hd)

/-- If the unscaled dot product has variance d, scaling by 1/√d has this variance
    factor. The probability assumptions yielding variance d are separate. -/
theorem variance_factor {d : ℝ} (hd : 0 < d) : (1 / Real.sqrt d)^2 * d = 1 := by
  have hs := Real.sq_sqrt hd.le
  have hn := (Real.sqrt_pos.2 hd).ne'
  field_simp [hs]

/-- Each key and value comes from its own position and q from the current one.
    Agreement of input states on the prefix therefore suffices. -/
theorem projected_prefix {X : Type*} {n d : ℕ} (t : Fin n) (x y : Fin n → X)
    (Q K : X → Fin d → ℝ) (V : X → ℝ) (agree : ∀ i ≤ t, x i = y i) :
    head (Finset.univ.filter (fun i => i ≤ t)) (Q (x t)) (K ∘ x) (V ∘ x) =
    head (Finset.univ.filter (fun i => i ≤ t)) (Q (y t)) (K ∘ y) (V ∘ y) := by
  rw [agree t le_rfl]
  apply causal_head
  · intro i hi
    exact congrArg K (agree i hi)
  · intro i hi
    exact congrArg V (agree i hi)

/-- Moment calculation behind footnote 4. X_i stands for q_i*k_i.
    For centered X_i, the second moment below is the variance.
    The hypothesis states exactly the diagonal and off-diagonal product moments used. -/
theorem sum_second_moment {Ω : Type*} {d : ℕ} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    E ((∑ i, X i) * (∑ j, X j)) = (d : ℝ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, moments]
  simp

/-- Entire conditional scaling calculation from moments to normalized second moment. -/
theorem normalized_second_moment {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    (1 / Real.sqrt d)^2 * E ((∑ i, X i) * (∑ j, X j)) = 1 := by
  rw [sum_second_moment E X moments]
  apply variance_factor
  exact_mod_cast hd

/-- Head index and within-head coordinate encode the concatenation in §3.2.2.
    The final learned projection (one output coordinate here) follows concatenation. -/
def multiHead {I X : Type*} {h d dv : ℕ} (A : Finset I) (x : I → X) (q : X)
    (Q K : Fin h → X → Fin d → ℝ) (V : Fin h → X → Fin dv → ℝ)
    (out : ((Fin h × Fin dv) → ℝ) →ₗ[ℝ] ℝ) : ℝ :=
  out fun j => head A (Q j.1 q) ((K j.1) ∘ x) (fun i => V j.1 (x i) j.2)

/-- Pipelining multiple heads and their output projection preserves prefix independence. -/
theorem multiHead_prefix {X : Type*} {n h d dv : ℕ} (t : Fin n) (x y : Fin n → X)
    (Q K : Fin h → X → Fin d → ℝ) (V : Fin h → X → Fin dv → ℝ)
    (out : ((Fin h × Fin dv) → ℝ) →ₗ[ℝ] ℝ) (agree : ∀ i ≤ t, x i = y i) :
    multiHead (Finset.univ.filter (fun i => i ≤ t)) x (x t) Q K V out =
    multiHead (Finset.univ.filter (fun i => i ≤ t)) y (y t) Q K V out := by
  unfold multiHead
  apply congrArg out
  funext j
  exact projected_prefix t x y (Q j.1) (K j.1) (fun a => V j.1 a j.2) agree

theorem sum_centered {Ω : Type*} {d : ℕ} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ) (centered : ∀ i, E (X i) = 0) : E (∑ i, X i) = 0 := by
  simp [map_sum, centered]

/-- For a centered sum the normalized second moment is its variance. -/
theorem scaled_moment_one {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    let Y := (1 / Real.sqrt d) • (∑ i, X i)
    E (Y * Y) = 1 := by
  dsimp only
  have eq : ((1 / Real.sqrt d) • (∑ i, X i)) * ((1 / Real.sqrt d) • (∑ i, X i)) =
      ((1 / Real.sqrt d)^2) • ((∑ i, X i) * (∑ i, X i)) := by
    funext w
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq, map_smul, smul_eq_mul]
  exact normalized_second_moment hd E X moments

/-- Table 2, EN-DE newstest2014: arithmetic conditional on the displayed scores. -/
theorem reported_bleu_delta (big ensemble : ℚ) (hb : big = 28.4) (he : ensemble = 26.36) :
    big - ensemble = 2.04 := by rw [hb, he]; norm_num

/-- Prefix causality of a fixed-source decoder layer, in inference mode. -/
def RespectsPrefix {n : ℕ} {X Y : Type*} (F : (Fin n → X) → Fin n → Y) : Prop :=
  ∀ t x y, (∀ i ≤ t, x i = y i) → F x t = F y t

theorem compose_prefix {n : ℕ} {X Y Z : Type*}
    (F : (Fin n → X) → Fin n → Y) (G : (Fin n → Y) → Fin n → Z)
    (f : RespectsPrefix F) (g : RespectsPrefix G) : RespectsPrefix (G ∘ F) := by
  intro t x y agree
  apply g
  intro i hi
  exact f i x y (fun j hj => agree j (hj.trans hi))

def shiftRight {n : ℕ} {X : Type*} (bos : X) (x : Fin n → X) (i : Fin n) : X :=
  if 0 < i.val then x ⟨i.val-1, by have := i.isLt; omega⟩ else bos

/-- Combining the decoder mask with shifted targets forbids even the current gold token. -/
theorem shifted_prediction {n : ℕ} {X Y : Type*} (F : (Fin n → X) → Fin n → Y)
    (layer : RespectsPrefix F) (bos : X) (t : Fin n) (x y : Fin n → X)
    (agree : ∀ i < t, x i = y i) :
    F (shiftRight bos x) t = F (shiftRight bos y) t := by
  apply layer
  intro i hi
  unfold shiftRight
  split
  · apply agree
    change i.val - 1 < t.val
    change i.val ≤ t.val at hi
    omega
  · rfl

end Attention
