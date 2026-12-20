import AttentionWeights

-- Causal attention: every congruence below only needs agreement on the visible prefix.
noncomputable section
namespace Attention

variable {I : Type*}

abbrev causalMask {n : ℕ} (t : Fin n) : Finset (Fin n) := Finset.univ.filter (· ≤ t)
abbrev Heads (X : Type*) (h d : ℕ) := Fin h → X → Fin d → ℝ
abbrev Out (h dv : ℕ) := ((Fin h × Fin dv) → ℝ) →ₗ[ℝ] ℝ

/-- Inputs agree on the prefix visible at position `t`. -/
def PrefixAgreement {n : ℕ} {X : Type*} (t : Fin n) (x y : Fin n → X) : Prop :=
  ∀ i ≤ t, x i = y i

theorem causal_head {n d : ℕ} (t : Fin n) (q : Fin d → ℝ)
    (K K' : Fin n → Fin d → ℝ) (V V' : Fin n → ℝ)
    (hK : PrefixAgreement t K K') (hV : PrefixAgreement t V V') :
    head (causalMask t) q K V =
    head (causalMask t) q K' V' := by
  apply readout_congr
  · intro i hi
    rw [hK i (Finset.mem_filter.mp hi).2]
  · intro i hi
    exact hV i (Finset.mem_filter.mp hi).2

theorem projected_prefix {X : Type*} {n d : ℕ} (t : Fin n) (x y : Fin n → X)
    (Q K : X → Fin d → ℝ) (V : X → ℝ) (agree : PrefixAgreement t x y) :
    head (causalMask t) (Q (x t)) (K ∘ x) (V ∘ x) =
    head (causalMask t) (Q (y t)) (K ∘ y) (V ∘ y) := by
  rw [agree t le_rfl]
  apply causal_head
  · intro i hi
    exact congrArg K (agree i hi)
  · intro i hi
    exact congrArg V (agree i hi)

def multiHead {I X : Type*} {h d dv : ℕ} (A : Finset I) (x : I → X) (q : X)
    (Q K : Heads X h d) (V : Heads X h dv)
    (out : Out h dv) : ℝ :=
  out fun j => head A (Q j.1 q) ((K j.1) ∘ x) (fun i => V j.1 (x i) j.2)

noncomputable abbrev maskedLayer {n : ℕ} {X : Type*} {h d dv : ℕ}
    (Q K : Heads X h d) (V : Heads X h dv) (out : Out h dv) (z : Fin n → X) (i : Fin n) : ℝ :=
  multiHead (causalMask i) z (z i) Q K V out

theorem multiHead_prefix {X : Type*} {n h d dv : ℕ} (t : Fin n) (x y : Fin n → X)
    (Q K : Heads X h d) (V : Heads X h dv)
    (out : Out h dv) (agree : PrefixAgreement t x y) :
    maskedLayer Q K V out x t = maskedLayer Q K V out y t := by
  apply congrArg out
  funext j
  exact projected_prefix t x y (Q j.1) (K j.1) (fun a => V j.1 a j.2) agree

def RespectsPrefix {n : ℕ} {X Y : Type*} (F : (Fin n → X) → Fin n → Y) : Prop :=
  ∀ t x y, PrefixAgreement t x y → F x t = F y t

theorem compose_prefix {n : ℕ} {X Y Z : Type*}
    (F : (Fin n → X) → Fin n → Y) (G : (Fin n → Y) → Fin n → Z)
    (f : RespectsPrefix F) (g : RespectsPrefix G) : RespectsPrefix (G ∘ F) := by
  intro t x y agree
  apply g
  intro i hi
  exact f i x y (fun j hj => agree j (hj.trans hi))

def shiftRight {n : ℕ} {X : Type*} (bos : X) (x : Fin n → X) (i : Fin n) : X :=
  if 0 < i.val then x ⟨i.val-1, by have := i.isLt; omega⟩ else bos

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
