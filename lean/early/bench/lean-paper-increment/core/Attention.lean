import AttentionPosition

-- AttentionCounts.lean
noncomputable section
namespace Attention

variable {I : Type*}

/-- Fixed-width heads preserve the leading dot-product count under a partition of the width. -/
theorem head_dot_count (n h dHead dModel : ℕ) (width : h * dHead = dModel) :
    h * (n*n*dHead) = n*n*dModel := by rw [← width]; ring

/-- Comparison of the leading monomials in Table 1 (attention mixing vs recurrence). -/
theorem mixing_count_lt {n d : ℕ} (hn : 0 < n) (hd : n < d) :
    n*n*d < n*d*d := by
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hd hn) (hn.trans hd)
/-- Table 2, EN-DE newstest2014: arithmetic conditional on the displayed scores. -/
theorem reported_bleu_delta (big ensemble : ℚ) (hb : big = 28.4) (he : ensemble = 26.36) :
    big - ensemble = 2.04 := by
  linarith

end Attention
end

-- AttentionMask.lean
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
    head (causalMask t) q K' V' :=
  readout_congr _ _ _ _ _
    (fun i hi => congrArg (logit q) (hK i (Finset.mem_filter.mp hi).2))
    (fun i hi => hV i (Finset.mem_filter.mp hi).2)

theorem projected_prefix {X : Type*} {n d : ℕ} (t : Fin n) (x y : Fin n → X)
    (Q K : X → Fin d → ℝ) (V : X → ℝ) (agree : PrefixAgreement t x y) :
    head (causalMask t) (Q (x t)) (K ∘ x) (V ∘ x) =
    head (causalMask t) (Q (y t)) (K ∘ y) (V ∘ y) := by
  rw [agree t le_rfl]
  exact causal_head t (Q (y t)) (K ∘ x) (K ∘ y) (V ∘ x) (V ∘ y)
    (fun i hi => congrArg K (agree i hi)) (fun i hi => congrArg V (agree i hi))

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
end

-- AttentionScale.lean
-- Scaled dot-product attention (Vaswani et al. 2017): 1/√d keeps unit variance.
noncomputable section
namespace Attention

theorem variance_factor {d : ℝ} (hd : 0 < d) : (1 / Real.sqrt d)^2 * d = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt hd.le, one_div_mul_cancel hd.ne']

variable {Ω : Type*} {d : ℕ}


theorem sum_second_moment  (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    E ((∑ i, X i) * (∑ j, X j)) = (d : ℝ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, moments]
  simp

theorem normalized_second_moment  (hd : 0 < d)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    (1 / Real.sqrt d)^2 * E ((∑ i, X i) * (∑ j, X j)) = 1 := by
  rw [sum_second_moment E X moments]
  exact variance_factor (Nat.cast_pos.2 hd)

theorem sum_centered  (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ) (centered : ∀ i, E (X i) = 0) : E (∑ i, X i) = 0 := by
  simp_all

theorem scaled_moment_one  (hd : 0 < d)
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
  rw [eq, map_smul, smul_eq_mul, normalized_second_moment hd E X moments]



end Attention
end

-- Training.lean
/-! A dependency model for Table 1 and teacher-forced masked attention.
    One parallel round evaluates any number of rows from a frozen previous layer.
    This models dependencies, not a GPU cost or elapsed time. -/
namespace Attention.Training

/-- Directed paths along a recurrent chain, indexed by the exact number of steps. -/
inductive Chain (i : ℕ) : ℕ → ℕ → Prop where
  | start : Chain i 0 i
  | next {k j} : Chain i k j → Chain i (k+1) (j+1)

theorem chain_length {i k j : ℕ} (path : Chain i k j) : j = i + k := by
  induction path with
  | start => simp
  | next _ ih => omega

/-- Every earlier or current position is a direct dependency of a causal attention row. -/
abbrev rowDependencies {n : ℕ} (t : Fin n) := causalMask t

theorem one_hop_vs_chain {n : ℕ} {i t : Fin n} (visible : i ≤ t) :
    i ∈ rowDependencies t ∧ Chain i.val (t.val-i.val) t.val ∧
    (∀ k, Chain i.val k t.val → k = t.val-i.val) := by
  have extend (a k : ℕ) : Chain a k (a+k) := by
    induction k with
    | zero => exact Chain.start
    | succ k ih => exact Chain.next ih
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, visible⟩, ?_, ?_⟩
  · simpa [Nat.add_sub_of_le visible] using extend i.val (t.val - i.val)
  · intro k h
    have := chain_length h
    omega

/-- Each row reads only the teacher-forced input. A schedule writes computed rows
    into independent output slots; the initial contents and row order are arbitrary. -/
def runRows {n : ℕ} {Y : Type*} (row : Fin n → Y) (initial : Fin n → Y)
    (schedule : List (Fin n)) : Fin n → Y :=
  schedule.foldl (fun buffer t => Function.update buffer t (row t)) initial

theorem scheduled_row {n : ℕ} {Y : Type*} (row : Fin n → Y) (schedule : List (Fin n))
    (initial : Fin n → Y) (t : Fin n) :
    runRows row initial schedule t = if t ∈ schedule then row t else initial t := by
  induction schedule generalizing initial with
  | nil => simp [runRows]
  | cons i rest ih =>
    change runRows row (Function.update initial i (row i)) rest t = _
    rw [ih]
    by_cases hr : t ∈ rest <;> by_cases he : t = i <;> simp_all [Function.update]

/-- 训练第 j 行时，把目标右移，再读取该位置可见的键和值。 -/
noncomputable abbrev trainingRow {X : Type*} {n h d dv : ℕ} (bos : X)
    (Q K : Heads X h d) (V : Heads X h dv) (out : Out h dv) (z : Fin n → X) (j : Fin n) : ℝ :=
  maskedLayer Q K V out (shiftRight bos z) j

/-- For a complete schedule in any order, each teacher-forced masked multi-head row
    equals its parallel evaluation, and changing gold tokens at or after t cannot affect it. -/
theorem parallel_shifted_multiHead {X : Type*} {n h d dv : ℕ} (bos : X) (t : Fin n)
    (x y : Fin n → X) (Q K : Heads X h d) (V : Heads X h dv)
    (out : Out h dv) (initial : Fin n → ℝ)
    (schedule : List (Fin n)) (covers : ∀ i, i ∈ schedule) (agree : ∀ i < t, x i = y i) :
    let row := trainingRow bos Q K V out
    runRows (row x) initial schedule t = row x t ∧ row x t = row y t := by
  exact ⟨by rw [scheduled_row, if_pos (covers t)],
    shifted_prediction (maskedLayer Q K V out)
      (fun i a b => multiHead_prefix i a b Q K V out) bos t x y agree⟩

/-- Without right shift, even a one-position causal attention head can copy the current target. -/
theorem unshifted_leak :
    ∃ x y : Fin 1 → ℝ, (∀ i < (0 : Fin 1), x i = y i) ∧
      head (rowDependencies (0 : Fin 1)) (fun _ : Fin 1 => 0) (fun _ _ => 0) x ≠
      head (rowDependencies (0 : Fin 1)) (fun _ : Fin 1 => 0) (fun _ _ => 0) y := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_⟩
  · intro i hi
    omega
  · simp [head, readout, weight, mass, rowDependencies, causalMask, logit, dot, Finset.univ_unique]



-- Attention.lean
/-! # 为什么同一句话可以并行训练？
循环层要沿词序传递状态。注意力的每一行都能直接读取上一层的可见位置。
训练时整句目标已知。要一起计算各行，还要确保每一行看不到自己的答案。
下面把这两件事合在一起。翻译质量和实际训练时间由论文表 2 的实验检验。
-/


variable {X : Type*} {n h d dv : ℕ}
variable (bos : X) (i t : Fin n) (x y : Fin n → X)
variable (Q K : Heads X h d) (V : Heads X h dv) (out : Out h dv)

theorem training_argument (visible : i ≤ t) (samePast : ∀ j < t, x j = y j)
    (order : List (Fin n)) (complete : ∀ j, j ∈ order) (initial : Fin n → ℝ) :
    let row := trainingRow bos Q K V out
    i ∈ rowDependencies t ∧
      (∀ k, Chain i.val k t.val → k = t.val - i.val) ∧
      runRows (row x) initial order t = row x t ∧ row x t = row y t := by
  -- 先比较路径：注意力能直接读到 i；递推链需要走 t − i 步。
  obtain ⟨direct, _, chainLength⟩ := one_hop_vs_chain visible
  -- 再固定上一层：各行独立写回，任意完整调度都得到同一结果。
  -- 目标右移配合前缀遮罩，使第 t 行对当前和未来标签的改变保持不变。
  obtain ⟨scheduleAgrees, predictionAgrees⟩ :=
    parallel_shifted_multiHead bos t x y Q K V out initial order complete samePast
  exact ⟨direct, chainLength, scheduleAgrees, predictionAgrees⟩

end Attention.Training
