import AttentionMask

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
  · have h := extend i.val (t.val-i.val)
    simpa [Nat.add_sub_of_le (show i.val ≤ t.val from visible)] using h
  · intro k h
    have := chain_length h
    have : i.val ≤ t.val := visible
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
    runRows (trainingRow bos Q K V out x) initial schedule t =
      trainingRow bos Q K V out x t ∧
    trainingRow bos Q K V out x t = trainingRow bos Q K V out y t :=
  ⟨by rw [scheduled_row, if_pos (covers t)],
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

end Attention.Training
