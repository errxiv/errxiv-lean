import ShiftedTail
open Real Finset
namespace TensorTail
noncomputable section
-- A finite law carrying a claimed positive sum of squared widths V.
structure Law where
  Ω : Type
  s : Finset Ω
  w : Ω → ℝ
  X : Ω → ℝ
  V : ℝ
  M : ℝ
  pos : 0 < V
  prob : ∀ i ∈ s, 0 ≤ w i
  total : ∑ i ∈ s, w i = 1
  cap : ∀ i ∈ s, |X i| ≤ M
  mp : 0 ≤ M

def flip (a : Law) : Law where
  Ω := a.Ω
  s := a.s
  w := a.w
  X i := -a.X i
  V := a.V
  M := a.M
  pos := a.pos
  prob := a.prob
  total := a.total
  cap i h := by rw [abs_neg];exact a.cap i h
  mp := a.mp

def combine (a b : Law) : Law where
  Ω := a.Ω × b.Ω
  s := a.s ×ˢ b.s
  w i := a.w i.1*b.w i.2
  X i := a.X i.1+b.X i.2
  V := a.V+b.V
  M := a.M+b.M
  pos := add_pos a.pos b.pos
  prob := by
    intro i e
    obtain ⟨u,v⟩ := mem_product.mp e
    exact mul_nonneg (a.prob _ u) (b.prob _ v)
  total := by rw [sum_product];simp only [← mul_sum,b.total,mul_one,a.total]
  cap := by
    intro i e
    obtain ⟨u,v⟩ := mem_product.mp e
    exact (abs_add_le _ _).trans (add_le_add (a.cap _ u) (b.cap _ v))
  mp := add_nonneg a.mp b.mp

def up (a : Law) (t : ℝ) := ∑ i ∈ a.s, if t ≤ a.X i then a.w i else 0
def two (a : Law) (t : ℝ) := ∑ i ∈ a.s, if t ≤ |a.X i| then a.w i else 0
def mgf (a : Law) (u : ℝ) := ∑ i ∈ a.s, a.w i * exp (u * a.X i)
def rate (a : Law) (t : ℝ) := exp (-(2*t^2)/a.V)
def target (a : Law) (u : ℝ) := exp (a.V*u^2/8)
def symmetric (D : Law → Prop) := ∀ a, D a → D (flip a)
def replicate (D : Law → Prop) := ∀ a, D a → D (combine a a)
def upper (D : Law → Prop) := ∀ a, D a → ∀ t : ℝ, 0 < t → up a t ≤ rate a t
def bilateral (D : Law → Prop) := ∀ a, D a → ∀ t : ℝ, 0 < t → two a t ≤ 2*rate a t
def prefactor (D : Law → Prop) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ a, D a → ∀ t : ℝ, 0 < t → up a t ≤ C*rate a t
def exponential (D : Law → Prop) := ∀ a, D a → ∀ u : ℝ, 0 < u → mgf a u ≤ target a u

theorem multiply (a b : Law) (u : ℝ) : mgf (combine a b) u = mgf a u * mgf b u := by
  simp only [mgf,combine,sum_product,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_add,exp_add];ring

theorem targetProduct (a b : Law) (u : ℝ) :
    target (combine a b) u = target a u * target b u := by
  unfold target
  rw [← exp_add]
  congr 1
  dsimp [combine]
  ring

theorem absolute (a : Law) (t : ℝ) (p : 0 < t) : two a t = up a t + up (flip a) t := by
  simp only [two,up,flip,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (a.X i) with h|h
  · rw [abs_of_nonneg h,if_neg (show ¬ t ≤ -a.X i by linarith),add_zero]
  · rw [abs_of_nonpos h,if_neg (show ¬ t ≤ a.X i by linarith),zero_add]

theorem both (D : Law → Prop) (s : symmetric D) : upper D → bilateral D := by
  intro h a d t p
  rw [absolute a t p,two_mul]
  exact add_le_add (h _ d _ p) (h _ (s _ d) _ p)

theorem weaken (D : Law → Prop) : bilateral D → prefactor D := by
  intro h
  refine ⟨2,by norm_num,fun a d t p => ?_⟩
  have b := h a d t p
  rw [absolute a t p] at b
  have g : 0 ≤ up (flip a) t := sum_nonneg (fun i hi => by
    split
    · exact (flip a).prob i hi
    · exact le_rfl)
  linarith

theorem chernoff (D : Law → Prop) : exponential D → upper D := by
  intro h a d t p
  let u := 4*t/a.V
  have pos : 0 < u := div_pos (by linarith) a.pos
  have step : up a t * exp (u*t) ≤ mgf a u := by
    rw [up,sum_mul]
    apply sum_le_sum
    intro i hi
    split
    · rename_i q
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left q pos.le))
        (a.prob _ hi)
    · rw [zero_mul]
      exact mul_nonneg (a.prob _ hi) (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos (u*t))
  apply (step.trans (h a d _ pos)).trans_eq
  rw [target,rate,← exp_add]
  congr 1
  have z := a.pos.ne'
  unfold u
  field_simp
  ring
end
end TensorTail
