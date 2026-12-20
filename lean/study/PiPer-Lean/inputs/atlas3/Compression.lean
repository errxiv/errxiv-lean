import Compare
import Spectral
open scoped RealInnerProductSpace
namespace Orders
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (a : I → H) (k : ℕ) (δ : ℝ)
def block (s : Finset I) (x : I → ℝ) (i : I) := ∑ j ∈ s, centered a i j * x j
def mixed := ∀ s : Finset I, s.card ≤ k → ∀ x y : I → ℝ,
    2*|Descent.cross (centered a) s x y| ≤ δ*(E x s+E y s)
def radius := ∀ s : Finset I, s.card ≤ k → ∀ x : I → ℝ,
    E (block a s x) s ≤ δ^2*E x s
def windows := globalUpper a k (1+δ) ∧ restrictedLower a k (1-δ)

theorem crossBlock (s : Finset I) (x y : I → ℝ) :
    Descent.cross (centered a) s x y = ∑ i ∈ s, x i * block a s y i := by
  unfold Descent.cross block
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem mixedRule : Isometry.bound (centered a) k δ ↔ mixed a k δ := by
  constructor
  · intro h s hs x y
    have sy (i j : I) : centered a i j = centered a j i := by
      unfold centered
      rw [real_inner_comm]
      by_cases ne : i=j
      · subst j; rfl
      · simp [ne,Ne.symm ne]
    have r := (abs_sub _ _).trans (add_le_add (h s hs (x+y)) (h s hs (x-y)))
    rw [Descent.polar _ s x y sy,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),← mul_add,
      ← Finset.sum_add_distrib] at r
    have e : ∑ i ∈ s, ((x+y) i ^ 2 + (x-y) i ^ 2) = 2*(E x s+E y s) := by
      unfold E
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    rw [e] at r
    linarith
  · intro h s hs x
    have r := h s hs x x
    change 2 * |Isometry.error (centered a) s x| ≤ δ*(E x s+E x s) at r
    change _ ≤ δ*E x s
    linarith

theorem normRule (hd : 0 ≤ δ) : mixed a k δ → radius a k δ := by
  intro h s hs x
  let z := block a s x
  have step (b : ℝ) : 2*b*E z s ≤ δ*(b^2*E z s+E x s) := by
    have t := h s hs (fun i => b*z i) x
    rw [crossBlock] at t
    have eq : (∑ i ∈ s, b*z i*block a s x i) = b*E z s := by
      unfold E
      simp only [Finset.mul_sum,sq,mul_assoc,z]
    have eq' : E (fun i => b*z i) s = b^2*E z s := by simp [E,mul_pow,Finset.mul_sum]
    rw [eq,eq'] at t
    linarith [le_abs_self (b*E z s)]
  change E z s ≤ _
  rcases hd.eq_or_lt with rfl|p
  · linarith [step 1]
  have t := step δ⁻¹
  field_simp at t
  rw [sq δ,mul_div_mul_left _ _ p.ne',div_le_div_iff_of_pos_right p] at t
  linarith

theorem fromNorm (hd : 0 ≤ δ) : radius a k δ → Isometry.bound (centered a) k δ := by
  intro h s hs x
  change |Descent.cross (centered a) s x x| ≤ δ*E x s
  rw [crossBlock]
  have b := Finset.sum_mul_sq_le_sq_mul_sq s x (block a s x)
  have e : 0 ≤ E x s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d := b.trans (mul_le_mul_of_nonneg_left (h s hs x) e)
  apply le_of_sq_le_sq _ (mul_nonneg hd e)
  rw [sq_abs]
  exact d.trans (by change E x s * _ ≤ _;ring_nf;exact le_rfl)

omit [DecidableEq I] in
theorem windowsRule : RIP a k δ ↔ windows a k δ := by
  constructor
  · intro h
    constructor <;> intro s hs x <;> have z := abs_le.mp (h s hs x) <;>
      unfold gap at z <;> linarith [z.1,z.2]
  · intro h s hs x
    rw [gap,abs_le]
    constructor <;> linarith [h.1 s hs x,h.2 s hs x]
end
end Orders
