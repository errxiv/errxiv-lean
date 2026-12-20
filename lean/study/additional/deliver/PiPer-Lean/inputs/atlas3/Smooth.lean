import Dynamics
import Links
open scoped RealInnerProductSpace
namespace Smooth
open Bridge
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem monotone {f : H → ℝ} {x u y v : H}
    (a : Supports f x u) (b : Supports f y v) : 0 ≤ ⟪x-y,u-v⟫ := by
  have e := a y
  rw [← neg_sub x y,inner_neg_right] at e
  rw [real_inner_comm,inner_sub_left]
  linarith [b x]

theorem identifies {f : H → ℝ} {P : H → H} (cert : ∀ z, Supports f (P z) (z-P z))
    (x u : H) : Supports f x u ↔ P (x+u) = x := by
  constructor
  · intro a
    have le := monotone a (cert (x+u))
    rw [show u-(x+u-P (x+u)) = -(x-P (x+u)) by abel,inner_neg_right,
      real_inner_self_eq_norm_sq] at le
    exact (sub_eq_zero.mp (norm_eq_zero.mp (show ‖x-P (x+u)‖=0 by nlinarith))).symm
  · intro b
    have e := cert (x+u)
    rw [b,add_sub_cancel_left] at e
    exact e

structure Model (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  f : H → ℝ
  h : H → ℝ
  P : H → H
  g : H → H
  L : ℝ
  Lpos : 0 ≤ L
  cert : ∀ x, Supports f (P x) (x-P x)
  sub : ∀ x, Supports h x (g x)
  convex : ∀ x z, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f (x + t • (z-x)) ≤ (1-t)*f x + t*f z
  quad : ∀ x z, h z ≤ h x + ⟪g x,z-x⟫ + L*‖z-x‖^2
variable (m : Model H)
def minimum (x : H) := ∀ z, m.f x + m.h x ≤ m.f z + m.h z
def stationary (x : H) := Supports m.f x (-m.g x)
def forward (x : H) := m.P (x-m.g x) = x
def variational (x : H) := ∀ z, ⟪x-z,m.g x⟫ + m.f x ≤ m.f z

private theorem slope {r M : ℝ} (mpos : 0 ≤ M)
    (all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t*r ≤ t^2*M) : r ≤ 0 := by
  by_contra! pos
  let t := r/(r+M)
  have p : 0 < r+M := by linarith
  have a : 0 < t := div_pos pos p
  have b : t ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have eq : t*(r+M) = r := div_mul_cancel₀ _ p.ne'
  have u := all t a.le b
  have lt : t*M < r := by linarith [mul_pos a pos]
  nlinarith [mul_lt_mul_of_pos_left lt a]

theorem stationarity (x : H) : minimum m x ↔ stationary m x := by
  constructor
  · intro a z
    rw [inner_neg_left]
    have bound : m.f x - m.f z - ⟪m.g x,z-x⟫ ≤ 0 := by
      apply slope (M:=m.L*‖z-x‖^2) (mul_nonneg m.Lpos (sq_nonneg _))
      intro t p u
      have e := m.quad x (x+t • (z-x))
      rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_of_nonneg p] at e
      linarith [m.convex x z t p u,a (x+t • (z-x))]
    linarith
  · intro a z
    have b := a z
    rw [inner_neg_left] at b
    linarith [m.sub x z]

theorem fixed (x : H) : stationary m x ↔ forward m x := by
  unfold stationary forward
  rw [identifies m.cert,sub_eq_add_neg]
theorem inequality (x : H) : stationary m x ↔ variational m x := by
  unfold stationary Supports variational
  apply forall_congr'
  intro z
  rw [real_inner_comm (m.g x),← neg_sub z x,inner_neg_left,inner_neg_right,add_comm]

structure Both (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] extends Model H where
  Q : H → H
  qcert : ∀ y, y - Q y = g (Q y)
variable (b : Both H)
def split : Split.Data H where
  P := b.P
  Q := b.Q
  A := Supports b.f
  B x v := v = b.g x
  ap := identifies b.cert
  bq x v := by
    constructor
    · intro eq
      have cert : ∀ y, Supports b.h (b.Q y) (y-b.Q y) :=
        fun y => (b.qcert y).symm ▸ b.sub (b.Q y)
      exact (identifies cert x v).mp (eq.symm ▸ b.sub x)
    · intro eq
      have z := b.qcert (x+v)
      rwa [eq,add_sub_cancel_left] at z
  am _ _ _ _ := monotone
  bm x _ y _ e f := by rw [e,f];exact monotone (b.sub x) (b.sub y)
theorem common (x : H) : forward b.toModel x ↔ Split.solved (split b) x := by
  rw [← fixed]
  exact ⟨fun e => ⟨b.g x,e,rfl⟩,fun ⟨v,h,e⟩ => by
    change v = b.g x at e
    rw [e] at h
    exact h⟩
theorem link (x : H) : minimum b.toModel x ↔ Split.shadow (split b) x :=
  (stationarity _ x).trans ((fixed _ x).trans ((common b x).trans (Split.recover _ x)))
end Smooth
