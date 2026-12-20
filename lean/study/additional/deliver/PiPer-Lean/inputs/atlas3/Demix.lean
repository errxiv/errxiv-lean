import Faces
import Mathlib.Analysis.Convex.Function
namespace Demix
variable {E : Type} [AddCommGroup E] [Module ℝ E]
def cone (f : E → ℝ) (x h : E) := ∃ t : ℝ, 0<t ∧ f (x+t • h) ≤ f x
def short (f : E → ℝ) (x h : E) :=
  ∃ t : ℝ, 0<t ∧ ∀ r : ℝ, 0 ≤ r → r ≤ t → f (x+r • h) ≤ f x

theorem segment (f : E → ℝ) (x h : E) (c : ConvexOn ℝ Set.univ f) :
    cone f x h ↔ short f x h := by
  constructor
  · rintro ⟨t,p,d⟩
    refine ⟨t,p,?_⟩
    intro r a b
    have u := div_nonneg a p.le
    have z := (div_le_one p).mpr b
    have q := c.2 (Set.mem_univ x) (Set.mem_univ (x+t • h))
      (sub_nonneg.mpr z) u (sub_add_cancel _ _)
    rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_smul,div_mul_cancel₀ _ p.ne'] at q
    simp only [smul_eq_mul] at q
    linarith [mul_le_mul_of_nonneg_left d u]
  · rintro ⟨t,p,d⟩
    exact ⟨t,p,d t p.le le_rfl⟩

structure Problem (E : Type) [AddCommGroup E] [Module ℝ E] where
  f : E → ℝ
  g : E → ℝ
  x : E
  y : E
  Q : E →ₗ[ℝ] E
  cf : ConvexOn ℝ Set.univ f
  cg : ConvexOn ℝ Set.univ g
  inj : Function.Injective Q

variable (d : Problem E)
def success := ∀ u v, u + d.Q v = d.x + d.Q d.y → d.g v ≤ d.g d.y →
    (u,v) ≠ (d.x,d.y) → d.f d.x < d.f u
def reversed := ∀ u v, u + d.Q v = d.x + d.Q d.y → d.f u ≤ d.f d.x →
    (u,v) ≠ (d.x,d.y) → d.g d.y < d.g v
def single := ∀ u v, u+d.Q v=d.x+d.Q d.y → d.f u ≤ d.f d.x → d.g v ≤ d.g d.y →
    (u,v) = (d.x,d.y)
def separated := ∀ a b, a+d.Q b=0 → cone d.f d.x a → cone d.g d.y b → a=0 ∧ b=0
def trivial := ∀ a, cone d.f d.x a → (∃ b, cone d.g d.y b ∧ a = -d.Q b) → a=0

theorem first : success d ↔ single d := by
  constructor
  · intro s u v h a b
    by_contra ne
    exact not_lt.mpr a (s u v h b ne)
  · intro s u v h b ne
    exact lt_of_not_ge fun a => ne (s u v h a b)

theorem second : reversed d ↔ single d := by
  constructor
  · intro s u v h a b
    by_contra ne
    exact not_lt.mpr b (s u v h a ne)
  · intro s u v h a ne
    exact lt_of_not_ge fun b => ne (s u v h a b)

theorem disjoint : single d ↔ separated d := by
  constructor
  · intro s a b h e f
    obtain ⟨t,p,u⟩ := (segment _ _ _ d.cf).mp e
    obtain ⟨r,q,v⟩ := (segment _ _ _ d.cg).mp f
    let l := min t r
    have pos : 0<l := lt_min p q
    have good : (d.x+l • a)+d.Q (d.y+l • b)=d.x+d.Q d.y := by
      rw [map_add,map_smul,add_add_add_comm,← smul_add,h,smul_zero,add_zero]
    have z := s _ _ good (u l pos.le (min_le_left _ _)) (v l pos.le (min_le_right _ _))
    rw [Prod.mk.injEq,add_eq_left,add_eq_left] at z
    exact ⟨(smul_eq_zero.mp z.1).resolve_left pos.ne',(smul_eq_zero.mp z.2).resolve_left pos.ne'⟩
  · intro s u v h a b
    have e : u-d.x+d.Q (v-d.y)=0 := by
      rw [map_sub,sub_add_sub_comm,h,sub_self]
    obtain ⟨p,q⟩ := s _ _ e ⟨1,one_pos,by simpa using a⟩ ⟨1,one_pos,by simpa using b⟩
    exact Prod.ext (sub_eq_zero.mp p) (sub_eq_zero.mp q)

theorem intersection : separated d ↔ trivial d := by
  constructor
  · rintro s a u ⟨b,v,h⟩
    exact (s _ _ (by rw [h,neg_add_cancel]) u v).1
  · intro s a b h u v
    have e := s _ u ⟨b,v,eq_neg_of_add_eq_zero_left h⟩
    rw [e,zero_add] at h
    exact ⟨e,d.inj (h.trans (map_zero d.Q).symm)⟩
end Demix
