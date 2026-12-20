import PositivePart
open scoped RealInnerProductSpace
namespace PositivePart
noncomputable section
variable {E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : E →ₗ[ℝ] H)

theorem bounds (Y : H →ₗ[ℝ] H) (l u : ℝ) (p : 0 ≤ l) (q : 0 ≤ u)
    (b : ∀ v, l*‖v‖^2 ≤ ⟪v,Y v⟫ ∧ ⟪v,Y v⟫ ≤ u*‖v‖^2)
    (x : E) (a c : ℝ) (e : a ≤ ‖X x‖^2) (f : ‖X x‖^2 ≤ c) :
    l*a ≤ ⟪X x,Y (X x)⟫ ∧ ⟪X x,Y (X x)⟫ ≤ u*c :=
  ⟨(mul_le_mul_of_nonneg_left e p).trans (b _).1,
    (b _).2.trans (mul_le_mul_of_nonneg_left f q)⟩

variable [FiniteDimensional ℝ H]
def reverseTest := ∀ Y : H →ₗ[ℝ] H, compressed X Y → whole Y
def reflect : H →ₗ[ℝ] H := P (LinearMap.range X) + (P (LinearMap.range X) - LinearMap.id)

theorem fixes (x : E) : reflect X (X x) = X x := by
  have h : P (LinearMap.range X) (X x) = X x :=
    Submodule.orthogonalProjection_eq_self_iff.mpr (show X x ∈ LinearMap.range X from ⟨x,rfl⟩)
  simp [reflect,h]

theorem sees (inj : Function.Injective X) : compressed X (reflect X) := by
  constructor
  · intros;rw [fixes,fixes,real_inner_comm]
  · intro u n
    rw [fixes,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun e => n (inj (e.trans (map_zero X).symm))))

theorem hidden (short : ¬ Function.Surjective X) : ¬ whole (reflect X) := by
  intro h
  have ne : (LinearMap.range X)ᗮ ≠ ⊥ :=
    fun e => short (LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp e))
  obtain ⟨v,u,n⟩ := (Submodule.ne_bot_iff _).mp ne
  have eq : P (LinearMap.range X) v = 0 := by
    change ((LinearMap.range X).orthogonalProjection v : H) = 0
    rw [Submodule.orthogonalProjection_eq_zero_iff.mpr u]
    rfl
  have a := h.2 v trivial n
  rw [show reflect X v = -v by simp [reflect,eq],inner_neg_right,real_inner_self_eq_norm_sq] at a
  exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) a

theorem repair (inj : Function.Injective X) : reverseTest X ↔ Function.Surjective X := by
  constructor
  · intro h
    by_contra n
    exact hidden X n (h _ (sees X inj))
  · intro s Y a
    exact ((square X Y s).mp a).2

abbrev H₂ := EuclideanSpace ℝ (Fin 2)
def first : ℝ →ₗ[ℝ] H₂ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)
theorem exampleGap : Function.Injective first ∧ compressed first (reflect first) ∧
    ¬ whole (reflect first) := by
  have e (x : ℝ) (i : Fin 2) : first x i = if i = 0 then x else 0 := by
    simp [first,PiLp.smul_apply,EuclideanSpace.single_apply]
  have inj : Function.Injective first := by
    intro a b u
    simpa [e] using congrArg (fun z : H₂ => z 0) u
  refine ⟨inj,sees first inj,hidden first ?_⟩
  intro h
  obtain ⟨a,ha⟩ := h (EuclideanSpace.single 1 1)
  have u := congrArg (fun z : H₂ => z 1) ha
  norm_num [e,EuclideanSpace.single_apply] at u
end
end PositivePart
