import MeshPlane
open scoped RealInnerProductSpace
namespace PositivePart
noncomputable section
variable {E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : E →ₗ[ℝ] H) (Y : H →ₗ[ℝ] H)

def compressed := (∀ u v, ⟪X u,Y (X v)⟫ = ⟪X v,Y (X u)⟫) ∧
    ∀ u, u ≠ 0 → 0 < ⟪X u,Y (X u)⟫
def part (S : Submodule ℝ H) := (∀ u ∈ S, ∀ v ∈ S, ⟪u,Y v⟫ = ⟪v,Y u⟫) ∧
    ∀ u ∈ S, u ≠ 0 → 0 < ⟪u,Y u⟫
def whole := part Y ⊤
def localTest := Function.Injective X ∧ part Y (LinearMap.range X)
def completion := Function.Injective X ∧ ∃ Z : H →ₗ[ℝ] H, whole Z ∧
    ∀ x y, ⟪X x,Z (X y)⟫ = ⟪X x,Y (X y)⟫

theorem criterion : compressed X Y ↔ localTest X Y := by
  constructor
  · rintro ⟨s,p⟩
    refine ⟨?_,?_,?_⟩
    · intro u v e
      by_contra h
      have a := p (u-v) (sub_ne_zero.mpr h)
      simp [e] at a
    · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
      exact s u v
    · rintro _ ⟨u,rfl⟩ a
      exact p u (by rintro rfl;exact a (map_zero X))
  · rintro ⟨inj,s,p⟩
    exact ⟨fun u v => s _ ⟨u,rfl⟩ _ ⟨v,rfl⟩,fun u h =>
      p _ ⟨u,rfl⟩ (fun z => h (inj (z.trans (map_zero X).symm)))⟩

theorem sufficient (inj : Function.Injective X) (p : whole Y) : compressed X Y :=
  (criterion X Y).mpr ⟨inj,fun u _ v _ => p.1 u trivial v trivial,fun u _ => p.2 u trivial⟩

theorem square (onto : Function.Surjective X) :
    compressed X Y ↔ Function.Injective X ∧ whole Y := by
  rw [criterion,localTest,LinearMap.range_eq_top.mpr onto]
  rfl

variable [FiniteDimensional ℝ H] (S : Submodule ℝ H)
def P : H →ₗ[ℝ] H := S.subtype.comp S.orthogonalProjection.toLinearMap
def extendY : H →ₗ[ℝ] H :=
  (P S).comp (Y.comp (P S)) + (LinearMap.id - P S)
theorem sandwich (u v : H) : ⟪u,P S v⟫ = ⟪P S u,v⟫ := by
  exact (S.inner_orthogonalProjection_eq_of_mem_right (S.orthogonalProjection v) u).symm.trans
    (S.inner_orthogonalProjection_eq_of_mem_left (S.orthogonalProjection u) v)

theorem block (u v : H) : ⟪u,extendY Y S v⟫ =
    ⟪P S u,Y (P S v)⟫ + ⟪u-P S u,v-P S v⟫ := by
  have e : ⟪P S u,v-P S v⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (S.orthogonalProjection u).property
      (S.sub_orthogonalProjection_mem_orthogonal v)
  change ⟪u,P S (Y (P S v)) + (v-P S v)⟫ = _
  rw [inner_add_right,sandwich,inner_sub_left,e,sub_zero]

theorem extend (h : part Y S) : whole (extendY Y S) := by
  have mem (u) : P S u ∈ S := (S.orthogonalProjection u).property
  constructor
  · intro u _ v _
    rw [block,block,h.1 _ (mem u) _ (mem v),real_inner_comm (u-P S u)]
  · intro u _ hu
    rw [block,real_inner_self_eq_norm_sq]
    by_cases z : P S u = 0
    · rw [z,inner_zero_left,zero_add,sub_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu)
    · exact add_pos_of_pos_of_nonneg (h.2 _ (mem u) z) (sq_nonneg _)

theorem build : localTest X Y → completion X Y := by
  rintro ⟨i,p⟩
  let R := LinearMap.range X
  have h (x) : P R (X x) = X x :=
    Submodule.orthogonalProjection_eq_self_iff.mpr (show X x ∈ R from ⟨x,rfl⟩)
  refine ⟨i,extendY Y R,extend Y R p,fun x y => ?_⟩
  rw [block,h,h,sub_self,inner_zero_left,add_zero]

omit [FiniteDimensional ℝ H] in
theorem back : completion X Y → compressed X Y := by
  rintro ⟨i,Z,p,c⟩
  have h := sufficient X Z i p
  exact ⟨fun x y => by rw [← c,← c,h.1],fun x e => by rw [← c];exact h.2 _ e⟩
end
end PositivePart
