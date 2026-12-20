import Bounded
open Set Filter Topology
namespace TraceValue
variable {E F : Type} [MetricSpace E] [MetricSpace F]
variable (x : ℕ → E) (f : E → F)
def limitPt (u : E) := ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (x ∘ φ) atTop (𝓝 u)
def compact := ∃ S : Set E, IsCompact S ∧ ∀ n, x n ∈ S
def agrees := ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ u : E,
    Tendsto (x ∘ φ) atTop (𝓝 u) → Tendsto ((f ∘ x) ∘ φ) atTop (𝓝 (f u))
def shared := ∀ u v, limitPt x u → limitPt x v → f u = f v
def settles := ∃ y, Tendsto (f ∘ x) atTop (𝓝 y)
def constantAtEnd := ∃ z, limitPt x z ∧ ∀ y, limitPt x y → f y = f z
def cauchy := CauchySeq (f ∘ x)

theorem agree (c : Continuous f) : agrees x f :=
  fun _ _ _ a => (c.tendsto _).comp a
theorem pick (c : compact x) : ∃ u, limitPt x u := by
  obtain ⟨_,h,a⟩ := c
  obtain ⟨u,_,φ,s,t⟩ := h.tendsto_subseq a
  exact ⟨u,φ,s.tendsto_atTop,t⟩
omit [MetricSpace F] in
theorem common (c : compact x) : shared x f ↔ constantAtEnd x f := by
  constructor
  · intro h
    obtain ⟨u,r⟩ := pick _ c
    exact ⟨u,r,fun y b => h _ _ b r⟩
  · rintro ⟨z,_,a⟩ u v i j
    exact (a u i).trans (a v j).symm

theorem forward (a : agrees x f) : settles x f → shared x f := by
  rintro ⟨z,t⟩ u v ⟨i,mi,ti⟩ ⟨j,mj,tj⟩
  exact (tendsto_nhds_unique (a i mi u ti) (t.comp mi)).trans
    (tendsto_nhds_unique (t.comp mj) (a j mj v tj))

theorem backward (c : compact x) (a : agrees x f) :
    constantAtEnd x f → settles x f := by
  rintro ⟨z,_,h⟩
  refine ⟨f z,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  by_contra n
  have q := frequently_atTop.mp (not_eventually.mp n)
  choose φ lo bad using q
  have up : Tendsto φ atTop atTop := tendsto_atTop_mono lo tendsto_id
  obtain ⟨S,cc,p⟩ := c
  obtain ⟨u,_,j,m,t⟩ := cc.tendsto_subseq (x:=x ∘ φ) (fun n => p (φ n))
  have v := up.comp m.tendsto_atTop
  have w := a (φ ∘ j) v u t
  rw [h u ⟨_,v,t⟩] at w
  obtain ⟨k,r⟩ := (Metric.tendsto_nhds.mp w ε he).exists
  exact bad (j k) r

theorem main (c : compact x) (a : agrees x f) : shared x f ↔ settles x f :=
  ⟨fun h => backward _ _ c a ((common _ _ c).mp h),forward _ _ a⟩

theorem criterion (c : compact x) (a : agrees x f) : settles x f ↔ cauchy x f := by
  constructor
  · rintro ⟨z,h⟩
    exact h.cauchySeq
  · intro h
    obtain ⟨u,φ,m,t⟩ := pick _ c
    exact ⟨_,tendsto_nhds_of_cauchySeq_of_subseq h m (a _ m u t)⟩

theorem composeRule (h : ∃ y, Tendsto x atTop (𝓝 y)) (a : agrees x f) : settles x f := by
  obtain ⟨y,t⟩ := h
  exact ⟨f y,a id tendsto_id y t⟩
theorem separating (c : compact x) (a : agrees x f)
    (i : Set.InjOn f {u | limitPt x u}) (h : settles x f) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  apply (main x id c (agree _ _ continuous_id)).mp
  exact fun u v b d => i b d (forward _ _ a h u v b d)
end TraceValue
