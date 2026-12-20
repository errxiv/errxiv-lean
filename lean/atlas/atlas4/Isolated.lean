import TraceValue
open Set Filter Topology
namespace TraceValue
variable {E : Type} [MetricSpace E]
variable (x : ℕ → E)
def stops := ∃ y, Tendsto x atTop (𝓝 y)
def separated := ∃ y, limitPt x y ∧ ∃ r : ℝ, 0 < r ∧ ∀ z, limitPt x z → dist z y < r → z = y
def finiteEnds := {z | limitPt x z}.Finite
def steps := Tendsto (fun n => dist (x (n+1)) (x n)) atTop (𝓝 0)
def uniqueEnd := ∃! y, limitPt x y

theorem trapping (c : compact x) (S : Set E) (o : IsOpen S)
    (h : ∀ z, limitPt x z → z ∈ S) : ∀ᶠ n in atTop, x n ∈ S := by
  by_contra n
  choose φ lo bad using frequently_atTop.mp (not_eventually.mp n)
  have up : Tendsto φ atTop atTop := tendsto_atTop_mono lo tendsto_id
  obtain ⟨_,cc,p⟩ := c
  obtain ⟨u,_,j,m,t⟩ := cc.tendsto_subseq (x:=x ∘ φ) (fun n => p (φ n))
  obtain ⟨k,hk⟩ := (t.eventually (o.mem_nhds (h u ⟨_,up.comp m.tendsto_atTop,t⟩))).exists
  exact bad _ hk

theorem singleRule (c : compact x) : stops x ↔ uniqueEnd x := by
  constructor
  · rintro ⟨z,t⟩
    refine ⟨z,⟨id,tendsto_id,t⟩,?_⟩
    rintro y ⟨φ,m,u⟩
    exact tendsto_nhds_unique u (t.comp m)
  · rintro ⟨y,_,h⟩
    apply (main x id c (agree _ _ continuous_id)).mp
    exact fun u v a b => (h _ a).trans (h _ b).symm

theorem finiteRule : uniqueEnd x → finiteEnds x := by
  rintro ⟨y,_,h⟩
  exact (finite_singleton y).subset fun _ a => h _ a

theorem pointRule (c : compact x) : finiteEnds x → separated x := by
  intro h
  obtain ⟨y,e⟩ := pick _ c
  have o : IsOpen ({z | limitPt x z} \ {y})ᶜ := (Set.Finite.diff h).isClosed.isOpen_compl
  obtain ⟨r,p,q⟩ := Metric.isOpen_iff.mp o y (by simp)
  refine ⟨y,e,r,p,?_⟩
  intro z hz b
  by_contra w
  exact q (Metric.mem_ball.mpr b) ⟨hz,w⟩

theorem smallStep : stops x → steps x := by
  rintro ⟨y,h⟩
  have t : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  simpa [Function.comp_def] using (h.comp t).dist h

theorem stay (c : compact x) (s : steps x) : separated x → stops x := by
  rintro ⟨y,a,r,p,h⟩
  let d := r/3
  have pos : 0 < d := by unfold d;positivity
  let S := {z | dist z y < d} ∪ {z | 2*d < dist z y}
  have o : IsOpen S := (isOpen_lt (by fun_prop) continuous_const).union
    (isOpen_lt continuous_const (by fun_prop))
  have t : ∀ᶠ n in atTop, x n ∈ S := by
    apply trapping _ c S o
    intro z hz
    by_cases small : dist z y < r
    · left
      simpa [h _ hz small]
    · right
      show 2*d < dist z y
      unfold d
      linarith
  obtain ⟨N,b⟩ := eventually_atTop.1 (t.and (s.eventually (gt_mem_nhds pos)))
  obtain ⟨φ,up,l⟩ := a
  obtain ⟨k,m,q⟩ := ((up.eventually (eventually_ge_atTop N)).and
    (Metric.tendsto_nhds.mp l d pos)).exists
  have tail (j : ℕ) (n : φ k ≤ j) : dist (x j) y < d := by
    induction j,n using Nat.le_induction with
    | base => exact q
    | succ j u ih =>
      have inc := (b j (m.trans u)).2
      rcases (b (j+1) ((m.trans u).trans (Nat.le_succ j))).1 with v|v
      · exact v
      change 2*d < dist (x (j+1)) y at v
      change dist (x (j+1)) (x j) < d at inc
      linarith [dist_triangle (x (j+1)) (x j) y]
  apply (singleRule _ c).mpr
  refine ⟨y,⟨φ,up,l⟩,?_⟩
  rintro z ⟨i,u,rn⟩
  have lim := rn.dist (tendsto_const_nhds (x:=y))
  have w : dist z y ≤ d := le_of_tendsto lim
    (u.eventually ((eventually_ge_atTop (φ k)).mono fun j hj => (tail j hj).le))
  exact h z ⟨i,u,rn⟩ (w.trans_lt (by unfold d;linarith))
end TraceValue
