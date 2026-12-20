import Bounded
open RealSpace Filter Topology
open scoped RealInnerProductSpace

namespace Split
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (d : Data H)
def trajectory (x : H) : ℕ → H
  | 0 => x
  | n+1 => dr d (trajectory x n)

theorem recurrence (x : H) (n : ℕ) : trajectory d x (n+1) = dr d (trajectory d x n) := rfl
def oneBounded := ∃ x B, ∀ n, ‖trajectory d x n‖ ≤ B
def allBounded := ∀ x, ∃ B, ∀ n, ‖trajectory d x n‖ ≤ B
def meansBounded := ∃ x B, ∀ n, ‖Averages.center (trajectory d x) n‖ ≤ B
def oneLimit := ∃ x y, Tendsto (trajectory d x) atTop (𝓝 y)
def allLimit := ∀ x, ∃ y, Tendsto (trajectory d x) atTop (𝓝 y)
def shadowLimit := ∀ x, ∃ y, solved d y ∧ Tendsto (d.Q ∘ trajectory d x) atTop (𝓝 y)

theorem allOrbits : hasD d → allBounded d := by
  rintro ⟨p,h⟩ x
  refine ⟨‖x-p‖+‖p‖,fun n => ?_⟩
  have le : ‖trajectory d x n-p‖ ≤ ‖x-p‖ :=
    Descent3.distances (dr d) (firm d) _ (recurrence d x) p h (Nat.zero_le n)
  calc
    _ = ‖(trajectory d x n-p) + p‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right le _)
theorem oneOrbit : allBounded d → oneBounded d := fun h => ⟨0,h 0⟩
theorem means : oneBounded d → meansBounded d := by
  rintro ⟨x,B,h⟩
  exact ⟨x,B,Averages.centerBound _ _ h⟩
theorem averagedConverse [FiniteDimensional ℝ H] : meansBounded d → hasD d := by
  rintro ⟨x,B,h⟩
  exact Averages.fixed (dr d) (lip _ ((energy _).mp (firm d))) _ (recurrence d x) B h

theorem allConverge [FiniteDimensional ℝ H] : hasD d → allLimit d := by
  rintro ⟨p,h⟩ x
  obtain ⟨y,_,t⟩ := Descent3.convergence _ (firm d) _ (recurrence d x) p h
  exact ⟨y,t⟩
theorem oneConverges : allLimit d → oneLimit d := fun h => ⟨0,h 0⟩
theorem fromLimit : oneLimit d → hasD d := by
  rintro ⟨x,y,t⟩
  have a := ((Descent3.continuous _ (firm d)).tendsto y).comp t
  have b := t.comp (tendsto_add_atTop_nat 1)
  exact ⟨y,tendsto_nhds_unique a b⟩

theorem projected [FiniteDimensional ℝ H] : hasD d → shadowLimit d := by
  rintro ⟨p,h⟩ x
  obtain ⟨y,e,t⟩ := Descent3.convergence _ (firm d) _ (recurrence d x) p h
  refine ⟨d.Q y,(recover d _).mpr ⟨y,e,rfl⟩,?_⟩
  exact ((Descent3.continuous _ (ofMonotone d.B d.Q d.bq d.bm)).tendsto y).comp t
theorem fromProjected : shadowLimit d → solvable d := by
  intro h
  obtain ⟨y,e,_⟩ := h 0
  exact ⟨y,e⟩
theorem atPoint (s : H) : fixD d s → solved d (d.Q s) :=
  fun e => (recover d _).mpr ⟨s,e,rfl⟩
theorem fromPoint (x : H) : solved d x → solvable d := fun e => ⟨x,e⟩

noncomputable def flat : Data ℝ where
  A _ u := u=0
  B x _ := x=0
  P x := x
  Q _ := 0
  ap := by intros;simp
  bq := by intros;exact eq_comm
  am := by intro a b c e u v;rw [u,v,sub_self,inner_zero_right]
  bm := by intro a b c e u v;rw [u,v,sub_self,inner_zero_left]

theorem pointReverseFails : solved flat (flat.Q 1) ∧ ¬ fixD flat 1 := by
  refine ⟨⟨0,by simp [flat],rfl⟩,?_⟩
  norm_num [flat,fixD,dr,update]
theorem existenceReverseFails : solvable flat ∧ ¬ solved flat 1 := by
  refine ⟨⟨_,pointReverseFails.1⟩,?_⟩
  simp [flat,solved]
end Split

namespace Split
noncomputable def swapped : Data ℝ where
  A := flat.B
  B := flat.A
  P := flat.Q
  Q := flat.P
  ap := flat.bq
  bq := flat.ap
  am := flat.bm
  bm := flat.am
theorem projectedReverseFails : solvable swapped ∧ ¬ solved swapped (swapped.Q 1) := by
  exact ⟨⟨0,0,rfl,rfl⟩,fun ⟨_,e,_⟩ => one_ne_zero e⟩
end Split
