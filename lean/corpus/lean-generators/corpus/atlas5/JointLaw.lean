import JointShort
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal
open JointLocal.Atom
def Law (v : Atom → Prop) :=
    (v .globalU → v .globalL ∧ v .inject ∧ v .localU) ∧
    (v .globalL → v .shortest ∧ v .localL) ∧
    (v .inject → v .shortest) ∧
    (v .localU → v .approx ∧ v .localL) ∧
    (v .gram → v .approx → v .localU) ∧
    (v .globalL → v .approx → v .localU)

def follows (s : Atom → Prop) (j : Atom) :=
    ∀ (I F : Type) [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ),
      (supp x).card ≤ k → (∀ i, s i → holds A k x i) → holds A k x j

variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ)

theorem sound (t : (supp x).card ≤ k) : Law (holds A k x) := by
  refine ⟨fun u => ⟨lower A k u,positiveRange A k u,(universal A k).mp u x t⟩,
    fun w => ⟨WeakSpark.minimal A k w,(allLeast A k).mp w x t⟩,
    WeakSpark.strong A k, fun b => ⟨necessary A x b,LocalCases.weakOfStrict A x b⟩,
    fun g n => combine A x ⟨g,n⟩, bridge A k x t⟩

omit [DecidableEq I] in
theorem emptySize : (supp (0 : I → ℝ)).card ≤ k := by simp [supp]
theorem emptyGram : good A 0 := by
  have e : supp (0 : I → ℝ) = ∅ := by ext; simp [supp]
  constructor
  · intro w
    exact ⟨w,by simp [e],by simp [norm2,E,e]⟩
  · intro i _;simp [norm2,E,e]
theorem emptyStrict : strictDual A 0 := by
  rw [← LocalCert.fixed,FibreTest.strict]
  intro h _ n
  obtain ⟨i,v⟩ := Function.ne_iff.mp n
  have p : 0 < ∑ j, |h j| := lt_of_lt_of_le (abs_pos.mpr v)
    (single_le_sum (f:=fun j => |h j|) (fun _ _ => abs_nonneg _) (mem_univ i))
  simpa [slope,outside,Fused.sign]

theorem easy (j : Atom) (h : j = .gram ∨ j = .approx ∨ j = .localL ∨ j = .localU) :
    holds A 1 0 j := by
  have t := emptyStrict A
  rcases h with rfl|rfl|rfl|rfl
  · exact emptyGram A
  · exact necessary A 0 t
  · exact LocalCases.weakOfStrict A 0 t
  · exact t

theorem equalCols : optimal (LocalCases.L 1 1) 1 := by
  rw [← RangeCert.weak]
  intro h z s l
  change LocalCases.design 1 1 h = 0 at z
  simp [LocalCases.design] at z
  have v : s = ∅ ∨ s = {0} ∨ s = {1} := by
    exact (by decide : ∀ w : Finset (Fin 2), w.card ≤ 1 → w = ∅ ∨ w = {0} ∨ w = {1}) s l
  rcases v with rfl|rfl|rfl
  · unfold cost
    simp only [sum_empty,one_mul]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · rw [show ({0}:Finset (Fin 2))ᶜ = {1} by decide]
    simp [cost,eq_neg_of_add_eq_zero_left z]
  · rw [show ({1}:Finset (Fin 2))ᶜ = {0} by decide]
    simp [cost,eq_neg_of_add_eq_zero_left z]

theorem collide : ¬ SmallP.injective (LocalCases.L 1 1) 1 := by
  rw [← SmallP.sparkRule]
  intro h
  let y : LocalCases.X := ![1,-1]
  have m := h y (by change LocalCases.design 1 1 y = 0;norm_num [LocalCases.design,y])
    (by intro e;have u := congrFun e 0; norm_num [y] at u)
  have l := card_le_univ (supp y)
  simp at l
  omega

theorem vanish : ¬ limit (LocalCases.L 0 0) 1 := by
  intro h
  have m := h LocalCases.e (by change LocalCases.design 0 0 LocalCases.e = 0;simp [LocalCases.design])
    (by intro e;have u := congrFun e 0; norm_num [LocalCases.e] at u)
  rw [LocalCases.se] at m
  simp at m
end
end CompleteEight
