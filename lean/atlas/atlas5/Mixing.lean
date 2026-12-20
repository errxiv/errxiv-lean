import JointSupport
open MeasureTheory JointSupport Finset Sparse
namespace Mixing
noncomputable section
variable {J I : Type} [Fintype J] [Fintype I]
    (μ : Measure (J → ℝ))
def mix (x : J → I → ℝ) (a : J → ℝ) : I → ℝ := ∑ j, a j • x j
def avoid := ∀ S : Submodule ℝ (J → ℝ), S ≠ ⊤ → μ (S : Set (J → ℝ)) = 0
def linear := ∀ f : (J → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 → ∀ᵐ a ∂μ, f a ≠ 0
def keeps := ∀ (I : Type) [Fintype I] (x : J → I → ℝ), ∀ᵐ a ∂μ, supp (mix x a) = row x

omit [Fintype J] in
theorem flat : linear μ ↔ avoid μ := by
  constructor
  · intro h S n
    obtain ⟨f,p,e⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr n)
    have u := ae_iff.mp (h f p)
    simp only [not_not] at u
    exact measure_mono_null (show (S : Set _) ⊆ {a | f a = 0} from fun _ r => e r) u
  · intro h f n
    rw [ae_iff]
    simp only [not_not]
    exact h (LinearMap.ker f) (fun e => n (LinearMap.ker_eq_top.mp e))

theorem continuous (ν : Measure (J → ℝ)) [ν.IsAddHaarMeasure]
    (h : μ ≪ ν) : avoid μ :=
  fun S n => h (ν.addHaar_submodule S n)

omit [Fintype J] in
theorem active (x : J → I → ℝ) (i : I) : i ∈ row x ↔ ∃ j, x j i ≠ 0 := by
  classical
  simp [row]

omit [Fintype I] in
theorem eq (x : J → I → ℝ) (a : J → ℝ) (i : I) :
    mix x a i = ∑ j, a j*x j i := by simp [mix,sum_apply]

theorem subset (x : J → I → ℝ) (a : J → ℝ) : supp (mix x a) ⊆ row x := by
  intro i r
  rw [active]
  by_contra! h
  exact (Sparse.mem _ i).mp r (by simp [eq,h])

omit [Fintype I] in
def probe (x : J → I → ℝ) (i : I) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun a := mix x a i
  map_add' := by intro;intro;simp [eq,add_mul,sum_add_distrib]
  map_smul' := by intros;simp [eq,mul_sum,mul_assoc]

theorem preserve (h : linear μ) : keeps μ := by
  classical
  intro K inst x
  have e : ∀ᵐ a ∂μ, ∀ i, i ∈ row x → mix x a i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    by_cases b : i ∈ row x
    · obtain ⟨j,r⟩ := (active _ _).mp b
      have ne : probe x i ≠ 0 := by
        intro z
        have u : mix x (Pi.single j 1) i = 0 := by
          change probe x i _ = 0
          rw [z];rfl
        simp [eq,Pi.single_apply] at u
        exact r u
      exact (h _ ne).mono fun a l _ => l
    · exact Filter.Eventually.of_forall fun _ u => (b u).elim
  exact e.mono fun a p => Finset.Subset.antisymm (subset x a)
    (fun i b => (Sparse.mem _ i).mpr (p i b))

theorem single (h : keeps μ) : linear μ := by
  classical
  intro f n
  let x : J → Unit → ℝ := fun j _ => f (Pi.single j 1)
  have e (a : J → ℝ) : mix x a () = f a := by
    have z : ∑ j, a j • (Pi.single j 1 : J → ℝ) = a := by
      ext i
      simp [sum_apply,Pi.single_apply]
    rw [eq]
    calc
      _ = f (∑ j, a j • (Pi.single j 1 : J → ℝ)) := by simp [x,map_sum]
      _ = _ := congrArg f z
  have p : () ∈ row x := by
    rw [active]
    apply Classical.byContradiction
    intro bad
    push_neg at bad
    have u := bad
    apply n
    apply LinearMap.ext
    intro a
    rw [← e]
    simp [eq,u]
  filter_upwards [h Unit x] with a b
  rw [← e,← Sparse.mem,b]
  exact p
end
end Mixing
