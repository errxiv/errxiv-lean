import JointSensor
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy
open scoped RealInnerProductSpace
namespace JointLocal
noncomputable section
open Atom
theorem gram : good (M 2 1) y := by
  constructor
  · intro w
    refine ⟨w,?_,by linarith [Noisy.nonneg (supp y) w]⟩
    intro i hi
    rw [sy,mem_singleton] at hi
    subst i
    norm_num [sy,W,a,M,readout,basis,Pi.single_apply,PiLp.inner_apply,Fin.sum_univ_two,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide, show (⟨2,by decide⟩:Fin 3)=2 by rfl]
  · intro i hi
    rw [sy,mem_singleton] at hi
    fin_cases i <;> norm_num [sy,norm2,E,a,M,readout,basis,Pi.single_apply,PiLp.inner_apply,Fin.sum_univ_two,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide, show (⟨2,by decide⟩:Fin 3)=2 by rfl] at *
theorem badGram : ¬good (M 1 2) y := by
  intro h
  have k := h.2 2 (by simp [sy])
  rw [norm2,Real.sqrt_le_iff] at k
  norm_num [sy,E,a,M,readout,basis,Pi.single_apply,PiLp.inner_apply,Fin.sum_univ_two,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide, show (⟨2,by decide⟩:Fin 3)=2 by rfl] at k

theorem missGlobal : ¬ holds (M 2 1) 1 y .globalU ∧ ∀ j : Atom, j ≠ .globalU → holds (M 2 1) 1 y j := by
  have i := inject 2 1 one_ne_zero (by norm_num)
  have t := target 2 1 one_ne_zero (by norm_num)
  constructor
  · change ¬ rsp _ _
    rw [full _ _ one_ne_zero (by norm_num)]
    norm_num
  intro j ne
  cases j
  · exact False.elim (ne rfl)
  · exact (weak _ _ one_ne_zero (by norm_num)).mpr (by norm_num)
  · exact i
  · exact WeakSpark.strong _ 1 i
  · exact gram
  · exact necessary _ _ t
  · exact LocalCases.weakOfStrict _ _ t
  · exact t

theorem missGram : ¬ holds (M 1 2) 1 y .gram ∧ ∀ j : Atom, j ≠ .gram → holds (M 1 2) 1 y j := by
  have s := (full 1 2 (by norm_num) le_rfl).mpr (by norm_num)
  have t := (universal _ _).mp s _ hy
  have i := positiveRange _ _ s
  refine ⟨badGram,?_⟩
  intro j ne
  cases j
  · exact s
  · exact lower _ _ s
  · exact i
  · exact WeakSpark.strong _ _ i
  · exact False.elim (ne rfl)
  · exact necessary _ _ t
  · exact LocalCases.weakOfStrict _ _ t
  · exact t

def generates (s : Finset Atom) := ∀ (I F : Type) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (B : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ),
    (supp x).card ≤ k → (∀ j ∈ s, holds B k x j) → ∀ j, holds B k x j

theorem criterion (s : Finset Atom) : generates s ↔ globalU ∈ s ∧ Atom.gram ∈ s := by
  constructor
  · intro h
    constructor
    · by_contra z
      exact missGlobal.1 (h _ _ (M 2 1) 1 y hy
        (fun j u => missGlobal.2 j (fun e => z (e ▸ u))) _)
    · by_contra z
      exact missGram.1 (h _ _ (M 1 2) 1 y hy
        (fun j u => missGram.2 j (fun e => z (e ▸ u))) _)
  · rintro ⟨a,b⟩ I F _ _ _ _ B k x u h
    exact enough B k x u (h _ a) (h _ b)

theorem pair : generates {globalU,Atom.gram} ∧ ∀ s, generates s → {globalU,Atom.gram} ⊆ s := by
  simp [criterion,Finset.insert_subset_iff]
end
end JointLocal
