import Project
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Grid
open JointLocal.Atom
abbrev J := Fin 5
abbrev X := J → ℝ
def one : X := ![0,1,0,0,0]
def two : X := ![1,1,0,0,0]
def S : Finset J := {0,1}
theorem suppOne : supp one = {1} := by ext i;fin_cases i <;> simp [one,supp]
theorem suppTwo : supp two = S := by ext i;fin_cases i <;> simp [S,two,supp]
def vector (u b c d : ℝ) : X := ![1,u,b,c,d]
def read (u b c d s : ℝ) := Project.instrument (vector u b c d) 0 s
def massTail (b c d : ℝ) := |b|+|c|+|d|
variable (u b c d s : ℝ)
theorem kernel (p : s ≠ 0) : line (read u b c d s) (vector u b c d) :=
  Project.kernel _ 0 s rfl p

theorem badW (p : s ≠ 0) (viol : massTail b c d < 1 + |u|) :
    ¬ optimal (read u b c d s) 2 := by
  intro w
  have m := ((kernel u b c d s p).allWeak 2).mp w S (by decide)
  have a : Sᶜ = {2,3,4} := by decide
  rw [a] at m
  have f : vector u b c d 2 = b := rfl
  have g : vector u b c d 3 = c := rfl
  have h : vector u b c d 4 = d := rfl
  simp only [cost,S,show (0:J) ≠ 1 by decide,not_false_eq_true,Finset.sum_insert,
    sum_singleton,show (2:J) ∉ ({3,4} : Finset J) by decide,show (3:J) ∉ ({4} : Finset J) by decide,
    show (0:J) ∉ ({1} : Finset J) by decide,f,g,h] at m
  change |(1:ℝ)| + |u| ≤ |b| + (|c| + |d|) at m
  rw [abs_one,← add_assoc] at m
  exact not_lt.mpr m viol

theorem singleV (p : s ≠ 0) :
    strictDual (read u b c d s) one ↔ |u| < 1 + massTail b c d := by
  rw [(kernel u b c d s p).localStrict]
  norm_num [slope,outside,one,vector,sign,Fin.sum_univ_succ,massTail,add_assoc]

theorem singleB (p : s ≠ 0) :
    dual (read u b c d s) one 1 ↔ |u| ≤ 1 + massTail b c d := by
  rw [(kernel u b c d s p).localWeak]
  norm_num [slope,outside,one,vector,sign,Fin.sum_univ_succ,massTail,add_assoc]

theorem doubleData :
    |slope two (vector u b c d)| = |1+u| ∧
    outside two (vector u b c d) = massTail b c d ∧
    1 ≤ norm2 (supp two) (vector u b c d) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [slope,two,vector,sign,Fin.sum_univ_succ]
  · norm_num [outside,two,vector,Fin.sum_univ_succ,massTail,add_assoc]
  · rw [suppTwo,norm2,Real.le_sqrt (by norm_num) (Noisy.energy _ _)]
    norm_num [S,E,vector]
    positivity

theorem doubleCase (p : s ≠ 0) (fit : |1+u| ≤ 3/8) (v : massTail b c d ≤ |1+u|) :
    approximate (read u b c d s) two ∧ ¬ good (read u b c d s) two ∧
    ¬ strictDual (read u b c d s) two ∧
    (dual (read u b c d s) two 1 ↔ |1+u| ≤ massTail b c d) := by
  obtain ⟨a,y,h⟩ := doubleData u b c d
  have l := kernel u b c d s p
  have cert : approximate (read u b c d s) two := by
    refine ⟨3/8,0,by norm_num,le_rfl,by norm_num,?_⟩
    rw [l.fit two (by norm_num) le_rfl,a]
    linarith
  have fail : ¬ strictDual (read u b c d s) two := by
    rw [l.localStrict,a,y]
    exact not_lt.mpr v
  refine ⟨cert,fun g => fail (combine _ _ ⟨g,cert⟩),fail,?_⟩
  rw [l.localWeak,a,y]

theorem singleton (n : ℕ) (k : ℕ) (p : s ≠ 0) (r : 1 ≤ k)
    (gu : rsp (read u b c d s) k ↔ yes (input n) globalU)
    (gw : optimal (read u b c d s) k ↔ yes (input n) globalL)
    (i : 2*k < (supp (vector u b c d)).card ↔ yes (input n) inject)
    (d₀ : 2*k ≤ (supp (vector u b c d)).card ↔ yes (input n) shortest)
    (g : 1 ≤ 2*s^2 ∧ s^2*|u| ≤ 1 ↔ yes (input n) gram)
    (a₀ : |u| < 1 + massTail b c d ↔ yes (input n) approx)
    (b₀ : |u| ≤ 1 + massTail b c d ↔ yes (input n) localL)
    (v : |u| < 1 + massTail b c d ↔ yes (input n) localU) :
    profile (read u b c d s) k one n := by
  refine ⟨by rwa [suppOne,card_singleton],?_⟩
  have l := kernel u b c d s p
  intro j
  cases j
  · exact gu
  · exact gw
  · exact (l.distinguish k).trans i
  · exact (l.lower k).trans d₀
  · exact (Project.gramOne _ _ _ _ (by decide : (1:J) ≠ 0) suppOne).trans g
  · exact (singleExact _ _ suppOne).trans ((singleV u b c d s p).trans a₀)
  · exact (singleB u b c d s p).trans b₀
  · exact (singleV u b c d s p).trans v

end Grid
end
end PaperLab
