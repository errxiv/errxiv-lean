import PowerLocal
import Mathlib.Data.Fin.VecNotation
open Sparse PowerLocal SmallP
namespace PowerEdge
noncomputable section
abbrev V := Fin 3 → ℝ
def measure : V →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x 0 + x 1 + x 2, x 2 - x 0)
  map_add' := by intro u v;ext <;> simp <;> ring
  map_smul' := by intro r x;ext <;> simp <;> ring

def fit (b : ℝ) (z : ℝ × ℝ) := (z.1-b)^2 + z.2^2
def full : V := fun _ => 1

theorem generalPosition (v : V) (h : measure v = 0) (k : (supp v).card ≤ 2) : v = 0 := by
  have a : v 0 + v 1 + v 2 = 0 := congrArg Prod.fst h
  have b : v 2 - v 0 = 0 := congrArg Prod.snd h
  by_cases e : v 0 = 0
  · ext i
    fin_cases i <;> simp <;> linarith
  have c : supp v = Finset.univ := by
    ext i
    simp only [Sparse.mem,Finset.mem_univ,iff_true]
    fin_cases i <;> simp <;> (intro t;apply e;linarith)
  rw [c] at k
  simp at k

theorem minimizer (x : V) : cost measure (fit 4) 1 2 full ≤ cost measure (fit 4) 1 2 x := by
  norm_num [cost,measure,fit,full,mass,Fin.sum_univ_succ]
  linarith [sq_nonneg (x 0 + x 1 + x 2 - 3),sq_nonneg (x 2 - x 0),
    le_abs_self (x 0),le_abs_self (x 1),le_abs_self (x 2)]

theorem dense : (supp full).card = 3 ∧
    IsLocalMin (cost measure (fit 4) 1 2) full ∧
    (∀ x, cost measure (fit 4) 1 2 full ≤ cost measure (fit 4) 1 2 x) := by
  have h : supp full = Finset.univ := by
    ext i
    fin_cases i <;> simp [Sparse.mem,full]
  exact ⟨by simp [h],Filter.Eventually.of_forall minimizer,minimizer⟩

theorem off (p : ℝ) (x : V) :
    cost measure (fit 3) p 0 full ≤ cost measure (fit 3) p 0 x := by
  norm_num [cost,measure,full,fit]
  positivity

theorem alternative :
    let y : V := fun i => if i = 1 then 3 else 0
    (supp y).card = 1 ∧ cost measure (fit 4) 1 2 y = cost measure (fit 4) 1 2 full := by
  intro y
  have c : supp y = {1} := by
    ext i
    fin_cases i <;> simp [Sparse.mem,y]
  norm_num [show (2:Fin 3) ≠ 1 by decide,c,cost,measure,full,fit,y,mass,Fin.sum_univ_succ]
end
end PowerEdge
