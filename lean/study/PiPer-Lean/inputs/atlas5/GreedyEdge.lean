import GreedyPath
import MetricCases
open Finset Orders Greedy
open scoped RealInnerProductSpace
namespace GreedyEdge
noncomputable section
abbrev J (k : ℕ) := Option (Fin k)
abbrev V (k : ℕ) := EuclideanSpace ℝ (J k)
variable (k : ℕ)
def u := Real.sqrt ((k:ℝ)/(k+1))
def table (i j : J k) : ℝ := match i,j with
  | none,none => 1
  | none,some _ => u k/k
  | some _,none => 0
  | some a,some b => if a = b then u k else 0
def cols (i : J k) : V k := (WithLp.equiv 2 (J k → ℝ)).symm (table k i)

theorem sq : u k ^ 2 = (k:ℝ)/(k+1) := Real.sq_sqrt (by positivity)

theorem diagonal (i j : Fin k) :
    ⟪cols k (some i),cols k (some j)⟫ = if i=j then (k:ℝ)/(k+1) else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [cols,table,ite_mul,mul_ite,← sq k,pow_two,eq_comm]

theorem cross (p : 0 < k) (i : Fin k) :
    ⟪cols k (some i),cols k none⟫ = 1/((k:ℝ)+1) := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [cols,table,mul_ite,ite_mul]
  have h : (0:ℝ) < k := by exact_mod_cast p
  field_simp
  have t := sq k
  field_simp at t
  linarith

theorem last (p : 0 < k) :
    ⟪cols k none,cols k none⟫ = 1 + 1/((k:ℝ)+1) := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [cols,table]
  have h : (0:ℝ) < k := by exact_mod_cast p
  have t := sq k
  field_simp at t ⊢
  linarith [congrArg (fun z : ℝ => (k:ℝ)*z) t]

variable (x : J k → ℝ)
def total := ∑ i : Fin k,x (some i)
def en := ∑ i : Fin k,(x (some i))^2

theorem goodCor (p : 0 < k) (i : Fin k) :
    cor (cols k) (W (cols k) x univ) (some i) =
      x none / ((k:ℝ)+1) + x (some i)*((k:ℝ)/(k+1)) := by
  rw [cor,W,Fintype.sum_option,inner_add_right,inner_sum]
  simp only [real_inner_smul_right,cross k p,diagonal,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  ring

theorem extraCor (p : 0 < k) :
    cor (cols k) (W (cols k) x univ) none =
      x none * (1+1/((k:ℝ)+1)) + total k x/((k:ℝ)+1) := by
  rw [cor,W,Fintype.sum_option,inner_add_right,inner_sum]
  have e (i : Fin k) := (real_inner_comm (cols k (some i)) (cols k none)).trans (cross k p i)
  simp only [real_inner_smul_right,last k p,e,total,← sum_mul]
  ring
end
end GreedyEdge
