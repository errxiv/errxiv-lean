import PaperA9
import GramFrontier
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace PaperLab.Edge
open ComplexCert
noncomputable section

abbrev J := Fin 3
abbrev Y := EuclideanSpace ℂ (Fin 2)
def S : Finset J := {0,1}
def pair (a b : ℝ) : Y := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![(a:ℂ),(b:ℂ)]
def columns (s t : ℝ) : J → Y := ![pair s 0,pair 0 s,pair (-s*t) (-s*(1-t))]
def x : J → ℝ := ![1,1,0]
def z (t : ℝ) : J → ℂ := ![((1-t/2:ℝ):ℂ),((1-(1-t)/2:ℝ):ℂ),(-1/2:ℂ)]
variable (s t : ℝ)
theorem last {α : Type} (a b c : α) : (![a,b,c] : J → α) 2 = c := rfl

theorem insideEntry (i j : J) (hi : i ∈ S) (hj : j ∈ S) :
    ⟪columns s t i,columns s t j⟫_ℂ = if j=i then ((s^2:ℝ):ℂ) else 0 := by
  simp [S] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [last,columns,pair,PiLp.inner_apply,Fin.sum_univ_two] <;> ring

theorem good {K : ℝ} (p : 0 ≤ K) (e : K*s^2 = 1) :
    inverseOn (columns s t) S K := by
  rw [inverseTranslation]
  intro d
  refine ⟨fun i => (K:ℂ)*d i,fun i hi => ?_,?_⟩
  · rw [ComplexCert.restrict,inner_sum,sum_eq_single i]
    · rw [inner_smul_right,insideEntry _ _ _ _ hi hi,if_pos rfl,mul_right_comm,← Complex.ofReal_mul,e]
      simp
    · intro j hj ne
      rw [inner_smul_right,insideEntry _ _ _ _ hi hj,if_neg ne,mul_zero]
    · exact fun n => (n hi).elim
  · have eq (i : J) : ‖(K:ℂ) * d i‖^2 = K^2*‖d i‖^2 := by
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [size,eq,← mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg p]
    exact le_rfl

theorem outsideEntry : size S (fun j => ⟪columns s t 2,columns s t j⟫_ℂ) =
    s^2 * Real.sqrt (t^2+(1-t)^2) := by
  have a : ⟪columns s t 2,columns s t 0⟫_ℂ = ((-s^2*t:ℝ):ℂ) := by
    norm_num [last,columns,pair,PiLp.inner_apply,Fin.sum_univ_two];ring
  have b : ⟪columns s t 2,columns s t 1⟫_ℂ = ((-s^2*(1-t):ℝ):ℂ) := by
    norm_num [last,columns,pair,PiLp.inner_apply,Fin.sum_univ_two];ring
  rw [size,S,sum_pair (by decide : (0:J) ≠ 1)]
  simp only [a,b,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show (-s^2*t)^2 + (-s^2*(1-t))^2 = (s^2)^2 * (t^2+(1-t)^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem off {c : ℝ} (bound : s^2 * Real.sqrt (t^2+(1-t)^2) ≤ c) :
    cross (columns s t) S c := by
  intro i hi
  have eq : i = 2 := by fin_cases i <;> simp [S] at *
  subst i
  exact (outsideEntry s t).le.trans bound

theorem seen : read (columns s t) (z t) = read (columns s t) (fun i => (x i:ℂ)) := by
  ext i
  fin_cases i <;> norm_num [last,ComplexCert.read,Fin.sum_univ_three,x,z,columns,pair] <;> ring

theorem tie (high : t ≤ 2) (low : -1 ≤ t) : ¬unique (columns s t) (fun i => (x i:ℂ)) := by
  intro all
  have ne : z t ≠ fun i => (x i:ℂ) := by
    intro h
    have e := congrFun h 2
    norm_num [last,z,x] at e
  have p := all _ (seen s t) ne
  have f : ‖z t 0‖ = 1-t/2 := by
    change ‖((1-t/2:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have g : ‖z t 1‖ = 1-(1-t)/2 := by
    change ‖((1-(1-t)/2:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [cost,cost,Fin.sum_univ_three,Fin.sum_univ_three,f,g] at p
  norm_num [last,x,z,norm_div] at p
  linarith

end
end PaperLab.Edge
