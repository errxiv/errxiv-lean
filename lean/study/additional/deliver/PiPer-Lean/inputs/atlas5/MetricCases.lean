import NativeMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped RealInnerProductSpace
open Pullback
namespace MetricCases
noncomputable section
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def pair (x y : ℝ) : V 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x,y]
def triple (x y z : ℝ) : V 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x,y,z]
theorem sq (v : V 2) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [PiLp.inner_apply,Fin.sum_univ_two,pow_two]

theorem cube (v : V 3) : ‖v‖^2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [PiLp.inner_apply,Fin.sum_univ_three,pow_two,add_assoc]

def encode (b : ℝ) : V 2 →ₗ[ℝ] V 3 where
  toFun v := triple (v 0) (b*v 1) 0
  map_add' x y := by ext i;fin_cases i <;> simp [triple,mul_add]
  map_smul' r x := by ext i;fin_cases i <;> simp [triple]; ring
def decode (a b : ℝ) : V 3 →ₗ[ℝ] V 2 where
  toFun v := pair (v 0+a*v 2) (v 1/b)
  map_add' x y := by ext i;fin_cases i <;> simp [pair] <;> ring
  map_smul' r x := by ext i;fin_cases i <;> simp [pair] <;> ring

def system (a b : ℝ) (p : 0 < b) : Codec (V 2) (V 3) where
  A := encode b
  S := decode a b
  left x := by ext i;fin_cases i <;> simp [encode,decode,triple,pair,p.ne',mul_div_cancel_left₀]

variable (a b : ℝ) (p : 0 < b)
theorem step1 : short (system a b p) ↔ a = 0 := by
  constructor
  · intro h
    have t := shortOrth _ h (triple 0 0 1) (pair 1 0)
    simpa [P,system,encode,decode,triple,pair,PiLp.inner_apply,Fin.sum_univ_three] using t
  · rintro rfl v
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cube,cube]
    simp [P,system,encode,decode,triple,pair,p.ne',mul_div_cancel₀]
    nlinarith

theorem step2 : uniform (system a b p) ↔ b = 1 := by
  constructor
  · rintro ⟨c,h,e⟩
    have i := congrArg (fun t : ℝ => t^2) (e (pair 1 0))
    have j := congrArg (fun t : ℝ => t^2) (e (pair 0 1))
    simp [cube,sq,mul_pow,system,encode,triple,pair] at i j
    nlinarith
  · rintro rfl
    refine ⟨1,one_pos,fun v => ?_⟩
    rw [one_mul,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),cube,sq]
    simp [system,encode,triple]

def realizes (o u n : Bool) := ∃ d : Codec (V 2) (V 3),
  (short d ↔ o) ∧ (uniform d ↔ u) ∧ (nativeLip d ↔ n)
theorem exactly (o u n : Bool) : realizes o u n ↔ (n ↔ o ∧ u) := by
  constructor
  · rintro ⟨d,i,j,k⟩
    rw [← i,← j,← k,metric]
  · intro h
    let a : ℝ := if o then 0 else 1
    let b : ℝ := if u then 1 else 2
    have p : 0 < b := by cases u <;> norm_num [b]
    have i : short (system a b p) ↔ o := by rw [step1];cases o <;> norm_num [a]
    have j : uniform (system a b p) ↔ u := by rw [step2];cases u <;> norm_num [b]
    exact ⟨system a b p,i,j,by rw [metric,i,j,h]⟩
end
end MetricCases
