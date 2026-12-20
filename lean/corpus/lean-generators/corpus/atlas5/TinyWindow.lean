import CircleGrid
open Real Complex
namespace TinyWindow
noncomputable section
def alltop (q : Fin 2) : ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q.val:ℂ)^3 / 2)
def shift (x : Fin 2 → ℂ) (q : Fin 2) := x (q + 1)
theorem boundary : Nat.Prime 2 ∧ (1:ℝ) < (Real.sqrt 2 + 1)/2 := by
  refine ⟨Nat.prime_two,?_⟩
  have p : (1:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith
theorem first : alltop 0 = 1 / (Real.sqrt 2 : ℂ) := by simp [alltop]
theorem second : alltop 1 = -(1 / (Real.sqrt 2 : ℂ)) := by
  unfold alltop
  rw [show (1:Fin 2).val = 1 by rfl,Nat.cast_one]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1:ℂ)^3 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I,mul_neg_one]
theorem collision : (fun x : Fin 2 → ℂ => x) ≠ (fun x => -shift x) ∧
    alltop = -shift alltop := by
  constructor
  · intro e
    have h := congrFun (congrFun e (fun _ => 1)) 0
    norm_num [shift] at h
  · funext i
    fin_cases i
    · change alltop 0 = -alltop 1
      rw [first,second,neg_neg]
    · change alltop 1 = -alltop 0
      rw [first,second]
end
end TinyWindow
