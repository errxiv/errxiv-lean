import RiskSharp
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Precise

abbrev Space (n : ℕ) := Option (Option (Option (Fin n)))
variable (n : ℕ)
def signal : Space n → ℝ
  | none => 0
  | some _ => 1

def dir (u t : ℝ) : Space n → ℝ
  | none => 1
  | some none => u+t
  | some (some none) => u-t
  | some (some (some _)) => u

theorem card : (supp (signal n)).card = n+2 := by
  simp [supp,card_filter,Fintype.sum_option,signal]

theorem sums (u t : ℝ) :
    outside (signal n) (dir n u t) = 1 ∧
    slope (signal n) (dir n u t) = (n+2:ℝ)*u ∧
    norm2 (supp (signal n)) (dir n u t) ^ 2 = (n+2:ℝ)*u^2 + 2*t^2 := by
  rw [Noisy.square]
  norm_num [outside,slope,supp,E,sum_filter,Fintype.sum_option,signal,dir,sign]
  constructor <;> ring

theorem coefficients (L : ℝ) (hL : 0 ≤ L) (lb : 1 ≤ (n+2:ℝ)*L^2) :
    ∃ v : Space n → ℝ, v none = 1 ∧ outside (signal n) v = 1 ∧
       |slope (signal n) v| = 1 ∧ norm2 (supp (signal n)) v = L := by
  let u := 1/(n+2:ℝ)
  let t := Real.sqrt ((L^2-u)/2)
  have pk : 0 < (n+2:ℝ) := by positivity
  have hu : (n+2:ℝ)*u = 1 := mul_one_div_cancel pk.ne'
  have hu' : u ≤ L^2 := (div_le_iff₀ pk).mpr (by linarith)
  have ht : t^2 = (L^2-u)/2 := Real.sq_sqrt (by linarith)
  obtain ⟨a,b,c⟩ := sums n u t
  refine ⟨dir n u t,rfl,a,by rw [b,hu,abs_one],?_⟩
  apply (sq_eq_sq₀ (Noisy.nonneg _ _) hL).mp
  rw [c,ht, sq u, ← mul_assoc,hu]
  ring

def sensor (v : Space n → ℝ) := Project.instrument v none 1

theorem border (L : ℝ) (hL : 0 ≤ L) (lb : 1 ≤ (n+2:ℝ)*L^2) :
    ∃ v : Space n → ℝ, (∀ C, risk (sensor n v) (signal n) C ↔ L ≤ C) ∧
      dual (sensor n v) (signal n) 1 ∧ ¬ strictDual (sensor n v) (signal n) ∧
      ∀ e q : ℝ, 0 ≤ e → 0 ≤ q → (near (sensor n v) (signal n) e q ↔ 1 ≤ q + L*e) := by
  obtain ⟨v,u,b,h,a⟩ := coefficients n L hL lb
  have l : line (sensor n v) v := Project.kernel _ none 1 u one_ne_zero
  refine ⟨v,fun C => ?_,?_,?_,fun e q he hq => ?_⟩
  · simp [l.control _ C,h,b,a]
  · simp [l.localWeak (signal n),h,b]
  · simp [l.localStrict (signal n),h,b]
  · rw [l.fit (signal n) he hq,h,b,a,one_mul,add_comm]

end Precise
end
end PaperLab
