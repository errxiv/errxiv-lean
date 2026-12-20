import Hilbert
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset
namespace Rearrange
variable {I : Type} [LinearOrder I] [Fintype I]
def initialSet (s : Finset I) := ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s

omit [Fintype I] in
theorem weighted (b c : I → ℝ) (h : ∀ s : Finset I, initialSet s →
    ∑ i ∈ s, b i ≤ ∑ i ∈ s, c i) (s : Finset I) (p : initialSet s)
    (a : I → ℝ) (ma : Antitone a) (na : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i * b i ≤ ∑ i ∈ s, a i * c i := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · simp [e]
    let k := s.max' e
    have kin : k ∈ s := s.max'_mem _
    have le (i) (m : i ∈ s) : i ≤ k := s.le_max' i m
    have t : initialSet (s.erase k) := by
      intro i hi j ji
      obtain ⟨ne,m⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨(ji.trans_lt ((le _ m).lt_of_ne ne)).ne,p i m j ji⟩
    have v := ih _ (erase_ssubset kin) t (fun i => a i - a k)
      (fun _ _ r => sub_le_sub (ma r) le_rfl)
      (fun i m => sub_nonneg.mpr (ma (le _ (mem_erase.mp m).2)))
    have eq (q : I → ℝ) :
        ∑ i ∈ s.erase k,(a i-a k)*q i = ∑ i ∈ s,a i*q i - a k*∑ i ∈ s,q i := by
      have add := sum_erase_add s (fun i => (a i-a k)*q i) kin
      simp only [sub_self,zero_mul,add_zero] at add
      rw [add]
      simp only [sub_mul,sum_sub_distrib,mul_sum]
    rw [eq,eq] at v
    linarith [mul_le_mul_of_nonneg_left (h s p) (na _ kin)]

theorem mass (D : I → I → ℝ) (a : ∀ i j, 0 ≤ D i j)
    (r : ∀ i, ∑ j, D i j ≤ 1) (c : ∀ j, ∑ i, D i j ≤ 1)
    (b : I → ℝ) (m : Antitone b) (n : ∀ j, 0 ≤ b j)
    (s : Finset I) (p : initialSet s) :
    ∑ i ∈ s, ∑ j, D i j*b j ≤ ∑ i ∈ s,b i := by
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  let k := s.max' e
  have kin : k ∈ s := s.max'_mem _
  let q := fun j => ∑ i ∈ s, D i j
  have l (j) : 0 ≤ q j := sum_nonneg fun i _ => a i j
  have u (j) : q j ≤ 1 := le_trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => a i j)) (c j)
  have tot : ∑ j,q j ≤ ∑ _i ∈ s,(1:ℝ) := by
    unfold q
    rw [sum_comm]
    exact sum_le_sum (fun i _ => r i)
  have bnd : ∑ j,q j*(b j-b k) ≤ ∑ j ∈ s, (b j-b k) := by
    have eq : ∑ j ∈ s, (b j-b k) = ∑ j, if j ∈ s then (b j-b k) else 0 := by
      rw [sum_ite_mem,univ_inter]
    rw [eq]
    apply sum_le_sum
    intro j _
    by_cases hi : j ∈ s
    · rw [if_pos hi]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (m (s.le_max' _ hi))) (u j)
    · rw [if_neg hi]
      exact mul_nonpos_of_nonneg_of_nonpos (l j)
        (sub_nonpos.mpr (m (le_of_not_ge fun z => hi (p _ kin _ z))))
  rw [sum_comm]
  simp only [← sum_mul]
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at bnd
  change ∑ j, q j*b j ≤ _
  have t := mul_le_mul_of_nonneg_right tot (n k)
  rw [sum_mul (s:=s)] at t
  simp only [one_mul] at t
  linarith
theorem rearrange (D : I → I → ℝ) (pos : ∀ i j, 0 ≤ D i j)
    (row : ∀ i, ∑ j, D i j ≤ 1) (col : ∀ j, ∑ i, D i j ≤ 1)
    (a b : I → ℝ) (ma : Antitone a) (mb : Antitone b)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j) :
    ∑ i, a i * ∑ j, D i j*b j ≤ ∑ i,a i*b i :=
  weighted _ _ (mass D pos row col b mb nb) univ
    (fun _ _ _ _ => mem_univ _) a ma (fun i _ => na i)
end Rearrange
