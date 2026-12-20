import Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped RealInnerProductSpace
namespace Orders
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Space (I : Type) := EuclideanSpace ℝ (Option I)
def columns (a b : ℝ) (i : I) : Space I :=
  EuclideanSpace.single (some i) (√a) + EuclideanSpace.single none (√b)

theorem gram {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : I) :
    ⟪columns a b i, columns a b j⟫ = (if i=j then a else 0) + b := by
  simp only [columns,inner_add_left,inner_add_right,EuclideanSpace.inner_single_left]
  by_cases e : i=j
  · subst j
    simp [← sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  · simp [e,Ne.symm e,← sq,Real.sq_sqrt ha,Real.sq_sqrt hb]

theorem quadratic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Finset I) (x : I → ℝ) :
    ‖W (columns a b) x s‖^2 = a*E x s + b*(∑ i ∈ s,x i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold W E
  rw [sum_inner]
  have one (i : I) (hi : i ∈ s) :
      ⟪x i • columns a b i, ∑ j ∈ s, x j • columns a b j⟫ =
      a * (x i)^2 + (b * ∑ j ∈ s,x j) * x i := by
    rw [real_inner_smul_left,inner_sum]
    simp_rw [real_inner_smul_right,gram ha hb,mul_add,Finset.sum_add_distrib,
      mul_ite,mul_zero,Finset.sum_ite_eq,if_pos hi,← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl one,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

omit [Fintype I] [DecidableEq I] in
theorem sumEstimate (s : Finset I) (x : I → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ (s.card:ℝ)*E x s := by
  simpa [E] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x

theorem template {a b δ : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : 1-δ ≤ a) (hi : a+b*m ≤ 1+δ) : RIP (I:=I) (columns a b) m δ := by
  intro s hs x
  have en : 0 ≤ E x s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have u := (sumEstimate s x).trans (mul_le_mul_of_nonneg_right
    (show (s.card:ℝ) ≤ m by exact_mod_cast hs) en)
  rw [gap,quadratic ha hb,abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right lo en,mul_nonneg hb (sq_nonneg (∑ i ∈ s,x i))]
  · linarith [mul_le_mul_of_nonneg_right hi en,mul_le_mul_of_nonneg_left u hb]

theorem necessaryUpper {n : ℕ} {a b u : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : globalUpper (I:=Fin n) (columns a b) n u) : a+b*n ≤ u := by
  have h := hu Finset.univ (by simp) (fun _ => 1)
  rw [quadratic ha hb] at h
  simp only [E,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact (mul_le_mul_iff_of_pos_right (by exact_mod_cast hn : (0:ℝ)<n)).mp (by linarith)

theorem necessaryLower {n k : ℕ} {a b l : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : restrictedLower (I:=Fin n) (columns a b) k l) : l ≤ a := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have c : ({i,j}:Finset (Fin n)).card ≤ k := by simpa [ne] using hk
  have h := hl {i,j} c (fun r => if r=i then 1 else -1)
  rw [quadratic ha hb] at h
  simp [E,ne,Ne.symm ne] at h
  linarith

def extremum (n m : ℕ) (δ : ℝ) : Fin n → Space (Fin n) := columns (1-δ) (2*δ/m)

theorem admissible (n : ℕ) {m : ℕ} {δ : ℝ} (hm : 0 < m) (hd : 0 ≤ δ) (h1 : δ ≤ 1) :
    RIP (extremum n m δ) m δ := by
  apply template (by linarith : 0 ≤ 1-δ) (by positivity) le_rfl
  rw [div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  linarith

theorem sharp {n m : ℕ} {δ u : ℝ} (hm : 2 ≤ m) (mn : m ≤ n) (hd : 0 ≤ δ) (h1 : δ ≤ 1) :
    (∀ a : Fin n → Space (Fin n), RIP a m δ → RIP a n u) ↔ (2*(n:ℝ)/m-1)*δ ≤ u := by
  constructor
  · intro h
    have r := h _ (admissible n (by omega) hd h1)
    have t : globalUpper (extremum n m δ) n (1+u) := by
      intro s hs x
      have top := (abs_le.mp (r s hs x)).2
      unfold gap at top
      linarith
    have b := necessaryUpper (by omega) (by linarith) (by positivity) t
    simp only [div_eq_mul_inv] at b ⊢
    linarith
  · intro h a ha s hs x
    exact (global hm ha hd n mn s hs x).trans (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
end
end Orders
