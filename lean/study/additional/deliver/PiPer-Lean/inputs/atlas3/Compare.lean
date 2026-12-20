import Growth
import Audit
open scoped RealInnerProductSpace
namespace Orders
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (a : I → H)

def centered (i j : I) : ℝ := ⟪a i,a j⟫ - if i=j then 1 else 0

theorem centeredError (x : I → ℝ) (s : Finset I) :
    Isometry.error (centered a) s x = gap a x s := by
  rw [gap,← real_inner_self_eq_norm_sq]
  unfold W E Isometry.error
  rw [sum_inner,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]
  simp_rw [centered,sub_mul,Finset.sum_sub_distrib,real_inner_smul_left,
    real_inner_smul_right]
  congr 1
  · apply Finset.sum_congr rfl
    intros
    ring
  · simp [ite_mul,hi,sq]

theorem centeredRule (k : ℕ) (δ : ℝ) :
    RIP a k δ ↔ Isometry.bound (centered a) k δ := by
  simp only [RIP,Isometry.bound,centeredError,E]

theorem quadraticRule (k : ℕ) (δ : ℝ) :
    RIP a k δ ↔ Descent.sandwich (centered a) k δ :=
  (centeredRule a k δ).trans (Descent.recovery_descent _ _ _)

omit [DecidableEq I] in
theorem extend {k : ℕ} {δ b : ℝ} (h : RIP a k δ) (hb : δ ≤ b) :
    RIP a k b := fun s hs x => (h s hs x).trans
      (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => sq_nonneg _))

omit [DecidableEq I] in
theorem restrict {k t : ℕ} {δ : ℝ} (h : RIP a t δ) (ht : k ≤ t) :
    RIP a k δ := fun s hs x => h s (hs.trans ht) x

theorem doubled {s t : ℕ} {δ : ℝ} (hs : 1 ≤ s) (ht : 2*s ≤ t) (hd : 0 ≤ δ)
    (h : RIP a (2*s) δ) : RIP a t (((t:ℝ)/s-1)*δ) := by
  have b := global (by omega) h hd t ht
  rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*t/(2*s)=(t:ℝ)/s by
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]] at b
  exact b

theorem foucart {s t d : ℕ} {δ η : ℝ} (hs : 1 ≤ s) (ht : s ≤ t)
    (d1 : d ∣ s) (d2 : d ∣ t) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (h : RIP a (2*s) δ) (e : RIP a s η) :
    RIP a t ((((t:ℝ)-d)/s)*δ+(d:ℝ)/s*η) := by
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have ds := Nat.le_of_dvd hs d1
  have dp' : (d:ℝ) ≤ s := by exact_mod_cast ds
  have q : 0 ≤ (d:ℝ)/s * η := by positivity
  rcases eq_or_lt_of_le ht with eq|lt
  · subst t
    have l : 1 ≤ ((s:ℝ)-d)/s+(d:ℝ)/s := by rw [← add_div,sub_add_cancel,div_self sp.ne']
    rcases le_total δ η with w|w
    · apply extend a (restrict a h (show s ≤ 2*s by omega))
      nlinarith [mul_le_mul_of_nonneg_left w (show 0 ≤ (d:ℝ)/s by positivity)]
    · apply extend a e
      nlinarith [mul_le_mul_of_nonneg_left w (div_nonneg (sub_nonneg.mpr dp') sp.le)]
  by_cases large : 2*s ≤ t
  · apply extend a (doubled a hs large hd h)
    have v : (t:ℝ)/s-1 ≤ ((t:ℝ)-d)/s := by
      rw [sub_div]
      linarith [(div_le_one sp).mpr dp']
    exact (mul_le_mul_of_nonneg_right v hd).trans (le_add_of_nonneg_right q)
  · apply extend a (restrict a h (by omega : t ≤ 2*s))
    have e' := Nat.le_of_dvd (show 0 < t-s by omega) (Nat.dvd_sub d2 d1)
    have w : d+s ≤ t := by omega
    have e2 : (d:ℝ)+s ≤ t := by exact_mod_cast w
    have v : 1 ≤ ((t:ℝ)-d)/s := (le_div_iff₀ sp).mpr (by linarith)
    exact (le_mul_of_one_le_left hd v).trans (le_add_of_nonneg_right q)
end
end Orders
