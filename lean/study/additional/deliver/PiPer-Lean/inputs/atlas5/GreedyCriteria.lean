import GreedySharp
open Orders Finset
namespace Greedy
noncomputable section
variable (k : ℕ) (δ : ℝ)
def initial := ∀ (I H : Type) [DecidableEq I] [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : I → H) (T : Finset I) (x : I → ℝ),
    T.card = k → RIP a (k+1) δ → (∀ i ∈ T, x i ≠ 0) →
    ∀ i, (∀ j, |cor a (W a x T) j| ≤ |cor a (W a x T) i|) → i ∈ T

def successive := ∀ (I H : Type) [DecidableEq I] [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : I → H) (T : Finset I) (x : I → ℝ),
    T.card = k → RIP a (k+1) δ → (∀ i ∈ T, x i ≠ 0) →
    ∀ S z, S ⊆ T → S.card < k → fit a T x S z →
    ∀ i, (∀ j, |cor a (rest a T x S z) j| ≤ |cor a (rest a T x S z) i|) →
       i ∈ T ∧ i ∉ S

theorem success (p : 0 ≤ δ) : δ < 1/Real.sqrt ((k:ℝ)+1) → successive k δ := by
  intro h I H _ _ _ _ a T x size r truth S z sub u f i b
  subst k
  exact step a T x p r h truth S z sub u f i b

theorem start (hk : 0 < k) : successive k δ → initial k δ := by
  intro h I H _ _ _ _ a T x size r truth i best
  have f : fit a T x ∅ 0 := fun y => by simp [rest,W]
  have first := h I H a T x size r truth ∅ 0 (empty_subset T) (by simpa) f i
  exact (first (by simpa [rest,W] using best)).1

theorem boundary (hk : 0 < k) : initial k δ → δ < 1/Real.sqrt ((k:ℝ)+1) := by
  intro h
  by_contra! larger
  obtain ⟨r,size,truth,out,best⟩ := GreedyEdge.fails k hk
  have weak : RIP (GreedyEdge.cols k) (k+1) δ := by
    intro s u x
    exact (r s u x).trans (mul_le_mul_of_nonneg_right larger
      (sum_nonneg (fun i _ => sq_nonneg _)))
  exact out (h _ _ _ _ _ size weak truth none best)

theorem paper (hk : 0 < k) (p : 0 ≤ δ) (q : δ < 1/(Real.sqrt k+1)) :
    initial k δ ∧ successive k δ := by
  have h := success k δ p (q.trans_le (original k))
  exact ⟨start k δ hk h,h⟩
end
end Greedy
