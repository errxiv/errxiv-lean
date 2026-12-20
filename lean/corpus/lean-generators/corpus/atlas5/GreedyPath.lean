import GreedyBound
import Pullback
open scoped RealInnerProductSpace
open Orders Finset
namespace Greedy
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (a : I → H) (T : Finset I) (x : I → ℝ)
def rest (S : Finset I) (z : I → ℝ) := W a x T - W a z S
def fit (S : Finset I) (z : I → ℝ) := ∀ y, ‖rest a T x S z‖ ≤ ‖rest a T x S y‖
def diff (S : Finset I) (z : I → ℝ) (i : I) := x i - if i ∈ S then z i else 0

theorem ortho {S : Finset I} {z : I → ℝ} (h : fit a T x S z) {i : I} (m : i ∈ S) :
    cor a (rest a T x S z) i = 0 := by
  rw [cor,real_inner_comm]
  apply Pullback.vanish
  intro t
  let y := fun j => z j - if j = i then t else 0
  have e : W a y S = W a z S - t • a i := by
    simp only [W,y,sub_smul,sum_sub_distrib,ite_smul,zero_smul,sum_ite_eq',m,if_true]
  have v := h y
  rwa [rest,rest,e,sub_sub_eq_add_sub,add_sub_right_comm] at v

theorem reveal {S : Finset I} (sub : S ⊆ T) (z : I → ℝ) :
    W a (diff x S z) T = rest a T x S z := by
  have e : (∑ i ∈ T, if i ∈ S then z i • a i else 0) = W a z S := by
    have u : T.filter (fun i => i ∈ S) = S := by
      ext i;exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
    rw [← sum_filter,u];rfl
  simp only [diff,W,sub_smul,ite_smul,zero_smul,sum_sub_distrib,e]
  rfl

theorem step {δ : ℝ} (p : 0 ≤ δ) (r : RIP a (T.card+1) δ)
    (q : δ < 1/Real.sqrt ((T.card:ℝ)+1)) (truth : ∀ i ∈ T, x i ≠ 0)
    (S : Finset I) (z : I → ℝ) (sub : S ⊆ T) (small : S.card < T.card)
    (h : fit a T x S z) (i : I)
    (best : ∀ j, |cor a (rest a T x S z) j| ≤ |cor a (rest a T x S z) i|) :
    i ∈ T ∧ i ∉ S := by
  have u : 0 < E (diff x S z) T := by
    obtain ⟨l,hl,n⟩ := not_subset.mp (fun e : T ⊆ S => (not_le.mpr small) (card_le_card e))
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨l,hl,by simp [diff,n,sq_pos_of_ne_zero (truth l hl)]⟩
  rw [← reveal a T x sub] at best
  have t := chooseTrue a T (diff x S z) p r q u i best
  rw [reveal a T x sub] at t
  exact ⟨t.1,fun v => t.2 (ortho a T x h v)⟩

theorem path {δ : ℝ} (p : 0 ≤ δ) (r : RIP a (T.card+1) δ)
    (q : δ < 1/Real.sqrt ((T.card:ℝ)+1)) (truth : ∀ i ∈ T, x i ≠ 0)
    (S : ℕ → Finset I) (z : ℕ → I → ℝ) (i : ℕ → I) (start : S 0 = ∅)
    (nextS : ∀ k < T.card, S (k+1) = insert (i k) (S k))
    (ls : ∀ k < T.card, fit a T x (S k) (z k))
    (best : ∀ k < T.card, ∀ j, |cor a (rest a T x (S k) (z k)) j| ≤
      |cor a (rest a T x (S k) (z k)) (i k)|) : S T.card = T := by
  have stage (k : ℕ) (u : k ≤ T.card) : S k ⊆ T ∧ (S k).card = k := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have w : k < T.card := u
      obtain ⟨e,f⟩ := ih w.le
      have m := step a T x p r q truth _ _ e (by omega) (ls k w) (i k) (best k w)
      rw [nextS k w,card_insert_of_not_mem m.2,f]
      exact ⟨insert_subset m.1 e,rfl⟩
  exact eq_of_subset_of_card_le (stage T.card le_rfl).1 (stage T.card le_rfl).2.ge
end
end Greedy
