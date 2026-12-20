import ExpFamily
open Finset
namespace ExpFamily
noncomputable section
def left (n : ℕ) := range n ×ˢ range n
def right (d n : ℕ) := range (d+1) ×ˢ range ((d+1)*n)
def side (d : ℕ) := (d+1)*(d+1)*(d+1)+1
theorem less (d : ℕ) : (right d (side d)).card < (left (side d)).card ∧
    d < (left (side d)).card ∧ d < side d := by
  have l : (d+1)*(d+1) < side d := by unfold side; nlinarith [Nat.zero_le (d*((d+1)*(d+1)))]
  have u : d < side d := by nlinarith
  simp only [left,right,card_product,card_range]
  refine ⟨?_,?_,u⟩
  · rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right l (by omega)
  · nlinarith

theorem aspect (d : ℕ) : (d+1)*(right d (side d)).card < (left (side d)).card := by
  simp only [left,right,card_product,card_range]
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by unfold side;omega)

theorem fits (k m n : ℕ) (p : 0 < n) (x : Pt) (hx : x ∈ left n) :
    edge k m x ⊆ right (2*k+m) n := by
  intro r hr
  obtain ⟨a,b⟩ := mem_product.mp hx
  have u := mem_range.mp a
  have v := mem_range.mp b
  rcases mem_union.mp hr with h|h
  · obtain ⟨j,w,rfl⟩ := mem_image.mp h
    have hj := mem_range.mp w
    simp only [right,mem_product,mem_range]
    exact ⟨by omega,by nlinarith⟩
  · obtain ⟨j,w,rfl⟩ := mem_image.mp h
    have hj := mem_range.mp w
    simp only [right,mem_product,mem_range,line]
    exact ⟨by omega,by nlinarith [Nat.mul_le_mul u.le (show j ≤ 2*k+m by omega)]⟩

def test (k : ℕ) := (range k).image (fun j => (j,(0:ℕ)))
theorem sparse (k n : ℕ) (hk : k ≤ n) :
    (test k).card = k ∧ test k ⊆ left n := by
  constructor
  · rw [test,card_image_of_injOn,card_range]
    intro i _ j _ e
    exact congrArg Prod.fst e
  · intro r hr
    obtain ⟨i,h,rfl⟩ := mem_image.mp hr
    have u := mem_range.mp h
    simp [left,u.trans_le hk,show 0 < n by omega]

def count (k m : ℕ) (s : Finset Pt) (r : Pt) : ℝ :=
    ∑ x ∈ s, if r ∈ edge k m x then (1:ℝ) else 0
def energy (k m n : ℕ) (s : Finset Pt) :=
    ∑ r ∈ right (2*k+m) n, (count k m s r)^2
theorem high (k m n : ℕ) (p : 0 < n) :
    2*(k:ℝ)*k^2 ≤ energy k m n (test k) := by
  have sub : hub k ⊆ right (2*k+m) n := by
    have v : ((0:ℕ),(0:ℕ)) ∈ left n := by simp [left,p]
    exact fun _ h => fits k m n p _ v (mem_union_left _ h)
  have eq : (hub k).card = 2*k := by
    rw [hub,card_image_of_injOn,card_range]
    intro _ _ _ _ e
    exact congrArg Prod.snd e
  have e (r : Pt) (u : r ∈ hub k) : count k m (test k) r = (k:ℝ) := by
    simp [count,edge,u,(sparse k k le_rfl).1]
  calc
    _ = ∑ _r ∈ hub k, (k:ℝ)^2 := by simp [eq]
    _ = ∑ r ∈ hub k, (count k m (test k) r)^2 := sum_congr rfl fun r u => by rw [e r u]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

def normalized (k m n : ℕ) (s : Finset Pt) :=
    ∑ r ∈ right (2*k+m) n, (count k m s r / Real.sqrt (2*k + (m:ℝ)))^2
theorem scaled (k m n : ℕ) (s : Finset Pt) :
    normalized k m n s = energy k m n s / (2*k+(m:ℝ)) := by
  simp only [normalized,energy,div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*k+(m:ℝ)),sum_div]
end
end ExpFamily
