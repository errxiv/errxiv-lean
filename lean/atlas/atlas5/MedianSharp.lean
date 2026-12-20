import MedianRate
open Finset RangeCert
namespace MedianBound
noncomputable section
variable (s k : ℕ)
theorem attain (S : Finset (Fin (2*s+1))) (n : S.card = s+1) (x : X s)
    (h : ∀ i ∈ S, x i = 1) : opt s x (slide x 1) := by
  rw [necessaryBest]
  intro t
  by_cases e : 1 = t
  · rw [e]
  have l : Sᶜ.card < S.card := by rw [card_compl,n,Fintype.card_fin];omega
  exact (majority S l x 1 t _ (abs_pos.mpr (sub_ne_zero.mpr e)) le_rfl
    (fun i hi => by simp [h i hi])).le

theorem sharp (hk : k ≤ s) (B : ℝ) (h : binary s k B) : limit s k B := by
  obtain ⟨S,_,n⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (2*s+1))))
    (show s+1 ≤ _ by simp;omega)
  obtain ⟨K,sub,c⟩ := exists_subset_card_eq (s:=S) (show k ≤ S.card by omega)
  let x : X s := fun i => if i ∈ S then 1 else 0
  have o := attain s S n x (fun i hi => if_pos hi)
  have t := h S K n sub c x (fun _ => rfl) _ o
  have a : cost x Kᶜ = (s:ℝ)+1-k := by
    have u : S \ K = Kᶜ ∩ S := by ext;simp [and_comm]
    have v : (S \ K).card + K.card = s+1 := (card_sdiff_add_card_eq_card sub).trans n
    have eq : ((S \ K).card:ℝ) = s+1-(k:ℝ) := by
      rw [eq_sub_iff_add_eq];rw [c] at v;exact_mod_cast v
    rw [← eq,u]
    unfold cost x
    simp [abs_ite,← sum_filter]
  rw [error,a,abs_one,mul_one] at t
  exact t

def nullBound (C : ℝ) := ∀ w : X s, measure s w = 0 →
    ∀ K : Finset (Fin (2*s+1)), K.card = k → C*cost w K ≤ cost w Kᶜ
theorem gap (hk : k ≤ s) (C : ℝ) : nullBound s k C ↔ C*k ≤ 2*(s:ℝ)+1-k := by
  have sz (K : Finset (Fin (2*s+1))) (z : K.card = k) : (Kᶜ.card:ℝ) = 2*(s:ℝ)+1-k := by
    rw [eq_sub_iff_add_eq]
    have a : Kᶜ.card + k = 2*s+1 := by rw [card_compl,z,Fintype.card_fin];omega
    exact_mod_cast a
  constructor
  · intro h
    obtain ⟨K,_,c⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (2*s+1))))
      (show k ≤ _ by simp;omega)
    have q := h (fun _ => 1) (by ext; simp [measure]) K c
    simpa [cost,sz K c,c] using q
  · intro h w p K c
    obtain ⟨u,rfl⟩ := fibre s 0 w (by simpa using p)
    have t := mul_le_mul_of_nonneg_right h (abs_nonneg u)
    simpa [cost,slide,c,sz K c,mul_assoc] using t
end
end MedianBound
