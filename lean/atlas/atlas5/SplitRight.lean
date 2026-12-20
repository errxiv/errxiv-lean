import Biregular
open Finset
namespace SplitRight
noncomputable section
variable (n : ℕ) (f : ℕ → Finset ℕ) (D : ℕ)
def near (j : ℕ) := (range n).filter (fun i => j ∈ f i)
def idx (j i : ℕ) : ℕ :=
  if h : i ∈ near n f j then ((near n f j).equivFin ⟨i,h⟩).val else 0
def piece (i j : ℕ) := (j,idx n f j i / D)
def split (i : ℕ) := (f i).image (piece n f D i)
def slots (m : ℕ) :=
  (range m).biUnion fun j => (range ((near n f j).card / D + 1)).image (Prod.mk j)

theorem left (i : ℕ) : (split n f D i).card = (f i).card := by
  apply card_image_of_injOn
  intro a _ b _ eq
  exact congrArg Prod.fst eq

theorem preserve (s : Finset ℕ) :
    (s.biUnion f).card ≤ (s.biUnion (split n f D)).card := by
  apply card_le_card_of_surjOn Prod.fst
  intro j hj
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hj
  exact ⟨piece n f D i j,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ h⟩,rfl⟩

theorem member {m d : ℕ} (h : DegreeLog.regular n m d f) (i : ℕ) (hi : i ∈ range n) :
    split n f D i ⊆ slots n f D m := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have u : i ∈ near n f j := mem_filter.mpr ⟨hi,hj⟩
  have e : idx n f j i < (near n f j).card := by
    rw [idx,dif_pos u]
    exact Fin.isLt _
  exact mem_biUnion.mpr ⟨j,(h i hi).1 hj,mem_image.mpr
    ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right e.le)),rfl⟩⟩

theorem right (pos : 0 < D) (x : ℕ × ℕ) :
    ((range n).filter fun i => x ∈ split n f D i).card ≤ D := by
  let s := (range n).filter fun i => x ∈ split n f D i
  have key (i : ℕ) (hi : i ∈ s) : i ∈ near n f x.1 ∧ idx n f x.1 i / D = x.2 := by
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp v
    exact ⟨mem_filter.mpr ⟨u,hj⟩,rfl⟩
  change s.card ≤ D
  rw [← card_range D]
  apply card_le_card_of_injOn (fun i => idx n f x.1 i % D) (fun _ _ => mem_range.mpr (Nat.mod_lt _ pos))
  intro i hi j hj e
  obtain ⟨a,b⟩ := key i hi
  obtain ⟨c,d⟩ := key j hj
  have eq : idx n f x.1 i = idx n f x.1 j := by
    have t := Nat.div_add_mod (idx n f x.1 i) D
    dsimp only at e
    rw [b,e,← d,Nat.div_add_mod] at t
    exact t.symm
  rw [idx,dif_pos a,idx,dif_pos c] at eq
  exact congrArg Subtype.val ((near n f x.1).equivFin.injective (Fin.ext eq))

theorem total {m d : ℕ} (h : DegreeLog.regular n m d f) :
    (∑ j ∈ range m,(near n f j).card) = n*d := by
  calc
    _ = ∑ j ∈ range m, ∑ i ∈ range n, if j ∈ f i then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp [near]
    _ = ∑ _i ∈ range n, d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have eq : (range m).filter (fun j => j ∈ f i) = f i := by
        ext j
        exact mem_filter.trans (and_iff_right_of_imp (fun u => (h i hi).1 u))
      rw [← sum_filter,eq]
      simp [(h i hi).2]
    _ = _ := by simp

theorem budget {m d : ℕ} (h : DegreeLog.regular n m d f) (pos : 0 < D) (avg : n*d ≤ m*D) :
    (slots n f D m).card ≤ 2*m := by
  have le : (∑ j ∈ range m, (near n f j).card / D) ≤ m := by
    apply le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    exact (sum_le_sum (fun j _ => Nat.div_mul_le_self (near n f j).card D)).trans
      ((total n f h).trans_le avg)
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ j ∈ range m, ((near n f j).card / D + 1) := by
      apply sum_le_sum
      intro j _
      exact card_image_le.trans (card_range _).le
    _ ≤ _ := by rw [sum_add_distrib]; simp; omega
end
end SplitRight
