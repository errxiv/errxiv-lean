import DegreeLog
open Finset
namespace Biregular
def col (i : ℕ) : Finset ℕ :=
  {i%8,8+i/8,16+(i%8+i/8)%8}

theorem regular : DegreeLog.regular 59 24 3 col := by
  intro i hi
  have p := mem_range.mp hi
  constructor
  · intro a ha
    simp [col] at ha
    rw [mem_range]
    omega
  · have h : i%8 ∉ ({8+i/8,16+(i%8+i/8)%8} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]; omega
    have g : 8+i/8 ∉ ({16+(i%8+i/8)%8} : Finset ℕ) := by
      rw [mem_singleton]; omega
    rw [col,card_insert_of_not_mem h,card_insert_of_not_mem g,card_singleton]

theorem collision (i j : ℕ) (hi : i ∈ range 59) (hj : j ∈ range 59) (ne : i ≠ j) :
    (col i ∩ col j).card ≤ 1 := by
  rw [mem_range] at hi hj
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_inter,col,mem_insert,mem_singleton] at ha hb
  omega

theorem expansion (s : Finset ℕ) (sub : s ⊆ range 59) (p : 0 < s.card) (k : s.card ≤ 2) :
    4*3*s.card < 5*(s.biUnion col).card := by
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    have hi := sub (mem_singleton_self i)
    simp [(regular i hi).2]
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp h
    have hi := sub (mem_insert_self i {j})
    have hj := sub (mem_insert_of_mem (mem_singleton_self j))
    have t := card_union_add_card_inter (col i) (col j)
    rw [(regular i hi).2,(regular j hj).2] at t
    rw [h,biUnion_insert]
    simp only [singleton_biUnion]
    have := collision i j hi hj ne
    omega

def right (n m D : ℕ) (f : ℕ → Finset ℕ) :=
  ∀ j ∈ range m, ((range n).filter fun i => j ∈ f i).card = D

theorem edges {n m d D : ℕ} {f : ℕ → Finset ℕ}
    (l : DegreeLog.regular n m d f) (r : right n m D f) :
    n*d = m*D := by
  calc
    n*d = ∑ i ∈ range n, ∑ j ∈ range m, if j ∈ f i then 1 else 0 := by
      have eq (i) (hi : i ∈ range n) : (range m).filter (fun j => j ∈ f i) = f i := by
        ext j
        exact mem_filter.trans (and_iff_right_of_imp (fun h => (l i hi).1 h))
      symm
      calc
        _ = ∑ _i ∈ range n, d := by
          apply sum_congr rfl
          intro i hi
          rw [← sum_filter,eq i hi]
          simp [(l i hi).2]
        _ = _ := by simp
    _ = ∑ _j ∈ range m, D := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      simp [r j hj]
    _ = _ := by simp

theorem impossible {m d D : ℕ} {f : ℕ → Finset ℕ}
    (pos : 0 < d) (bound : d ≤ 2*3)
    (rounding : D = 59*3/24 ∨ D = (59*3+23)/24)
    (l : DegreeLog.regular 59 m d f) (r : right 59 m D f) : False := by
  have e := edges l r
  rcases rounding with rfl|rfl <;> omega
end Biregular
