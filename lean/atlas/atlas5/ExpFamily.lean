import HardProjection
open Finset
namespace ExpFamily
abbrev Pt := ℕ × ℕ
def line (x : Pt) (j : ℕ) := (j+1,x.1*j+x.2)
def lines (m : ℕ) (x : Pt) := (range m).image (line x)
def hub (k : ℕ) := (range (2*k)).image fun j => ((0:ℕ),j)
def edge (k m : ℕ) (x : Pt) := hub k ∪ lines m x

theorem size (m : ℕ) (x : Pt) : (lines m x).card = m := by
  unfold lines
  rw [card_image_of_injOn,card_range]
  intro i _ j _ eq
  simpa [line] using congrArg Prod.fst eq

theorem degree (k m : ℕ) (x : Pt) : (edge k m x).card = 2*k+m := by
  have h : Disjoint (hub k) (lines m x) := by
    rw [disjoint_left]
    intro y u v
    obtain ⟨a,_,rfl⟩ := mem_image.mp u
    obtain ⟨b,_,eq⟩ := mem_image.mp v
    simp [line] at eq
  rw [edge,card_union_of_disjoint h,size,hub,card_image_of_injOn,card_range]
  intro a _ b _ eq
  exact congrArg Prod.snd eq

theorem two {x y : Pt} {i j : ℕ} (ne : x ≠ y)
    (p : x.1*i+x.2 = y.1*i+y.2) (q : x.1*j+x.2 = y.1*j+y.2) : i = j := by
  have t : ((x.1:ℤ) - y.1) * ((i:ℤ)-j) = 0 := by
    have p' := congrArg (fun z : ℕ => (z:ℤ)) p
    have q' := congrArg (fun z : ℕ => (z:ℤ)) q
    push_cast at p' q'
    linarith
  rcases mul_eq_zero.mp t with e|e
  · have a : x.1 = y.1 := Int.ofNat_inj.mp (sub_eq_zero.mp e)
    rw [a] at p
    exact False.elim (ne (Prod.ext a (Nat.add_left_cancel p)))
  · exact Int.ofNat_inj.mp (sub_eq_zero.mp e)

theorem once (m : ℕ) (x y : Pt) (ne : x ≠ y) :
    (lines m x ∩ lines m y).card ≤ 1 := by
  rw [card_le_one]
  rintro a ha b hb
  obtain ⟨ax,ay⟩ := mem_inter.mp ha
  obtain ⟨bx,by'⟩ := mem_inter.mp hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ax
  obtain ⟨j,_,rfl⟩ := mem_image.mp bx
  obtain ⟨l,_,e⟩ := mem_image.mp ay
  obtain ⟨r,_,f⟩ := mem_image.mp by'
  simp [line] at e f
  rw [e.1] at e
  rw [f.1] at f
  rw [two ne e.2.symm f.2.symm]

theorem overlaps (m : ℕ) (x : Pt) (s : Finset Pt) (ne : x ∉ s) :
    (lines m x ∩ s.biUnion (lines m)).card ≤ s.card := by
  have sub : lines m x ∩ s.biUnion (lines m) ⊆ s.biUnion (fun y => lines m x ∩ lines m y) := by
    intro a h
    obtain ⟨u,v⟩ := mem_inter.mp h
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp v
    exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨u,e⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum
    (fun y hy => once m x y (fun eq => ne (eq.symm ▸ hy)))).trans_eq (by simp)))

theorem many (k m : ℕ) (s : Finset Pt) (h : s.card ≤ k) :
    m*s.card ≤ (s.biUnion (lines m)).card + k*s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s ne ih =>
    rw [card_insert_of_not_mem ne] at h
    rw [card_insert_of_not_mem ne,biUnion_insert]
    have u := card_union_add_card_inter (lines m x) (s.biUnion (lines m))
    rw [size] at u
    linarith [ih (by omega),overlaps m x s ne]

theorem expand (k m : ℕ) (s : Finset Pt) (h : s.card ≤ k) :
    (2*k+m)*s.card ≤ (s.biUnion (edge k m)).card + 3*k*s.card := by
  have sub : s.biUnion (lines m) ⊆ s.biUnion (edge k m) := by
    intro a u
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨x,hx,mem_union_right _ e⟩
  linarith [many k m s h,card_le_card sub]
end ExpFamily
