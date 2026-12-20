import JointSupport
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Notation
open JointSupport Finset Sparse
namespace RankInstance
noncomputable section
abbrev X := Fin 5 → ℝ
abbrev Y := Fin 4 → ℝ
def A : X →ₗ[ℝ] Y where
  toFun x := ![x 0 + x 4, x 1 + x 4, x 2 + x 4, x 3 + x 4]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_add]

def spark (d : ℕ) :=
  (∃ x : X, A x = 0 ∧ x ≠ 0 ∧ (supp x).card = d) ∧
    ∀ x : X, A x = 0 → x ≠ 0 → d ≤ (supp x).card

theorem full : spark 5 := by
  let h : X := ![-1,-1,-1,-1,1]
  constructor
  · have e : supp h = univ := by ext i;rw [Sparse.mem];fin_cases i <;> simp [h]
    refine ⟨h,?_,?_,by simp [e]⟩
    · ext i;fin_cases i <;> change (-1:ℝ) + 1 = 0 <;> norm_num
    · intro z
      simpa [h] using congrFun z 4
  · intro x eq nz
    have a := congrFun eq 0
    have b := congrFun eq 1
    have c := congrFun eq 2
    have d := congrFun eq 3
    change x 0 + x 4 = 0 at a
    change x 1 + x 4 = 0 at b
    change x 2 + x 4 = 0 at c
    change x 3 + x 4 = 0 at d
    have t : x 4 ≠ 0 := by
      intro z
      apply nz
      ext i;fin_cases i <;> simp <;> linarith
    have e : supp x = univ := by
      ext i
      rw [Sparse.mem,iff_true_intro (mem_univ i),iff_true]
      intro z;apply t;fin_cases i <;> simp at z <;> linarith
    simp [e]

def good : Fin 2 → X := ![![1,2,3,0,0],![1,3,2,0,0]]
def bad : Fin 2 → X := ![![1,1,2,0,0],![1,1,3,0,0]]
def other : Fin 2 → X := ![![0,0,1,-1,1],![0,0,2,-1,1]]
def rank (x : Fin 2 → X) := Module.finrank ℝ (data x)
theorem row_iff (x : Fin 2 → X) (i : Fin 5) : i ∈ row x ↔ x 0 i ≠ 0 ∨ x 1 i ≠ 0 := by
  classical
  simp [row,Fin.exists_fin_two]

theorem rows : row good = {0,1,2} ∧ row bad = {0,1,2} ∧ row other = {2,3,4} := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> rw [row_iff] <;> fin_cases i <;> norm_num [good,bad,other] <;> decide

theorem ranked : rank good = 2 ∧ rank bad = 2 ∧ rank other = 2 := by
  have rule (x : Fin 2 → X) (h : LinearIndependent ℝ x) : rank x = 2 :=
    finrank_span_eq_card h
  refine ⟨rule _ ?_,rule _ ?_,rule _ ?_⟩ <;> rw [Fintype.linearIndependent_iff] <;>
    intro c eq i <;> rw [Fin.sum_univ_two] at eq
  · have u := congrFun eq 0
    have v := congrFun eq 1
    simp [good] at u v
    fin_cases i <;> simp <;> linarith
  · have u := congrFun eq 0
    have v := congrFun eq 2
    simp [bad] at u v
    fin_cases i <;> simp <;> linarith
  · have u := congrFun eq 2
    have v := congrFun eq 4
    simp [other] at u v
    fin_cases i <;> simp <;> linarith

theorem bound (u : Fin 2 → X) (small : (row u).card ≤ 3) (j : Fin 2)
    (h : A (u j) = A (good j)) : u j = good j := by
  have a : u j 0 + u j 4 = good j 0 + good j 4 := congrFun h 0
  have b : u j 1 + u j 4 = good j 1 + good j 4 := congrFun h 1
  have c : u j 2 + u j 4 = good j 2 + good j 4 := congrFun h 2
  have d : u j 3 + u j 4 = good j 3 + good j 4 := congrFun h 3
  have z : good j 4 = 0 := by fin_cases j <;> rfl
  have t : good j 3 = 0 := by fin_cases j <;> rfl
  by_cases e : u j 4 = 0
  · ext i;fin_cases i <;> first | exact e.trans z.symm | simp at *; linarith
  have mem' (i : Fin 5) (ne : u j i ≠ 0) : i ∈ row u := by
    rw [row_iff]
    fin_cases j
    · exact Or.inl ne
    · exact Or.inr ne
  have m := mem' 4 e
  have n := mem' 3 (by intro p;apply e;linarith)
  have force (i l : Fin 5) (q : ({i,l,3,4} : Finset (Fin 5)).card = 4)
      (x : u j i ≠ 0) (y : u j l ≠ 0) : False := by
    have r : ({i,l,3,4} : Finset (Fin 5)) ⊆ row u := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact mem' _ x
      · exact mem' _ y
      · exact n
      · exact m
    have w := card_le_card r
    omega
  have pair (i l : Fin 5) (ne : good j i ≠ good j l)
      (a' : u j i + u j 4 = good j i + good j 4)
      (b' : u j l + u j 4 = good j l + good j 4) (p : u j i = 0) :
      u j l ≠ 0 := by
    intro q;apply ne;linarith
  have r : good j 0 ≠ good j 1 := by fin_cases j <;> norm_num [good]
  have s : good j 0 ≠ good j 2 := by
    fin_cases j
    · change (1:ℝ) ≠ 3; norm_num
    · change (1:ℝ) ≠ 2; norm_num
  have w : good j 1 ≠ good j 2 := by
    fin_cases j
    · change (2:ℝ) ≠ 3; norm_num
    · change (3:ℝ) ≠ 2; norm_num
  exfalso
  by_cases x : u j 0 = 0
  · exact force 1 2 (by decide) (pair 0 1 r a b x) (pair 0 2 s a c x)
  by_cases y : u j 1 = 0
  · exact force 0 2 (by decide) x (pair 1 2 w b c y)
  exact force 0 1 (by decide) x y

theorem one : unique A 3 (A ∘ good) := by
  refine ⟨good,⟨by rw [rows.1];decide,fun _ => rfl⟩,?_⟩
  exact fun u h => funext (fun j => bound u h.1 j (h.2 j))

theorem two : ¬ unique A 3 (A ∘ bad) := by
  rintro ⟨x,_,u⟩
  have h : solves A 3 (A ∘ bad) bad := ⟨by rw [rows.2.1];decide,fun _ => rfl⟩
  have k : solves A 3 (A ∘ bad) other := by
    refine ⟨by rw [rows.2.2];decide,?_⟩
    intro j;ext i
    fin_cases j <;> fin_cases i
    · change (0:ℝ)+1=1+0;norm_num
    · change (0:ℝ)+1=1+0;norm_num
    · change (1:ℝ)+1=2+0;norm_num
    · change (-1:ℝ)+1=0+0;norm_num
    · change (0:ℝ)+1=1+0;norm_num
    · change (0:ℝ)+1=1+0;norm_num
    · change (2:ℝ)+1=3+0;norm_num
    · change (-1:ℝ)+1=0+0;norm_num
  have e := congrArg row ((u bad h).trans (u other k).symm)
  rw [rows.2.1,rows.2.2] at e
  exact (by decide : ({0,1,2} : Finset (Fin 5)) ≠ {2,3,4}) e

theorem boundary : spark 5 ∧ unique A 3 (A ∘ good) ∧ ¬ unique A 3 (A ∘ bad) ∧
    row good = row bad ∧ rank good = rank bad ∧
    2*(row good).card = 5-1+rank good := by
  exact ⟨full,one,two,rows.1.trans rows.2.1.symm,ranked.1.trans ranked.2.1.symm,
    by rw [rows.1,ranked.1];decide⟩

end
end RankInstance
