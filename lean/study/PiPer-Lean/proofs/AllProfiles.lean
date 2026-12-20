import GridFirst
import GridSecond
import GridThird
namespace PaperLab.Grid
open Sparse CompleteEight JointLocal JointLocal.Atom
noncomputable section

def codes : List ℕ := [0, 2, 4, 6, 7, 8, 10, 15, 16, 18, 20, 22, 23, 24, 26, 31, 48, 50, 52, 54, 55, 56, 58, 63, 82, 87, 90, 95, 114, 119, 122, 127, 247, 255]
def pack (u w i d g a b v : Bool) : Test
  | .globalU => u
  | .globalL => w
  | .inject => i
  | .shortest => d
  | .gram => g
  | .approx => a
  | .localL => b
  | .localU => v

def valid (t : Test) : Bool :=
  (!t globalU || (t globalL && t inject && t localU)) &&
  (!t globalL || (t shortest && t localL)) &&
  (!t inject || t shortest) &&
  (!t localU || (t approx && t localL)) &&
  (!t gram || !t approx || t localU) &&
  (!t globalL || !t approx || t localU)

theorem validLaw (t : Test) : valid t = true ↔ Law (yes t) := by
  have rule (x y : Bool) : ((!x || y) = true) ↔ (x = true → y = true) := by
    cases x <;> simp
  simp only [valid,Law,yes,Bool.and_eq_true,Bool.or_assoc,rule,and_assoc]

def code (t : Test) : ℕ :=
  128*(t globalU).toNat + 64*(t globalL).toNat + 32*(t inject).toNat + 16*(t shortest).toNat +
  8*(t gram).toNat + 4*(t approx).toNat + 2*(t localL).toNat + (t localU).toNat
def consistent (t : Test) : Bool :=
    bits.all fun j => input (code t) j == t j

set_option maxHeartbeats 2400000 in
theorem catalogue : ∀ u w i d g a b v : Bool,
    let t := pack u w i d g a b v
    valid t = true → (code t ∈ codes ∧ consistent t = true) := by decide +kernel

theorem compress (t : Test) (ok : Law (yes t)) : code t ∈ codes ∧ input (code t) = t := by
  have r : pack (t globalU) (t globalL) (t inject) (t shortest) (t gram) (t approx) (t localL) (t localU) = t := by
    funext j;cases j <;> rfl
  have f := catalogue (t globalU) (t globalL) (t inject) (t shortest) (t gram) (t approx) (t localL) (t localU)
  dsimp only at f
  rw [r] at f
  obtain ⟨m,e⟩ := f ((validLaw _).mpr ok)
  refine ⟨m,?_⟩
  funext j
  have m' : j ∈ bits := by cases j <;> decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp e) j m')

theorem atIndex (v : Atom → Prop) (a : Law v) : ∃ n ∈ codes, yes (input n) = v := by
  classical
  let t : Test := fun j => decide (v j)
  have e : yes t = v := by funext j;simp [yes,t]
  obtain ⟨m,r⟩ := compress t (by rwa [e])
  exact ⟨_,m,by rwa [r]⟩

theorem enumerate : codes.length = 34 ∧ codes.Nodup ∧ ∀ n ∈ codes, code (input n) = n := by
  refine ⟨by decide,by decide,?_⟩
  intro n m
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def concrete (v : Atom → Prop) := ∃ (u b c d s : ℝ) (k : ℕ) (x : X),
  s ≠ 0 ∧ (k = 1 ∨ k = 2) ∧ (x = one ∨ x = two) ∧ (supp x).card ≤ k ∧
  holds (read u b c d s) k x = v

theorem asExample {u b c d s : ℝ} {k n : ℕ} {x : X} (pr : profile (read u b c d s) k x n)
    (nz : s ≠ 0) (level : k = 1 ∨ k = 2) (sig : x = one ∨ x = two) : concrete (yes (input n)) :=
  ⟨_,_,_,_,_,_,_,nz,level,sig,pr.1,funext fun j => propext (pr.2 j)⟩

theorem witness (n : ℕ) (m : n ∈ codes) : concrete (yes (input n)) := by
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact asExample row0 (by norm_num) (by decide) (by simp)
  · exact asExample row2 (by norm_num) (by decide) (by simp)
  · exact asExample row4 (by norm_num) (by decide) (by simp)
  · exact asExample row6 (by norm_num) (by decide) (by simp)
  · exact asExample row7 (by norm_num) (by decide) (by simp)
  · exact asExample row8 (by norm_num) (by decide) (by simp)
  · exact asExample row10 (by norm_num) (by decide) (by simp)
  · exact asExample row15 (by norm_num) (by decide) (by simp)
  · exact asExample row16 (by norm_num) (by decide) (by simp)
  · exact asExample row18 (by norm_num) (by decide) (by simp)
  · exact asExample row20 (by norm_num) (by decide) (by simp)
  · exact asExample row22 (by norm_num) (by decide) (by simp)
  · exact asExample row23 (by norm_num) (by decide) (by simp)
  · exact asExample row24 (by norm_num) (by decide) (by simp)
  · exact asExample row26 (by norm_num) (by decide) (by simp)
  · exact asExample row31 (by norm_num) (by decide) (by simp)
  · exact asExample row48 (by norm_num) (by decide) (by simp)
  · exact asExample row50 (by norm_num) (by decide) (by simp)
  · exact asExample row52 (by norm_num) (by decide) (by simp)
  · exact asExample row54 (by norm_num) (by decide) (by simp)
  · exact asExample row55 (by norm_num) (by decide) (by simp)
  · exact asExample row56 (by norm_num) (by decide) (by simp)
  · exact asExample row58 (by norm_num) (by decide) (by simp)
  · exact asExample row63 (by norm_num) (by decide) (by simp)
  · exact asExample row82 (by norm_num) (by decide) (by simp)
  · exact asExample row87 (by norm_num) (by decide) (by simp)
  · exact asExample row90 (by norm_num) (by decide) (by simp)
  · exact asExample row95 (by norm_num) (by decide) (by simp)
  · exact asExample row114 (by norm_num) (by decide) (by simp)
  · exact asExample row119 (by norm_num) (by decide) (by simp)
  · exact asExample row122 (by norm_num) (by decide) (by simp)
  · exact asExample row127 (by norm_num) (by decide) (by simp)
  · exact asExample row247 (by norm_num) (by decide) (by simp)
  · exact asExample row255 (by norm_num) (by decide) (by simp)

theorem fullRealization (v : Atom → Prop) : Law v ↔ concrete v := by
  constructor
  · intro a
    obtain ⟨n,h,rfl⟩ := atIndex v a
    exact witness n h
  · rintro ⟨u,b,c,d,s,k,x,_,_,_,size,rfl⟩
    exact sound _ _ _ size

def everywhere (P : (Atom → Prop) → Prop) :=
    ∀ (I F : Type) [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ),
      (supp x).card ≤ k → P (holds A k x)

theorem decideAll (P : (Atom → Prop) → Prop) :
    everywhere P ↔ ∀ n ∈ codes, P (yes (input n)) := by
  constructor
  · intro ok n m
    obtain ⟨u,b,c,d,s,k,x,_,_,_,hx,idn⟩ := witness n m
    rw [← idn]
    exact ok _ _ _ k x hx
  · intro ok I F _ _ _ _ A k x hx
    obtain ⟨n,m,e⟩ := atIndex _ (sound A k x hx)
    rw [← e]
    exact ok n m

end
end PaperLab.Grid
