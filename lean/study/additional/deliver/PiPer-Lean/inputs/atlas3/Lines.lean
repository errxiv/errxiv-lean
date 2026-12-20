import Attain
import Mathlib.Data.Fin.VecNotation
open Atlas Uniform Fibres
namespace Lines
noncomputable section
variable {n : ℕ} [NeZero n]
def remove (u : V n) : V n →+ V n where
  toFun x i := x i - u i * x 0
  map_zero' := by ext;simp
  map_add' := by intros;ext;simp;ring

def base (u : V n) (k : ℕ) (C μ : ℝ) (hc : 1 < C) (hm : 0 ≤ μ) : Model n (V n) where
  A := remove u
  G _ _ := 0
  k := k
  C := C
  μ := μ
  positive := hc
  nonneg := hm
  diag := by simp
  symm := by simp

variable (u : V n) (k : ℕ) (C μ : ℝ) (hc : 1 < C) (hm : 0 ≤ μ)
theorem continuousMap : Continuous (remove u) :=
  continuous_pi fun _ => (continuous_apply _).sub (continuous_const.mul (continuous_apply _))

theorem scale (t : ℝ) (x : V n) : remove u (t • x) = t • remove u x := by
  ext i
  change t*x i-u i*(t*x 0)=t*(x i-u i*x 0)
  ring

theorem gramGood : coherence (base u k C μ hc hm) := fun _ _ _ => by simpa [base] using hm

theorem kernel (x : V n) : remove u x = 0 ↔ ∀ i, x i = u i * x 0 := by
  rw [funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem inKer (e : u 0 = 1) : remove u u = 0 := (kernel u u).mpr (by simp [e])
theorem positive (x : V n) (h : remove u x = 0) (ne : x ≠ 0) : x 0 ≠ 0 := by
  intro z
  have b := (kernel u x).mp h
  apply ne
  ext i
  simpa [z] using b i
theorem suppKer (x : V n) (h : remove u x = 0) (ne : x ≠ 0) : Sparse.supp x = Sparse.supp u := by
  have m := positive u x h ne
  ext i
  rw [Sparse.mem,Sparse.mem,(kernel u x |>.mp h) i]
  simp [m]
theorem badRank (e : u 0 = 1) : ¬lower (base u k C 0 hc le_rfl) := by
  intro h
  have ne : u ≠ 0 := by intro z;rw [z] at e;simp at e
  have t := h u (inKer u e) ne
  norm_num [base] at t

theorem smallSet {s : Finset (Fin n)} (h : s.card ≤ 1) :
    ∃ j : Fin n, s ⊆ {j} := by
  obtain ⟨t,sub,_,one⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) h
    (by simpa using (show 1 ≤ n from NeZero.pos n))
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
  exact ⟨j,sub⟩

omit [NeZero n] in
theorem full (h : ∀ i, u i ≠ 0) : (Sparse.supp u).card = n := by
  have e : Sparse.supp u = Finset.univ := by ext i;simp [Sparse.mem,h]
  simp [e]

def rankOnly := base ![1,-1] 1 2 1 (by norm_num) (by norm_num)
theorem rankGood : lower rankOnly := by
  intro x hx ne
  have e := suppKer ![1,-1] x hx ne
  rw [e]
  norm_num [rankOnly,base,full ![1,-1] (by intro i;fin_cases i <;> norm_num)]
theorem rankCollision : ¬injective rankOnly := by
  intro h
  have a := (Atlas.kernel _).mp h ![1,-1] (inKer _ rfl)
    (by intro z;have b := congrFun z 0;norm_num at b)
  norm_num [rankOnly,base,full ![1,-1] (by intro i;fin_cases i <;> norm_num)] at a
theorem rankFails : ¬constrained rankOnly := by
  intro h
  have a := h {0} (by simp [rankOnly,base]) ![1,0]
    ⟨by intro i;fin_cases i <;> norm_num,by intro i;fin_cases i <;> simp⟩
    ![0,1] (by show remove _ _ = remove _ _;ext i;fin_cases i <;> norm_num [remove])
    (by intro i;fin_cases i <;> norm_num) (by intro e;have b := congrFun e 0;norm_num at b)
  norm_num [Positive.cost,Fin.sum_univ_succ] at a

def identifiable := base ![1,1,-3] 1 2 0 (by norm_num) le_rfl
theorem uniqueGood : injective identifiable := by
  apply (Atlas.kernel _).mpr
  intro x hx ne
  rw [suppKer ![1,1,-3] x hx ne]
  norm_num [identifiable,base,full ![1,1,-3] (by intro i;fin_cases i <;> norm_num)]
theorem uniqueFails : ¬constrained identifiable := by
  intro h
  have a := h {2} (by simp [identifiable,base]) ![0,0,3]
    ⟨by intro i;fin_cases i <;> norm_num,by intro i;fin_cases i <;> simp⟩
    ![1,1,0] (by show remove _ _ = remove _ _;ext i;fin_cases i <;> norm_num [remove])
    (by intro i;fin_cases i <;> norm_num) (by intro e;have b := congrFun e 0;norm_num at b)
  norm_num [Positive.cost,Fin.sum_univ_succ] at a
end
end Lines
