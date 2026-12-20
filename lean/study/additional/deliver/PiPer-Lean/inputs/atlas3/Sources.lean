import Extend

namespace Sources
open Atlas Uniform
variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)

theorem smallRoom : small p → room p := by
  intro s
  unfold room
  unfold small at s
  by_cases m : p.μ = 0
  · simp [m]
  by_cases k : p.k = 0
  · simp [k]
    linarith [p.nonneg]
  have hk : (0:ℝ) < p.k := by exact_mod_cast Nat.pos_of_ne_zero k
  have pos : 0 < (p.C - 1) * p.k * p.μ :=
    mul_pos (mul_pos (sub_pos.mpr p.positive) hk) (lt_of_le_of_ne p.nonneg (Ne.symm m))
  linarith

theorem consequence (h : strong p) (pr : Positive.preserves p.A) : determined p :=
  (posUnique p pr).mp (restrict p (positiveTarget p ((recovery p).mpr (stableGap p h))))

abbrev V := Fin 4 → ℝ
noncomputable section
def line (u : V) : V →+ V where
  toFun x i := x i - u i * x 0
  map_zero' := by ext; simp
  map_add' := by intros;ext;simp;ring

theorem ker (u x : V) : line u x = 0 ↔ ∀ i, x i = u i * x 0 := by
  rw [funext_iff]
  exact forall_congr' fun i => sub_eq_zero

def signVec (mixed : Bool) : V := fun i => if mixed && 2 ≤ i.val then -1 else 1
def frame (b : Bool) (c : ℝ) (hc : 1<c) : Model 4 V where
  A := line (signVec b)
  G i j := if i=j then 0 else -(signVec b i * signVec b j)/3
  k := 1
  C := c
  μ := 1/3
  positive := hc
  nonneg := by norm_num
  diag := by simp
  symm i j := by simp only [eq_comm (a:=i) (b:=j),mul_comm (signVec b i) (signVec b j)]

variable (b : Bool) (c : ℝ) (hc : 1<c)
theorem frameMu : coherence (frame b c hc) := by
  intro i j ne
  change |if i=j then 0 else -(signVec b i * signVec b j)/3| ≤ (1:ℝ)/3
  rw [if_neg ne]
  unfold signVec
  split_ifs <;> norm_num <;> exact (abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)).le

theorem frameKer : compatible (frame b c hc) := by
  intro x h i
  have hx := (ker (signVec b) x).mp h
  have sq (j : Fin 4) : signVec b j * signVec b j = 1 := by
    unfold signVec
    split <;> norm_num
  have term (j : Fin 4) : (frame b c hc).G i j * x j = if i=j then 0 else -x i/3 := by
    by_cases e : i=j
    · rw [if_pos e,← e,(frame b c hc).diag,zero_mul]
    · simp only [frame,if_neg e,hx j,hx i]
      calc
        _ = -(signVec b i*x 0)/3 * (signVec b j*signVec b j) := by ring
        _ = _ := by rw [sq,mul_one]
  simp_rw [term]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have e : (∑ j ∈ Finset.univ.erase i, if i=j then 0 else -x i/3) =
      ∑ _j ∈ Finset.univ.erase i, -x i/3 := by
    exact Finset.sum_congr rfl fun j hj => if_neg (Ne.symm (Finset.mem_erase.mp hj).1)
  rw [e,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin]
  norm_num
  ring

theorem preservesMixed : Positive.preserves (line (signVec true)) := by
  intro x h
  have eq := (ker _ _).mp h
  rw [Finset.sum_congr rfl (fun i _ => eq i),← Finset.sum_mul]
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_two,signVec]

def baseFrame (b : Bool) := frame b 3 (by norm_num)
theorem baseSmall : small (baseFrame b) := by norm_num [small,baseFrame,frame]
theorem baseStrong : strong (baseFrame b) :=
  gramStable _ (frameKer b _ _) (baseSmall b) (frameMu b _ _)
theorem baseDet : determined (baseFrame true) :=
  consequence _ (baseStrong true) preservesMixed

def noMu : Model 4 V where
  A := AddMonoidHom.id V
  k := 1
  C := 3
  μ := 0
  G i j := if i=j then 0 else 1
  positive := by norm_num
  nonneg := le_rfl
  diag := by simp
  symm i j := by simp [eq_comm]

theorem indispensableMu : compatible noMu ∧ small noMu ∧ room noMu ∧
    Positive.preserves noMu.A ∧ lower noMu ∧ strong noMu ∧ determined noMu ∧ ¬ coherence noMu := by
  have s : strong noMu := by
    intro S _ x e
    change x = 0 at e
    simp [e,M]
  have pr : Positive.preserves noMu.A := by
    intro x h
    change x = 0 at h
    simp [h]
  refine ⟨?_,?_,?_,pr,?_,s,consequence noMu s pr,?_⟩
  · intro x h i
    change x = 0 at h
    simp [h]
  · simp [small,noMu]
  · simp [room,noMu]
  · intro x h hn
    exact (hn h).elim
  · intro h
    have e := h 0 1 (by decide)
    norm_num [noMu] at e

def noLower : Model 4 V :=
  {baseFrame true with G := fun _ _ => 0, μ := 0, nonneg := le_rfl,
                       diag := fun _ => rfl, symm := fun _ _ => rfl}

theorem indispensableLower : coherence noLower ∧ strong noLower ∧ determined noLower ∧
    Positive.preserves noLower.A ∧ small noLower ∧ ¬ lower noLower := by
  refine ⟨fun _ _ _ => (abs_zero).le,baseStrong true,baseDet,preservesMixed,?_,?_⟩
  · simp [small,noLower]
  · intro h
    have e := h (signVec true) ((ker _ _).mpr (fun i => by norm_num [signVec]))
      (fun eq => by have v := congrFun eq 0; norm_num [signVec] at v)
    norm_num [noLower] at e

def noStrong := frame true 4 (by norm_num)

theorem indispensableStrong : compatible noStrong ∧ room noStrong ∧
    Positive.preserves noStrong.A ∧ coherence noStrong ∧ lower noStrong ∧ determined noStrong ∧
    ¬ strong noStrong := by
  have k : compatible noStrong := frameKer true _ _
  have m : coherence noStrong := frameMu true _ _
  refine ⟨k,?_,preservesMixed,m,gramLower _ k m,baseDet,?_⟩
  · norm_num [room,noStrong,frame]
  · intro s
    have t := (ratio _).mp s {0} (by simp [noStrong,frame]) (signVec true)
      ((ker _ _).mpr (fun i => by norm_num [signVec]))
    norm_num [M,Fin.sum_univ_succ,Fin.sum_univ_two,noStrong,frame,signVec] at t

theorem indispensableDet : compatible (baseFrame false) ∧ small (baseFrame false) ∧
    room (baseFrame false) ∧ coherence (baseFrame false) ∧ lower (baseFrame false) ∧
    strong (baseFrame false) ∧ ¬ determined (baseFrame false) := by
  have k : compatible (baseFrame false) := frameKer false _ _
  have m : coherence (baseFrame false) := frameMu false _ _
  refine ⟨k,baseSmall false,smallRoom _ (baseSmall false),m,gramLower _ k m,baseStrong false,?_⟩
  intro d
  have f := (escaping _).mp ((outside _).mp d) ∅ (by simp) (signVec false)
    ((ker _ _).mpr (fun i => by norm_num [signVec])) (fun i _ => by norm_num [signVec])
  have e := congrFun f 0
  norm_num [signVec] at e
end
end Sources
