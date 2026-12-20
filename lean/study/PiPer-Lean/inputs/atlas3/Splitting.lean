import Hilbert
open scoped RealInnerProductSpace
namespace Split
open RealSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- A and B include the common step size. Their resolvents are total single-valued maps.
We do not assume that a solution exists or choose an initial fixed point. -/
structure Data (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : H → H → Prop
  B : H → H → Prop
  P : H → H
  Q : H → H
  ap : ∀ x u, A x u ↔ P (x+u) = x
  bq : ∀ x u, B x u ↔ Q (x+u) = x
  am : ∀ x u y v, A x u → A y v → 0 ≤ ⟪x-y,u-v⟫
  bm : ∀ x u y v, B x u → B y v → 0 ≤ ⟪x-y,u-v⟫
variable (d : Data H)
def refl (P : H → H) (x : H) := P x + P x - x
def update (s r : H) := d.P (r+r-s) + s - r
def dr (s : H) := update d s (d.Q s)
def compose (s : H) := refl d.P (refl d.Q s)
def solved (r : H) := ∃ v, d.A r (-v) ∧ d.B r v
def balanced (s : H) := d.A (d.Q s) (d.Q s-s) ∧ d.B (d.Q s) (s-d.Q s)
def matchJ (s : H) := d.P (refl d.Q s) = d.Q s
def fixD (s : H) := dr d s = s
def fixR (s : H) := compose d s = s
def fixPair (s : H) := ∃ r, update d s r = s ∧ d.Q (update d s r) = r
def solvable := ∃ r, solved d r
def hasD := ∃ s, fixD d s
def hasR := ∃ s, fixR d s
def hasPair := ∃ s, fixPair d s
def shadow (x : H) := ∃ s, fixD d s ∧ d.Q s = x
def lifted (x : H) := ∃ v, d.P (x-v) = x ∧ d.Q (x+v) = x
theorem matchRule (s : H) : fixD d s ↔ matchJ d s := by
  unfold fixD dr update matchJ refl
  constructor
  · intro e
    rw [sub_eq_iff_eq_add] at e
    rw [add_comm s] at e
    exact add_right_cancel e
  · intro e;rw [e,add_comm,add_sub_cancel_right]
theorem balance (s : H) : matchJ d s ↔ balanced d s := by
  unfold matchJ balanced refl
  rw [d.ap,d.bq,add_sub_cancel,add_sub_assoc, and_iff_left rfl]
theorem twice (s : H) : dr d s + dr d s = s + compose d s := by
  unfold dr update compose refl
  abel
theorem reflected (s : H) : fixD d s ↔ fixR d s := by
  have e := twice d s
  unfold fixD fixR
  constructor
  · intro h
    rw [h] at e
    exact (add_left_cancel e).symm
  · intro h
    rw [h] at e
    apply (smul_right_injective H (by norm_num : (2:ℝ) ≠ 0))
    simpa only [two_smul ℝ] using e
theorem pair (s : H) : fixD d s ↔ fixPair d s := by
  constructor
  · intro e
    exact ⟨d.Q s,e,congrArg d.Q e⟩
  · rintro ⟨r,e,h⟩
    rw [e] at h
    unfold fixD dr
    rw [h,e]
theorem inclusion (x : H) : solved d x ↔ lifted d x := by
  simp only [solved,lifted,d.ap,d.bq,sub_eq_add_neg]
theorem recover (x : H) : solved d x ↔ shadow d x := by
  constructor
  · intro h
    obtain ⟨v,a,b⟩ := (inclusion d x).mp h
    refine ⟨x+v,(matchRule d _).mpr ?_,b⟩
    unfold matchJ refl
    rw [b,show x+x-(x+v) = x-v by abel,a]
  · rintro ⟨s,e,rfl⟩
    obtain ⟨a,b⟩ := (balance d s).mp ((matchRule d _).mp e)
    exact ⟨s-d.Q s,by rw [neg_sub];exact a,b⟩
theorem existence : solvable d ↔ hasD d := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨s,e,_⟩ := (recover d x).mp h
    exact ⟨s,e⟩
  · rintro ⟨s,e⟩
    exact ⟨d.Q s,(recover d _).mpr ⟨s,e,rfl⟩⟩
theorem existsReflection : hasD d ↔ hasR d := exists_congr (reflected d)
theorem existsPair : hasD d ↔ hasPair d := exists_congr (pair d)
theorem ofMonotone (A : H → H → Prop) (P : H → H)
    (J : ∀ x u, A x u ↔ P (x+u) = x)
    (M : ∀ x u y v, A x u → A y v → 0 ≤ ⟪x-y,u-v⟫) : Firm P := by
  have e (z : H) : A (P z) (z - P z) := (J _ _).mpr (by rw [add_sub_cancel])
  exact (mono P).mpr (fun x y => M _ _ _ _ (e x) (e y))
theorem reflectLip (P : H → H) (h : Firm P) : Lip (refl P) := by
  simpa only [Reflect,refl,two_smul ℝ] using (reflect P).mp h
theorem firm : Firm (dr d) := by
  have a := reflectLip d.P (ofMonotone d.A d.P d.ap d.am)
  have b := reflectLip d.Q (ofMonotone d.B d.Q d.bq d.bm)
  refine (reflect _).mpr ((half _).mpr ⟨compose d,fun x y => (a _ _).trans (b x y),?_⟩)
  intro x
  rw [two_smul ℝ,twice]
theorem energyStep (s z : H) (e : fixD d z) :
    ‖dr d s-z‖^2 + ‖s-dr d s‖^2 ≤ ‖s-z‖^2 := by
  have v := (energy _).mp (firm d) s z
  rwa [show dr d z = z from e,sub_self,sub_zero] at v
theorem shift (s r : ℕ → H)
    (u : ∀ t, s (t+1) = update d (s t) (r t))
    (v : ∀ t, r (t+1) = d.Q (s (t+1))) (n : ℕ) : s (n+2) = dr d (s (n+1)) := by
  rw [u (n+1),v n]
  rfl
end Split
