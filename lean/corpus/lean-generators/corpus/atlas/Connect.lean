import Orbit
import Chain
import Audit

namespace Atlas
open Uniform
variable {n : ℕ} {F : Type} [AddCommGroup F]
structure Model (n : ℕ) (F : Type) [AddCommGroup F] where
  A : (Fin n → ℝ) →+ F
  G : Fin n → Fin n → ℝ
  k : ℕ
  C : ℝ
  μ : ℝ
  positive : 1 < C
  nonneg : 0 ≤ μ
  diag : ∀ i, G i i = 0
  symm : ∀ i j, G i j = G j i

variable (p : Model n F)
def compatible := ∀ h, p.A h = 0 → ∀ i, h i = -∑ j, p.G i j * h j
def small := ((p.C+1)*(p.k:ℝ)-1)*p.μ ≤ 1
def coherence := Circuit.Mu p.G p.μ
def pairBound := Circuit.Two p.G p.μ
def pairSides := Circuit.TwoS p.G p.μ
def rip := Circuit.Many p.G p.μ (2*p.k)
def twoSides := Circuit.ManyS p.G p.μ (2*p.k)
def upper := Circuit.Up p.G p.μ (2*p.k)
def spectral := Circuit.Spec p.G p.μ (2*p.k)
def orthogonal := Circuit.Orth p.G p.μ (2*p.k)
def allS (q : Finset (Fin n) → Prop) := ∀ S, S.card ≤ p.k → q S
def strong := allS p (fun S => NSP p.A S p.C)
def competitors := allS p (fun S => stable p.A S p.C)
def minimizers := allS p (fun S => Robust.minimizers p.A S p.C)
def exactL1 := allS p (Orbit.WUnique (fun _ => 1) p.A)
def strict := allS p (Orbit.WNull (fun _ => 1) p.A)
def half := allS p (Orbit.WHalf (fun _ => 1) p.A)
def tvExact := allS p (Orbit.TVUnique (fun _ => 1) p.A)
def tvGap := allS p (Orbit.TVNull (fun _ => 1) p.A)
def truncated := allS p fun S => ∀ x, Truncated.fits Finset.univ S x →
  ∀ y, p.A y = p.A x → y ≠ x → Truncated.mass Finset.univ x < Truncated.mass Finset.univ y
def free := Chain.unrestricted p.A p.k
def constrained := Chain.constrained p.A p.k
def determined := Chain.uniquePositive p.A p.k
def signs := Chain.negativeCount p.A p.k
def escape := allS p (Positive.escapes p.A)
def signedGap := allS p (Positive.signedGap p.A)
def injective := Chain.injectiveSparse p.A p.k
def spark := Chain.noShortKernel p.A p.k
def decoder := Chain.exactDecoder p.A p.k
def block := Blocks.identifies (E := fun _ : Fin n => ℝ) p.A p.k
def blockSpark := Blocks.threshold (E := fun _ : Fin n => ℝ) p.A p.k
def blockDecoder := Recon.decodes (E := fun _ : Fin n => ℝ) p.A p.k

theorem pair : coherence p ↔ pairBound p := Circuit.a _ _ p.diag p.symm p.nonneg
theorem pairSide : pairBound p ↔ pairSides p := Circuit.c _ _
theorem many : coherence p → rip p := Circuit.b _ _ _ p.diag p.nonneg
theorem both : rip p ↔ twoSides p := Circuit.d _ _ _
theorem up : twoSides p → upper p := Circuit.eRule _ _ _
theorem spec : upper p ↔ spectral p := Circuit.f _ _ _
theorem orth : rip p → orthogonal p := Circuit.g _ _ _ p.symm
theorem stability : strong p ↔ competitors p :=
  forall_congr' fun S => imp_congr_right fun _ => repaired p.A S p.C p.positive
theorem weak : competitors p → minimizers p := fun H S s => Robust.weak _ _ _ (H S s)
theorem recovery : exactL1 p ↔ strict p :=
  forall_congr' fun S => imp_congr_right fun _ => Orbit.weightedEdge _ (fun _ => one_pos) p.A S
theorem mass : strict p ↔ half p :=
  forall_congr' fun S => imp_congr_right fun _ => Orbit.halfEdge _ p.A S
theorem tv : exactL1 p ↔ tvExact p :=
  forall_congr' fun S => imp_congr_right fun _ => Orbit.objectiveEdge _ (fun _ => one_pos) p.A S
theorem gap : strict p ↔ tvGap p :=
  forall_congr' fun S => imp_congr_right fun _ => Orbit.kernelEdge _ (fun _ => one_pos) p.A S
theorem trunc : truncated p ↔ strict p := by
  apply forall_congr'
  intro S
  apply imp_congr_right
  intro _
  simpa [Orbit.WNull,Recovery.NSP,Recovery.mass,ReverseTV.penalty,Truncated.mass,
    Finset.compl_eq_univ_sdiff] using Truncated.exact Finset.univ S p.A (Finset.subset_univ S)

theorem restrict : free p → constrained p := fun H S s => Positive.restricted_of_free _ _ (H S s)
theorem posCost (hp : Positive.preserves p.A) : constrained p ↔ free p :=
  Chain.signRule _ _ hp
theorem posUnique (hp : Positive.preserves p.A) : constrained p ↔ determined p :=
  Chain.uniqueRule _ _ hp
theorem detFree : determined p → constrained p := by
  intro H S s x hx y hy pos ne
  exact (ne (H S s x hx y hy pos)).elim
theorem count : signs p ↔ determined p := Chain.countRule _ _
theorem outside : determined p ↔ escape p :=
  forall_congr' fun S => imp_congr_right fun _ => Positive.determined_iff_escapes p.A S
theorem signed : free p ↔ signedGap p :=
  forall_congr' fun S => imp_congr_right fun _ => Positive.free_iff_signedGap p.A S
theorem signInj : signs p → injective p := Chain.injectRule _ _
theorem kernel : injective p ↔ spark p := Chain.sparkRule _ _
theorem decode : decoder p ↔ injective p := Chain.decoderRule _ _
theorem scalarBlock : injective p ↔ block p := Iff.rfl
theorem bKernel : block p ↔ blockSpark p := Blocks.spark _ _
theorem bDecode : blockDecoder p ↔ block p := Recon.a _ _
theorem positiveTarget : exactL1 p → free p := by
  intro H S s x hx y hy ne
  simpa [Recovery.mass,ReverseTV.penalty,Positive.cost] using H S s x hx.2 y hy ne
theorem exactInj : exactL1 p → injective p := by
  intro H x y sx sy eq
  by_contra ne
  have a := H _ sx x (fun i hi => by by_contra nz; exact hi ((Sparse.mem _ i).mpr nz)) y eq.symm (Ne.symm ne)
  have b := H _ sy y (fun i hi => by by_contra nz; exact hi ((Sparse.mem _ i).mpr nz)) x eq ne
  exact (lt_asymm a b)

theorem stableGap : strong p → strict p := by
  intro H S s h ha hn
  have a := H S s h ha
  have b : M S h < M Sᶜ h := by
    by_contra! bad
    have z : M S h = 0 := by
      by_contra nz
      have pos := lt_of_le_of_ne (Uniform.nonneg S h) (Ne.symm nz)
      nlinarith [mul_lt_mul_of_pos_right p.positive pos]
    have tot : M Finset.univ h = 0 := by rw [← Uniform.split S]; linarith [Uniform.nonneg Sᶜ h]
    apply hn
    funext i
    have le : |h i| ≤ M Finset.univ h :=
      Finset.single_le_sum (f := fun j => |h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact abs_eq_zero.mp (le_antisymm (le.trans tot.le) (abs_nonneg _))
  simpa [M,Recovery.mass,ReverseTV.penalty] using b

theorem coordinate (compat : compatible p) (H : coherence p) (h : Fin n → ℝ)
    (ha : p.A h = 0) (i : Fin n) :
    (1+p.μ)*|h i| ≤ p.μ*M Finset.univ h := by
  have sub : |h i| ≤ ∑ j ∈ Finset.univ.erase i, p.μ*|h j| := by
    calc
      |h i| = |∑ j ∈ Finset.univ.erase i, p.G i j * h j| := by
        have u := Finset.sum_erase_add _ (fun j => p.G i j * h j) (Finset.mem_univ i)
        dsimp only at u
        rw [p.diag,zero_mul,add_zero] at u
        rw [u,← abs_neg (∑ j, p.G i j * h j),← compat h ha i]
      _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (H i j (Ne.symm (Finset.mem_erase.mp hj).1)) (abs_nonneg _))
  unfold M
  rw [Finset.mul_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith
theorem gramStable (compat : compatible p) (size : small p) : coherence p → strong p := by
  intro H S s h ha
  have u := Finset.sum_le_sum (s := S) fun i _ => coordinate p compat H h ha i
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at u
  have sk : (S.card : ℝ) ≤ p.k := by exact_mod_cast s
  have v := u.trans (mul_le_mul_of_nonneg_right sk (mul_nonneg p.nonneg (Uniform.nonneg _ _)))
  change (1+p.μ)*M S h ≤ _ at v
  unfold small at size
  have e := mul_le_mul_of_nonneg_right size (Uniform.nonneg Finset.univ h)
  have d := mul_le_mul_of_nonneg_left v (show 0 ≤ p.C+1 by linarith [p.positive])
  apply le_of_mul_le_mul_left _ (show 0 < 1+p.μ by linarith [p.nonneg])
  rw [← Uniform.split S h] at e d
  linarith only [d,e]
end Atlas

namespace Atlas
open Sparse Uniform
variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)
def shortest := ∀ x, (supp x).card ≤ p.k → ∀ y, p.A y = p.A x → y ≠ x →
    (supp x).card < (supp y).card
def atMostOne := ∀ b x y, p.A x = b → p.A y = b → (supp x).card ≤ p.k →
    (supp y).card ≤ p.k → x = y
def collision := ∀ x y, p.A x = p.A y → x ≠ y →
    2*p.k < (supp x).card + (supp y).card
def lower := ∀ h, p.A h = 0 → h ≠ 0 → 1+p.μ ≤ (supp h).card * p.μ
def pairLower := ∀ x y, p.A x = p.A y → x ≠ y →
    1+p.μ ≤ ((supp x).card + (supp y).card : ℝ)*p.μ

theorem sparseMin : injective p ↔ shortest p := by
  constructor
  · intro H x sx y e ne
    exact lt_of_not_ge fun le => ne (H y x (le.trans sx) sx e)
  · intro H x y sx sy e
    by_contra ne
    exact lt_asymm (H x sx y e.symm (Ne.symm ne)) (H y sy x e ne)
theorem fibre : injective p ↔ atMostOne p :=
  ⟨fun H _ x y a b sx sy => H x y sx sy (a.trans b.symm),
   fun H x y sx sy e => H _ x y e rfl sx sy⟩
theorem diff (x y : Fin n → ℝ) : (supp (x-y)).card ≤ (supp x).card + (supp y).card := by
  have sub : supp (x-y) ⊆ supp x ∪ supp y := by
    intro i hi
    by_contra bad
    simp only [Finset.mem_union,Sparse.mem,not_or,not_not] at bad
    exact (Sparse.mem _ i).mp hi (by simp [bad.1,bad.2])
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
theorem collide : spark p ↔ collision p := by
  constructor
  · intro H x y e ne
    exact (H (x-y) (by rw [map_sub,e,sub_self]) (sub_ne_zero.mpr ne)).trans_le (diff x y)
  · intro H h ha hn
    simpa [Sparse.supp] using H h 0 (by rw [ha,map_zero]) hn
theorem lowerEquiv : lower p ↔ pairLower p := by
  constructor
  · intro H x y e ne
    refine (H (x-y) (by rw [map_sub,e,sub_self]) (sub_ne_zero.mpr ne)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast diff x y) p.nonneg
  · intro H h ha hn
    simpa [Sparse.supp] using H h 0 (by rw [ha,map_zero]) hn

theorem gramLower (compat : compatible p) : coherence p → lower p := by
  intro H h ha hn
  have u := Finset.sum_le_sum (s := supp h) fun i _ => coordinate p compat H h ha i
  have support : M (supp h) h = M Finset.univ h :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp [show h i = 0 from by by_contra nz; exact hi ((Sparse.mem h i).mpr nz)]
  have pos : 0 < M Finset.univ h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (f := fun j => |h j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at u
  change (1+p.μ)*M (supp h) h ≤ _ at u
  rw [support] at u
  exact le_of_mul_le_mul_right u pos

def room := (2*(p.k:ℝ)-1)*p.μ < 1
theorem lowerSpark (size : room p) : lower p → spark p := by
  intro H h ha hn
  by_contra! bad
  have le : ((supp h).card : ℝ) ≤ 2*(p.k:ℝ) := by exact_mod_cast bad
  unfold room at size
  linarith [H h ha hn,mul_le_mul_of_nonneg_right le p.nonneg]
theorem gramHalf (compat : compatible p) (size : room p) : coherence p → half p := by
  intro H S s h ha hn
  have pos : 0 < M Finset.univ h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (f := fun j => |h j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have u := Finset.sum_le_sum (s := S) fun i _ => coordinate p compat H h ha i
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at u
  have sk : (S.card : ℝ) ≤ p.k := by exact_mod_cast s
  have v := u.trans (mul_le_mul_of_nonneg_right sk (mul_nonneg p.nonneg pos.le))
  change (1+p.μ)*M S h ≤ _ at v
  have t : 2*M S h < M Finset.univ h := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+p.μ by linarith [p.nonneg])
    unfold room at size
    linarith only [v,mul_lt_mul_of_pos_right size pos]
  simpa [M,Recovery.mass,ReverseTV.penalty] using t
theorem thresholdForm (a : 0 < p.μ) :
    room p ↔ (p.k:ℝ) < (1+1/p.μ)/2 := by
  unfold room
  rw [← lt_div_iff₀ a,lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
  constructor <;> intro u <;> linarith

-- At equality two equal unit columns already violate injectivity.
def duplicate : (Fin 2 → ℝ) →+ ℝ where
  toFun x := x 0 + x 1
  map_zero' := by simp
  map_add' := by intros; simp; ring
theorem endpoint : (2*(1:ℝ)-1)*1 = 1 ∧ ¬ Sparse.identifies duplicate 1 := by
  refine ⟨by norm_num, ?_⟩
  intro H
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  have hx : supp x ⊆ {0} := fun i hi => by
    by_contra ne; exact (Sparse.mem x i).mp hi (if_neg (by simpa using ne))
  have hy : supp y ⊆ {1} := fun i hi => by
    by_contra ne; exact (Sparse.mem y i).mp hi (if_neg (by simpa using ne))
  have e := H x y ((Finset.card_le_card hx).trans (by simp))
    ((Finset.card_le_card hy).trans (by simp)) (by simp [duplicate,x,y])
  have := congrFun e 0
  simp [x,y] at this
end Atlas

namespace Atlas
open Sparse
variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)
theorem ripSpark (compat : compatible p) (size : room p) : rip p → spark p := by
  intro H h ha hn
  by_contra! short
  let s := supp h
  have neg : Isometry.error p.G s h = -(∑ i ∈ s, h i ^ 2) := by
    unfold Isometry.error
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have sub : ∑ j ∈ s, p.G i j * h j = ∑ j, p.G i j * h j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        rw [show h j = 0 from by by_contra nz; exact hj ((Sparse.mem h j).mpr nz),mul_zero]
    have u : ∑ j ∈ s, p.G i j * h j = -h i := by
      rw [sub];linarith only [compat h ha i]
    calc
      _ = (∑ j ∈ s, p.G i j * h j) * h i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [u];ring
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have pos : 0 < ∑ j ∈ s, h j ^ 2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f := fun j => h j ^ 2)
      (fun _ _ => sq_nonneg _) ((Sparse.mem h i).mpr hi))
  have bd := H s short h
  rw [neg,abs_neg,abs_of_pos pos,Nat.cast_mul,Nat.cast_ofNat] at bd
  linarith only [bd,mul_lt_mul_of_pos_right size pos]
end Atlas
