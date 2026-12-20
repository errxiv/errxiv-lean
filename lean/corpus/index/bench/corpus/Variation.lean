import Recovery

/- W2568311054, eq. (2) and Lemma 3.1, PDF pp. 2 and 6.
   The signal has n+1 real entries, including its unpenalized first entry.
   D is the non-periodic forward difference.  No probability statements. -/
namespace Variation
open Recovery
variable {n : ℕ} {F : Type} [AddCommGroup F]
abbrev Signal (n : ℕ) := Fin (n+1) → ℝ

def diff (x : Signal n) (i : Fin n) := x i.succ - x i.castSucc

def encode (x : Signal n) : Signal n :=
  Fin.cases (x 0) (diff x)

def decode (z : Signal n) : Signal n :=
  Fin.induction (motive := fun _ => ℝ) (z 0) (fun i a => a + z i.succ)

theorem decode_encode (x : Signal n) : decode (encode x) = x := by
  funext j
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change decode (encode x) i.castSucc + encode x i.succ = _
    rw [ih]
    simp [encode, diff]

theorem encode_decode (z : Signal n) : encode (decode z) = z := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change (decode z i.castSucc + z i.succ) - decode z i.castSucc = _
    exact add_sub_cancel_left _ _

def coords (n : ℕ) : Signal n ≃+ Signal n where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode
  map_add' x y := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp [encode, diff]
      linarith

def lift (S : Finset (Fin n)) : Finset (Fin (n+1)) := insert 0 (S.image Fin.succ)
def weight (j : Fin (n+1)) : ℝ := if j = 0 then 0 else 1
def cost (j : Fin (n+1)) (a : ℝ) := weight j * |a|

theorem lift_all : lift (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext j
  cases j using Fin.cases with
  | zero => simp [lift]
  | succ i => simp [lift]

theorem convert_support (S : Finset (Fin n)) (x : Signal n) :
    (∀ j, j ∉ lift S → (coords n x) j = 0) ↔ (∀ i, i ∉ S → diff x i = 0) := by
  constructor
  · intro h i hi
    exact h i.succ (by simp [lift, hi])
  · intro h j
    cases j using Fin.cases with
    | zero => simp [lift]
    | succ i => simpa [lift, coords, encode] using h i

theorem convert_mass (S : Finset (Fin n)) (x : Signal n) :
    mass cost (lift S) (coords n x) = ∑ i ∈ S, |diff x i| := by
  unfold mass lift
  rw [Finset.sum_insert (by simp), Finset.sum_image (by
    intro i _ j _ h
    exact Fin.succ_injective _ h)]
  simp [cost, weight, coords, encode]

theorem convert_total (x : Signal n) :
    mass cost Finset.univ (coords n x) = ∑ i, |diff x i| := by
  simpa only [lift_all] using convert_mass Finset.univ x

variable (A : Signal n →+ F)
def transformed := A.comp (coords n).symm.toAddMonoidHom

@[simp] theorem transformed_apply (x : Signal n) : transformed A (coords n x) = A x := by
  change A ((coords n).symm (coords n x)) = _
  rw [AddEquiv.symm_apply_apply]

def Exact (S : Finset (Fin n)) : Prop :=
  ∀ x : Signal n, (∀ i, i ∉ S → diff x i = 0) →
    ∀ y : Signal n, A y = A x → y ≠ x → (∑ i, |diff x i|) < ∑ i, |diff y i|

def Gap (S : Finset (Fin n)) : Prop :=
  ∀ h : Signal n, A h = 0 → h ≠ 0 →
    (∑ i ∈ S, |diff h i|) < ∑ i ∈ Sᶜ, |diff h i|

theorem exact_iff_gap (S : Finset (Fin n)) : Exact A S ↔ Gap A S := by
  have base : Recovery.Unique (transformed A) cost (lift S) ↔ BelowHalf (transformed A) cost (lift S) :=
    (weighted (lift S) (transformed A) weight (by intro i; unfold weight; split <;> simp)).trans
      (nsp_iff_belowHalf _ _ _)
  have left : Recovery.Unique (transformed A) cost (lift S) ↔ Exact A S := by
    unfold Recovery.Unique Exact
    conv => lhs; rw [(coords n).surjective.forall]
    apply forall_congr'
    intro x
    rw [convert_support]
    apply imp_congr_right
    intro _
    conv => lhs; rw [(coords n).surjective.forall]
    simp only [transformed_apply,
      ne_eq, (coords n).injective.eq_iff, convert_total]
  have right : BelowHalf (transformed A) cost (lift S) ↔ Gap A S := by
    unfold BelowHalf Gap
    conv => lhs; rw [(coords n).surjective.forall]
    simp only [transformed_apply, ne_eq, map_eq_zero_iff _ (coords n).injective,
      convert_mass, convert_total]
    apply forall_congr'
    intro h
    have part := Finset.sum_add_sum_compl S (fun i => |diff h i|)
    exact imp_congr_right fun _ => imp_congr_right fun _ => by constructor <;> intro H <;> linarith
  exact left.symm.trans (base.trans right)

theorem uniform (K : ℕ) :
    (∀ S : Finset (Fin n), S.card ≤ K → Exact A S) ↔
    (∀ S : Finset (Fin n), S.card ≤ K → Gap A S) :=
  forall_congr' fun S => imp_congr_right fun _ => exact_iff_gap A S

noncomputable def jumps (x : Signal n) := Finset.univ.filter (fun i => diff x i ≠ 0)

-- Uniform uniqueness for all signals with at most K jumps (physical page 6, (6)).
theorem lemma_3_1 (K : ℕ) :
    (∀ x : Signal n, (jumps x).card ≤ K →
      ∀ y : Signal n, A y = A x → y ≠ x → (∑ i, |diff x i|) < ∑ i, |diff y i|) ↔
    (∀ h : Signal n, A h = 0 → h ≠ 0 →
      ∀ S : Finset (Fin n), S.card ≤ K →
        (∑ i ∈ S, |diff h i|) < ∑ i ∈ Sᶜ, |diff h i|) := by
  constructor
  · intro H h ha hn S hs
    apply (exact_iff_gap A S).mp _ h ha hn
    intro x hx
    apply H x
    apply le_trans (Finset.card_le_card _) hs
    intro i hi
    by_contra hnot
    exact (Finset.mem_filter.mp hi).2 (hx i hnot)
  · intro H x hx
    apply (exact_iff_gap A (jumps x)).mpr _ x
    · intro i hi
      simpa [jumps] using hi
    · intro h ha hn
      exact H h ha hn (jumps x) hx

-- Negative control: excluding zero gradients instead of zero signals breaks (6).
def measureDiff (n : ℕ) : Signal n →+ (Fin n → ℝ) where
  toFun := diff
  map_zero' := by ext i; simp [diff]
  map_add' x y := by ext i; simp [diff]; linarith

theorem constants_matter (S : Finset (Fin n)) :
    (∀ h : Signal n, measureDiff n h = 0 → diff h ≠ 0 →
      (∑ i ∈ S, |diff h i|) < ∑ i ∈ Sᶜ, |diff h i|) ∧
    ¬ Exact (measureDiff n) S := by
  constructor
  · intro h ha hn
    exact (hn ha).elim
  · intro recovers
    have hz : diff (fun _ : Fin (n+1) => (1 : ℝ)) = 0 := by ext i; simp [diff]
    have hn : (fun _ : Fin (n+1) => (1 : ℝ)) ≠ 0 := by
      intro e
      have eq := congrFun e 0
      simp at eq
    have bad := (exact_iff_gap (measureDiff n) S).mp recovers _ hz hn
    simp [hz] at bad

#print axioms lemma_3_1
#print axioms constants_matter
end Variation
