import Pullback
open scoped RealInnerProductSpace
open RealSpace
namespace Pullback
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Codec E H)

def nativeLip := ∀ T : H → H, Lip T → Lip (fun x => d.S (T (d.A x)))
def nativeFirm := ∀ T : H → H, Firm T → Firm (fun x => d.S (T (d.A x)))
def bound := ∀ x y, ‖d.A x‖ * ‖d.S y‖ ≤ ‖x‖ * ‖y‖
def uniform := ∃ c : ℝ, 0 < c ∧ ∀ x, ‖d.A x‖ = c * ‖x‖
def ratio := ∀ x y, ‖d.A x‖ * ‖y‖ ≤ ‖x‖ * ‖d.A y‖
def restricted := ∀ T : H → H, Lip T → (∀ x, ∃ y, T (d.A x) = d.A y) →
  Lip (fun x => d.S (T (d.A x)))
def probeTest := ∀ x y, ‖d.S (probe y (d.A x))‖ ≤ ‖x‖

theorem liftsFirm : nativeFirm d → nativeLip d := by
  intro h T ht
  obtain ⟨U,hu,e⟩ := averaged T ht
  have a := (reflect _).mp (h U hu)
  have r (x : E) : (2:ℝ) • d.S (U (d.A x)) - x = d.S (T (d.A x)) := by
    rw [← map_smul,e,map_add,d.left,add_sub_cancel_left]
  simpa only [Reflect,r] using a

theorem liftsLip : nativeLip d → nativeFirm d := by
  intro h T ht
  apply (reflect _).mpr
  have a := h _ ((reflect _).mp ht)
  simpa only [Reflect,map_sub,map_smul,d.left] using a

theorem test : nativeLip d → probeTest d := by
  intro a x y
  by_cases e : y = 0
  · simp [probe,e]
  simpa [probe] using a _ (probeLip y e) x 0

theorem testBound (x : E) (y : H) (a : ‖d.S (probe y (d.A x))‖ ≤ ‖x‖) :
    ‖d.A x‖ * ‖d.S y‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases e : y = 0
  · simp [e]
  rw [probe,map_smul,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),← div_eq_inv_mul,← mul_div_assoc] at a
  exact (div_le_iff₀ (norm_pos_iff.mpr e)).mp a

theorem tests : probeTest d → bound d := fun a x y => testBound d x y (a x y)

theorem uniformRatio : uniform d → ratio d := by
  rintro ⟨c,_,e⟩ x y
  rw [e,e]
  exact le_of_eq (by ring)

theorem ratioUniform : ratio d → uniform d := by
  intro a
  by_cases z : ∀ x : E, x = 0
  · exact ⟨1,one_pos,fun x => by simp [z x]⟩
  push_neg at z
  obtain ⟨y,hy⟩ := z
  have p := norm_pos_iff.mpr hy
  have t : d.A y ≠ 0 := fun b => hy (by rw [← d.left y,b,map_zero])
  refine ⟨‖d.A y‖/‖y‖,div_pos (norm_pos_iff.mpr t) p,fun x => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff p.ne']
  exact le_antisymm ((a x y).trans_eq (mul_comm _ _))
    ((a y x).trans_eq (mul_comm _ _))

theorem tight : bound d → uniform d := by
  intro a
  apply ratioUniform
  intro x y
  simpa only [d.left] using a x (d.A y)

theorem boundShort : bound d → short d := by
  intro a y
  by_cases z : d.S y = 0
  · simp [P,z]
  exact le_of_mul_le_mul_right ((a (d.S y) y).trans_eq (mul_comm _ _)) (norm_pos_iff.mpr z)

theorem native : short d → uniform d → nativeLip d := by
  rintro h ⟨c,p,e⟩ T ht x y
  have t := stable d h T ht x y
  change ‖d.A (d.S (T (d.A x)))-d.A (d.S (T (d.A y)))‖ ≤ _ at t
  rw [← map_sub d.A,← map_sub d.A,e,e] at t
  exact le_of_mul_le_mul_left t p

theorem genuine : uniform d → restricted d := by
  rintro ⟨c,p,e⟩ T ht a x y
  obtain ⟨u,hu⟩ := a x
  obtain ⟨v,hv⟩ := a y
  have t := ht (d.A x) (d.A y)
  rw [hu,hv,← map_sub,← map_sub,e,e] at t
  simp only [hu,hv,d.left]
  exact le_of_mul_le_mul_left t p

theorem fromRange : restricted d → ratio d := by
  intro a x y
  by_cases z : d.A y = 0
  · have t : y = 0 := by rw [← d.left y,z,map_zero]
    simp [t]
  have h := a _ (probeLip _ z) (fun v =>
    ⟨‖d.A v‖ • (‖d.A y‖⁻¹ • y),by simp [probe]⟩) x 0
  have t := testBound d x (d.A y) (by simpa [probe] using h)
  rwa [d.left] at t

theorem metric : nativeLip d ↔ short d ∧ uniform d := by
  refine ⟨fun a => ?_,fun ⟨h,g⟩ => native d h g⟩
  have b := tests d (test d a)
  exact ⟨boundShort d b,tight d b⟩

theorem product : nativeLip d ↔ bound d :=
  ⟨fun h => tests d (test d h),fun h => native d (boundShort d h) (tight d h)⟩
theorem sharp : nativeLip d ↔ probeTest d :=
  ⟨test d,fun h => (product d).mpr (tests d h)⟩
theorem allNative : nativeLip d ↔ nativeFirm d := ⟨liftsLip d,liftsFirm d⟩
theorem isotropy : uniform d ↔ ratio d := ⟨uniformRatio d,ratioUniform d⟩
theorem subsystem : uniform d ↔ restricted d :=
  ⟨genuine d,fun h => ratioUniform d (fromRange d h)⟩
end
end Pullback
