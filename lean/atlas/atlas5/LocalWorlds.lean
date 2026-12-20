import LocalTies
open LocalCert DualRepair
namespace LocalCases
noncomputable section
def state {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ) (g a l u : Bool) :=
  (good M x ↔ g) ∧ (approximate M x ↔ a) ∧ (dual M x 1 ↔ l) ∧ (strictDual M x ↔ u)
def law (g a l u : Bool) := (u → a ∧ l) ∧ (g ∧ a → u)
theorem weakOfStrict {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ) (h : strictDual M x) : dual M x 1 :=
  (ties M x).mp (FibreTest.forget _ x ((fixed M x).mpr h))
theorem legal {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ) (g a l u : Bool) (h : state M x g a l u) : law g a l u := by
  obtain ⟨eg,ea,el,eu⟩ := h
  unfold law
  rw [← eg,← ea,← el,← eu]
  exact ⟨fun v => ⟨necessary M x v,weakOfStrict M x v⟩,combine M x⟩
theorem far (d b : ℝ) (p : 0 < d) (q : d ≤ b) (g l : Bool)
    (G : good (L d b) e ↔ g) (Q : dual (L d b) e 1 ↔ l) :
    state (L d b) e g false l false := by
  have n := noApprox d b p q
  have z : ¬strictDual (L d b) e := fun u => n (necessary _ _ u)
  exact ⟨G,by simp [n],Q,by simp [z]⟩
theorem closeBy (d b : ℝ) (p : 0 < d) (q : 0 ≤ b) (z : b < d) (g : Bool)
    (G : good (L d b) e ↔ g) : state (L d b) e g true true true := by
  have u := uniqueSmall d b p q z
  exact ⟨G,by simp [necessary _ _ u],by simp [weakOfStrict _ _ u],by simp [u]⟩

theorem row0000 : state (L 1 2) e false false false false :=
  far 1 2 one_pos (by norm_num) _ _ (by simp [poor 1 2 (by norm_num)]) (by simp [notWeak 1 2 one_pos (by norm_num)])
theorem row0010 : state (L 2 2) e false false true false :=
  far 2 2 (by norm_num) le_rfl _ _ (by simp [poor 2 2 (by norm_num)]) (by simp [weak 2 (by norm_num)])
theorem row0100 : state (L 1 (5/4)) both false true false false := by
  have c : (1-(5/4:ℝ))^2 ≤ 1/16 := by norm_num
  simp [state,noGram _ c,approxBoth _ c,notBoth,bothBad 1 (5/4) one_ne_zero]
theorem row0110 : state (L 1 1) both false true true false := by
  have c : (1-(1:ℝ))^2 ≤ 1/16 := by norm_num
  simp [state,noGram _ c,approxBoth _ c,okBoth,bothBad 1 1 one_ne_zero]
theorem row0111 : state (L 2 1) e false true true true :=
  closeBy 2 1 (by norm_num) zero_le_one (by norm_num) _ (by simp [poor 2 1 (by norm_num)])
theorem row1000 : state (L (3/4) 1) e true false false false :=
  far (3/4) 1 (by norm_num) (by norm_num) _ _
    (by simp [gram (3/4) 1 (by norm_num) (by norm_num [abs_le])])
    (by simp [notWeak (3/4) 1 (by norm_num) (by norm_num)])
theorem row1010 : state (L 1 1) e true false true false :=
  far 1 1 one_pos le_rfl _ _
    (by simp [gram 1 1 (by norm_num) (by norm_num)]) (by simp [weak 1 one_ne_zero])
theorem row1111 : state (L 1 0) e true true true true :=
  closeBy 1 0 one_pos le_rfl one_pos _ (by simp [gram 1 0 (by norm_num) (by norm_num)])

theorem exactly (g a l u : Bool) : (∃ M : Sensor, ∃ x, state M x g a l u) ↔ law g a l u := by
  constructor
  · rintro ⟨M,x,h⟩
    exact legal M x g a l u h
  · intro h
    cases g <;> cases a <;> cases l <;> cases u <;> simp [law] at h
    · exact ⟨_,_,row0000⟩
    · exact ⟨_,_,row0010⟩
    · exact ⟨_,_,row0100⟩
    · exact ⟨_,_,row0110⟩
    · exact ⟨_,_,row0111⟩
    · exact ⟨_,_,row1000⟩
    · exact ⟨_,_,row1010⟩
    · exact ⟨_,_,row1111⟩
end
end LocalCases
