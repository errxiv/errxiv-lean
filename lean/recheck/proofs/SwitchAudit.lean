import Lean
set_option linter.unusedVariables false
namespace SwitchAudit
theorem row1 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((∀ i, E i → ∃ j, T j ∧ f j = f i) ↔ (∀ i, E i → ∃ j, f i = f j ∧ T j)) := by
  constructor
  · intro h i hi; obtain ⟨j,u,v⟩ := h i hi; exact ⟨j,v.symm,u⟩
  · intro h i hi; obtain ⟨j,u,v⟩ := h i hi; exact ⟨j,v,u.symm⟩
theorem row2 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((P ↔ T true) ↔ (T true ↔ P)) := by
  exact iff_comm
theorem row3 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∀ i, E i → f i = 0 → T i) ↔ (∀ i, T i → f i = 0 → E i))) := by
  intro h
  have bad := h False (fun i => True) (fun i => False) (fun i => 0) 1
  revert bad
  decide
theorem row4 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((0 < k → T true → P) ↔ (T true → P))) := by
  intro h
  have bad := h False (fun i => True) (fun i => True) (fun i => 0) 0
  revert bad
  decide
theorem row5 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∀ i, f i < k) ↔ (∀ i, f i ≤ k))) := by
  intro h
  have bad := h False (fun i => True) (fun i => True) (fun i => 0) 0
  revert bad
  decide
theorem row6 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((k = 0 → P) ↔ (¬ P → k ≠ 0)) := by
  exact ⟨fun h a b => a (h b),fun h a => Classical.byContradiction fun b => h b a⟩
theorem row7 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((1 ≤ k) ↔ (k ≠ 0)) := by
  omega
theorem row8 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((((∀ i, T i) ∨ (∀ i, E i)) → P) ↔ (((∀ i, E i) ∨ (∀ i, T i)) → P)) := by
  rw [or_comm]
theorem row9 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), (((∀ i, T i) → P) ↔ ((∀ i, T i) ∧ P))) := by
  intro h
  have bad := h True (fun i => False) (fun i => False) (fun i => 0) 1
  revert bad
  decide
theorem row10 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((P → 1 < k) ↔ (P → 1 ≤ k))) := by
  intro h
  have bad := h True (fun i => True) (fun i => True) (fun i => 0) 1
  revert bad
  decide
theorem row11 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∃ i, E i ∧ ¬ T i) ↔ (∀ i, E i → ¬ T i))) := by
  intro h
  have bad := h False (fun i => False) (fun i => True) (fun i => 0) 1
  revert bad
  decide
theorem row12 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∀ i j, E i → E j → i = j) ↔ (∃ i, E i ∧ ∀ j, E j → j = i))) := by
  intro h
  have bad := h False (fun i => False) (fun i => True) (fun i => 0) 1
  revert bad
  decide
theorem row13 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : (((∀ i, E i) → T true → P) ↔ (T true → (∀ i, E i) → P)) := by
  exact ⟨fun h a b => h b a,fun h a b => h b a⟩
theorem row14 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((∃ i, E i) ↔ (E false ∨ E true)) := by
  simp [Bool.exists_bool, or_comm]
theorem row15 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∃ i, E i ∧ T i) ↔ ((∃ i, E i) ∧ (∃ j, T j)))) := by
  intro h
  have bad := h False (fun i => i = true) (fun i => i = false) (fun i => 0) 1
  revert bad
  decide
theorem row16 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((P → ∃ i, E i) ↔ (¬ (∃ i, E i) → ¬ P)) := by
  exact ⟨fun h a b => a (h b),fun h a => Classical.byContradiction fun b => h b a⟩
theorem row17 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∀ i, k ≤ f i) ↔ (∀ i, f i ≤ k))) := by
  intro h
  have bad := h False (fun i => True) (fun i => True) (fun i => 0) 1
  revert bad
  decide
theorem row18 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((f true ≤ f false) ↔ (f false ≤ f true))) := by
  intro h
  have bad := h False (fun i => True) (fun i => True) (fun i => if i then 1 else 0) 1
  revert bad
  decide
theorem row19 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∀ i, E i → ∀ j, E j → f i ≤ f j) ↔ (∀ i, E i → ∀ j, f i ≤ f j))) := by
  intro h
  have bad := h False (fun i => i = true) (fun i => True) (fun i => if i then 1 else 0) 1
  revert bad
  decide
theorem row20 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((∀ i j, T i → T j → i = j) ↔ (¬ (∃ i j, T i ∧ T j ∧ i ≠ j))) := by
  constructor
  · rintro h ⟨i,j,p,q,n⟩; exact n (h i j p q)
  · intro h i j p q; exact Classical.byContradiction fun n => h ⟨i,j,p,q,n⟩
theorem row21 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((∀ i, E i → T i) ↔ (∃ i, E i ∧ T i))) := by
  intro h
  have bad := h True (fun i => False) (fun i => False) (fun i => 0) 1
  revert bad
  decide
theorem row22 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((f true ≤ k) ↔ (¬ k < f true)) := by
  omega
theorem row23 : ¬ (∀ (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat), ((T false → P) ↔ (T false ↔ P))) := by
  intro h
  have bad := h True (fun i => True) (fun i => False) (fun i => 0) 1
  revert bad
  decide
theorem row24 (P : Prop) (E T : Bool → Prop) (f : Bool → Nat) (k : Nat) : ((∀ i j, E i → T j → f i ≤ f j) ↔ (∀ i j, E j → T i → f j ≤ f i)) := by
  exact ⟨fun h i j => h j i,fun h i j => h j i⟩
end SwitchAudit
#print axioms SwitchAudit.row1
#print axioms SwitchAudit.row2
#print axioms SwitchAudit.row3
#print axioms SwitchAudit.row4
#print axioms SwitchAudit.row5
#print axioms SwitchAudit.row6
#print axioms SwitchAudit.row7
#print axioms SwitchAudit.row8
#print axioms SwitchAudit.row9
#print axioms SwitchAudit.row10
#print axioms SwitchAudit.row11
#print axioms SwitchAudit.row12
#print axioms SwitchAudit.row13
#print axioms SwitchAudit.row14
#print axioms SwitchAudit.row15
#print axioms SwitchAudit.row16
#print axioms SwitchAudit.row17
#print axioms SwitchAudit.row18
#print axioms SwitchAudit.row19
#print axioms SwitchAudit.row20
#print axioms SwitchAudit.row21
#print axioms SwitchAudit.row22
#print axioms SwitchAudit.row23
#print axioms SwitchAudit.row24
