import Lean
set_option autoImplicit false
namespace AuthorAudit
theorem audit075516ba63235b5a (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ C j < C i) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ C j < C i)) := by
  rfl
theorem audit37ce63d514e75699 : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ C j < C i) ↔ (∃ j : Nat, Q j ∧ ∀ i : Nat, P i → C j < C i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditabaec34b1955c534 (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat) : ((∃ j : Nat, Q j ∧ ∀ i : Nat, P i → C j < C i) ↔ (∃ j : Nat, Q j ∧ ∀ i : Nat, P i → C j < C i)) := by
  rfl
theorem auditc6028bdb80aaf92e : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat), ((∃ j : Nat, Q j ∧ ∀ i : Nat, P i → C j < C i) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ C j < C i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit0d4bed07513ff89b (_P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat) : ((∀ i : Nat, M i = M x → C x ≤ C i) ↔ (∀ i : Nat, M i = M x → C x ≤ C i)) := by
  rfl
theorem audit449c06723fe48ba1 : ¬ (∀ (_P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat), ((∀ i : Nat, M i = M x → C x ≤ C i) ↔ (∀ i : Nat, M i = M x → i ≠ x → C x < C i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem auditcd48963527a47f09 (_P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat) : ((∀ i : Nat, M i = M x → C x ≤ C i) ↔ (∀ a : Nat, M x = M a → C a ≥ C x)) := by
  exact ⟨fun h a e => h a e.symm, fun h a e => h a e.symm⟩
theorem audit2489edc2b06157ad (_P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat) : ((∀ i : Nat, M i = M x → i ≠ x → C x < C i) ↔ (∀ i : Nat, M i = M x → i ≠ x → C x < C i)) := by
  rfl
theorem auditaefe6deff15a795d : ¬ (∀ (_P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat), ((∀ i : Nat, M i = M x → i ≠ x → C x < C i) ↔ (∀ i : Nat, M i = M x → C x ≤ C i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit7623477fa398de25 (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, C i ≤ k → P i) ↔ (∀ i : Nat, C i ≤ k → P i)) := by
  rfl
theorem auditb7c25822f6ad9bba : ¬ (∀ (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((∀ i : Nat, C i ≤ k → P i) ↔ (∀ i : Nat, C i < k → P i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditb5c97d79a3f00309 (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, C i ≤ k → P i) ↔ (∀ a : Nat, C a > k ∨ P a)) := by
  constructor
  · intro h a; by_cases z : C a ≤ k
    · exact Or.inr (h a z)
    · exact Or.inl (by omega)
  · intro h a t;rcases h a with u|u
    · omega
    · exact u
theorem audit9a4c8dfef15c9cd7 (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, C i < k → P i) ↔ (∀ i : Nat, C i < k → P i)) := by
  rfl
theorem audit5293f770950409e9 : ¬ (∀ (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((∀ i : Nat, C i < k → P i) ↔ (∀ i : Nat, C i ≤ k → P i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audita52a7d2f08a19f1a (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((Q x → P x) ↔ (Q x → P x)) := by
  rfl
theorem auditd0e7f74b3d786ca3 : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat), ((Q x → P x) ↔ (P x → Q x))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit870b4469fe24642f (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((Q x → P x) ↔ (¬ P x → ¬ Q x)) := by
  exact ⟨fun h n q => n (h q), fun h q => Classical.byContradiction fun n => h n q⟩
theorem audit8a7f17ba049d3a20 (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((P x → Q x) ↔ (P x → Q x)) := by
  rfl
theorem auditb275c2db023d424b : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat), ((P x → Q x) ↔ (Q x → P x))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit2fcc6188c19bf62b (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat) : ((¬ (∀ i : Nat, P i → Q i)) ↔ (¬ (∀ i : Nat, P i → Q i))) := by
  rfl
theorem auditcf300b10528b00cc : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat), ((¬ (∀ i : Nat, P i → Q i)) ↔ (∀ i : Nat, P i → ¬ Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditb90c6405f877236f (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ¬ Q i) ↔ (∀ i : Nat, P i → ¬ Q i)) := by
  rfl
theorem audit4cc2d5822f1bf13e : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → ¬ Q i) ↔ (¬ (∀ i : Nat, P i → Q i)))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditde85377867530278 (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ¬ Q i) ↔ (¬ (∃ a : Nat, P a ∧ Q a))) := by
  simp
theorem audit5da8174cd77f26b6 (P Q : Nat → Prop) (_C M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i)) := by
  rfl
theorem auditab90bb008decdaca : ¬ (∀ (P Q : Nat → Prop) (_C M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ j ≠ i ∧ M j = M i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun i : Nat => i) 0 0
  simp at h0
theorem audit4b296a66d53ab059 (P Q : Nat → Prop) (_C M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ j ≠ i ∧ M j = M i) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ j ≠ i ∧ M j = M i)) := by
  rfl
theorem audit5dbe2324150f4359 : ¬ (∀ (P Q : Nat → Prop) (_C M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ j ≠ i ∧ M j = M i) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun i : Nat => i) 0 0
  simp at h0
theorem audit50b431f732c950f5 (P _Q : Nat → Prop) (_C M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, P i → P j → M i = M j → i = j) ↔ (∀ i j : Nat, P i → P j → M i = M j → i = j)) := by
  rfl
theorem audit053979e7e25c5291 : ¬ (∀ (P _Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat), ((∀ i j : Nat, P i → P j → M i = M j → i = j) ↔ (∀ i j : Nat, P i → P j → M i = M j → C i = C j))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem auditff2633e8162b61b4 (P _Q : Nat → Prop) (_C M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, P i → P j → M i = M j → i = j) ↔ (∀ i j : Nat, P i ∧ P j ∧ M i = M j → i = j)) := by
  simp only [and_imp]
theorem audite9491cf00c29f826 (P _Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, P i → P j → M i = M j → C i = C j) ↔ (∀ i j : Nat, P i → P j → M i = M j → C i = C j)) := by
  rfl
theorem audit193fdae21f2bdc42 : ¬ (∀ (P _Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat), ((∀ i j : Nat, P i → P j → M i = M j → C i = C j) ↔ (∀ i j : Nat, P i → P j → M i = M j → i = j))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem auditb6201a8dfc723a1c (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, C i = 0 → P i) ↔ (∀ i : Nat, C i = 0 → P i)) := by
  rfl
theorem audit4c3ed642f0a16793 : ¬ (∀ (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, C i = 0 → P i) ↔ (∀ i : Nat, P i → C i = 0))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 1) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditb99a57233e898183 (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → C i = 0) ↔ (∀ i : Nat, P i → C i = 0)) := by
  rfl
theorem audit3dcae0a10e245226 : ¬ (∀ (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → C i = 0) ↔ (∀ i : Nat, C i = 0 → P i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 1) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditeaad8b1ce4a2827b (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat) : ((Q x → C x ≤ k ∧ M x ≤ k) ↔ (Q x → C x ≤ k ∧ M x ≤ k)) := by
  rfl
theorem audit65d0ff9f41580317 : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat), ((Q x → C x ≤ k ∧ M x ≤ k) ↔ (Q x → C x ≤ k ∨ M x ≤ k))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 1) 0 0
  simp at h0
theorem audite6744369ee205b3d (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat) : ((Q x → C x ≤ k ∨ M x ≤ k) ↔ (Q x → C x ≤ k ∨ M x ≤ k)) := by
  rfl
theorem audit64a6ff3b76ba1f3e : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat), ((Q x → C x ≤ k ∨ M x ≤ k) ↔ (Q x → C x ≤ k ∧ M x ≤ k))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 1) 0 0
  simp at h0
theorem audit3f19c2cc7323bc97 (P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ∀ j : Nat, Q j → M j = M i → C i ≤ C j) ↔ (∀ i : Nat, P i → ∀ j : Nat, Q j → M j = M i → C i ≤ C j)) := by
  rfl
theorem audit5d9dd97fbc6bf33b : ¬ (∀ (P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → ∀ j : Nat, Q j → M j = M i → C i ≤ C j) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i ∧ C i ≤ C j))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditc5ebf7a9395d6d34 (P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i ∧ C i ≤ C j) ↔ (∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i ∧ C i ≤ C j)) := by
  rfl
theorem auditc7412b0e5f3767b5 : ¬ (∀ (P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, P i → ∃ j : Nat, Q j ∧ M j = M i ∧ C i ≤ C j) ↔ (∀ i : Nat, P i → ∀ j : Nat, Q j → M j = M i → C i ≤ C j))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit027e2027bfd66d2f (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, Q i → P i → Q j → P j → i = j) ↔ (∀ i j : Nat, Q i → P i → Q j → P j → i = j)) := by
  rfl
theorem audit534399d2eb55f7d1 : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat), ((∀ i j : Nat, Q i → P i → Q j → P j → i = j) ↔ (∃ i : Nat, Q i ∧ P i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit7c38d2d385de90a8 (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat) : ((∃ i : Nat, Q i ∧ P i) ↔ (∃ i : Nat, Q i ∧ P i)) := by
  rfl
theorem audit36d00cdacb082658 : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat), ((∃ i : Nat, Q i ∧ P i) ↔ (∀ i j : Nat, Q i → P i → Q j → P j → i = j))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditb182968de22cff4c (P Q : Nat → Prop) (_C _M : Nat → Nat) (_x _k : Nat) : ((∃ i : Nat, Q i ∧ P i) ↔ (∃ u : Nat, P u ∧ Q u)) := by
  simp only [and_comm]
theorem auditcd34ef7d347d3e58 (P _Q : Nat → Prop) (C _M : Nat → Nat) (x _k : Nat) : ((∀ i : Nat, P i → i ≠ x → C x < C i) ↔ (∀ i : Nat, P i → i ≠ x → C x < C i)) := by
  rfl
theorem auditbea30210d0cbb746 : ¬ (∀ (P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat), ((∀ i : Nat, P i → i ≠ x → C x < C i) ↔ (∀ i : Nat, P i → M i ≠ M x → C x < C i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audite1c41d451cabaa16 (P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat) : ((∀ i : Nat, P i → M i ≠ M x → C x < C i) ↔ (∀ i : Nat, P i → M i ≠ M x → C x < C i)) := by
  rfl
theorem audit363cdb5ae6c1a793 : ¬ (∀ (P _Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat), ((∀ i : Nat, P i → M i ≠ M x → C x < C i) ↔ (∀ i : Nat, P i → i ≠ x → C x < C i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem auditc381a0f4a4b69582 (P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, P i → C i < k → Q i) ↔ (∀ i : Nat, P i → C i < k → Q i)) := by
  rfl
theorem audit4caaace63f2e43cd : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((∀ i : Nat, P i → C i < k → Q i) ↔ (∀ i : Nat, Q i → P i ∧ C i < k))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit39ee9c589f7ede51 (P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, P i → C i < k → Q i) ↔ (∀ i : Nat, P i ∧ C i < k → Q i)) := by
  simp only [and_imp]
theorem audit3b9c99f123285805 (P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, Q i → P i ∧ C i < k) ↔ (∀ i : Nat, Q i → P i ∧ C i < k)) := by
  rfl
theorem auditbe833ca5f10b96a9 : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((∀ i : Nat, Q i → P i ∧ C i < k) ↔ (∀ i : Nat, P i → C i < k → Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit56a7ece600b9a9e6 (P Q : Nat → Prop) (_C M : Nat → Nat) (x _k : Nat) : ((P x → ∀ i : Nat, M i = M x → Q i) ↔ (P x → ∀ i : Nat, M i = M x → Q i)) := by
  rfl
theorem audit0788cccef36becdb : ¬ (∀ (P Q : Nat → Prop) (_C M : Nat → Nat) (x _k : Nat), ((P x → ∀ i : Nat, M i = M x → Q i) ↔ (P x → ∃ i : Nat, M i = M x ∧ Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun i : Nat => i = 0) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit76ec59b80cabc35e (P Q : Nat → Prop) (_C M : Nat → Nat) (x _k : Nat) : ((P x → ∃ i : Nat, M i = M x ∧ Q i) ↔ (P x → ∃ i : Nat, M i = M x ∧ Q i)) := by
  rfl
theorem audite842ada4f188dae8 : ¬ (∀ (P Q : Nat → Prop) (_C M : Nat → Nat) (x _k : Nat), ((P x → ∃ i : Nat, M i = M x ∧ Q i) ↔ (P x → ∀ i : Nat, M i = M x → Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun i : Nat => i = 0) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit89581f395dd7a763 (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat) : ((∀ i : Nat, Q i → ∃ j : Nat, P j ∧ C i < C j) ↔ (∀ i : Nat, Q i → ∃ j : Nat, P j ∧ C i < C j)) := by
  rfl
theorem auditba272d68bb4d5a7e : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat), ((∀ i : Nat, Q i → ∃ j : Nat, P j ∧ C i < C j) ↔ (∃ j : Nat, P j ∧ ∀ i : Nat, Q i → C i < C j))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit8ed778335875f197 (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat) : ((∃ j : Nat, P j ∧ ∀ i : Nat, Q i → C i < C j) ↔ (∃ j : Nat, P j ∧ ∀ i : Nat, Q i → C i < C j)) := by
  rfl
theorem audita8d5d1052b145214 : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (_x _k : Nat), ((∃ j : Nat, P j ∧ ∀ i : Nat, Q i → C i < C j) ↔ (∀ i : Nat, Q i → ∃ j : Nat, P j ∧ C i < C j))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit95e005ace07deeab (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((P x → Q x) ↔ (P x → Q x)) := by
  rfl
theorem audit4958817313706f04 : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat), ((P x → Q x) ↔ (Q x → P x))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem auditb4adbd97b59509f8 (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((P x → Q x) ↔ (¬ Q x → ¬ P x)) := by
  exact ⟨fun h n q => n (h q), fun h q => Classical.byContradiction fun n => h n q⟩
theorem auditdc2d75a9516f86b0 (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((Q x → P x) ↔ (Q x → P x)) := by
  rfl
theorem audit1cdfa162ab19e567 : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat), ((Q x → P x) ↔ (P x → Q x))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit78dbc889b4ebbeae (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∀ i j : Nat, P i → C i = k → P j → C j = k → i = j) ↔ (∀ i j : Nat, P i → C i = k → P j → C j = k → i = j)) := by
  rfl
theorem audita116234df971ac81 : ¬ (∀ (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((∀ i j : Nat, P i → C i = k → P j → C j = k → i = j) ↔ (∃ i : Nat, P i ∧ C i = k))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit6c081757735ccea3 (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((∃ i : Nat, P i ∧ C i = k) ↔ (∃ i : Nat, P i ∧ C i = k)) := by
  rfl
theorem audit3abd8ce2574a44a9 : ¬ (∀ (P _Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((∃ i : Nat, P i ∧ C i = k) ↔ (∀ i j : Nat, P i → C i = k → P j → C j = k → i = j))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit3fa9545dbdf5a97a (P Q : Nat → Prop) (_C M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, P i → k < M i → Q i) ↔ (∀ i : Nat, P i → k < M i → Q i)) := by
  rfl
theorem audit341d1d069f420b74 : ¬ (∀ (P Q : Nat → Prop) (_C M : Nat → Nat) (_x k : Nat), ((∀ i : Nat, P i → k < M i → Q i) ↔ (∀ i : Nat, P i → k ≤ M i → Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit887961c583ba2395 (P Q : Nat → Prop) (_C M : Nat → Nat) (_x k : Nat) : ((∀ i : Nat, P i → k ≤ M i → Q i) ↔ (∀ i : Nat, P i → k ≤ M i → Q i)) := by
  rfl
theorem auditca52a0418180c620 : ¬ (∀ (P Q : Nat → Prop) (_C M : Nat → Nat) (_x k : Nat), ((∀ i : Nat, P i → k ≤ M i → Q i) ↔ (∀ i : Nat, P i → k < M i → Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit7c508b0b25297e86 (_P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((¬ (∃ i : Nat, Q i ∧ k ≤ C i)) ↔ (¬ (∃ i : Nat, Q i ∧ k ≤ C i))) := by
  rfl
theorem audit9749779a3224ba35 : ¬ (∀ (_P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((¬ (∃ i : Nat, Q i ∧ k ≤ C i)) ↔ (¬ (∀ i : Nat, Q i → k ≤ C i)))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun i : Nat => i) (fun _ : Nat => 0) 0 1
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit3810bf810163096e (_P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((¬ (∃ i : Nat, Q i ∧ k ≤ C i)) ↔ (∀ i : Nat, Q i → C i < k)) := by
  simp
theorem audit929bed419839ceb9 (_P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat) : ((¬ (∀ i : Nat, Q i → k ≤ C i)) ↔ (¬ (∀ i : Nat, Q i → k ≤ C i))) := by
  rfl
theorem audit47653dbf27ec951d : ¬ (∀ (_P Q : Nat → Prop) (C _M : Nat → Nat) (_x k : Nat), ((¬ (∀ i : Nat, Q i → k ≤ C i)) ↔ (¬ (∃ i : Nat, Q i ∧ k ≤ C i)))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun i : Nat => i) (fun _ : Nat => 0) 0 1
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit99f047bacddc44c6 (_P Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat) : ((Q x → ∀ i : Nat, M i = M x → C x ≤ C i) ↔ (Q x → ∀ i : Nat, M i = M x → C x ≤ C i)) := by
  rfl
theorem audit33e4f45c503f35ac : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat), ((Q x → ∀ i : Nat, M i = M x → C x ≤ C i) ↔ (Q x → ∀ i : Nat, M i = M x → i ≠ x → C x < C i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit4f604e9079dcb10e (_P Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat) : ((Q x → ∀ i : Nat, M i = M x → i ≠ x → C x < C i) ↔ (Q x → ∀ i : Nat, M i = M x → i ≠ x → C x < C i)) := by
  rfl
theorem audit06ed82bef8e04d8c : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (x _k : Nat), ((Q x → ∀ i : Nat, M i = M x → i ≠ x → C x < C i) ↔ (Q x → ∀ i : Nat, M i = M x → C x ≤ C i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit565ede3888c337e7 (_P Q : Nat → Prop) (_C M : Nat → Nat) (x k : Nat) : ((∀ i : Nat, Q i → i ≠ x → M i = k) ↔ (∀ i : Nat, Q i → i ≠ x → M i = k)) := by
  rfl
theorem auditee02079e047f9aec : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat), ((∀ i : Nat, Q i → i ≠ x → M i = k) ↔ (∀ i : Nat, Q i → C i ≠ C x → M i = k))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 1) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit27f9204c08c22783 (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat) : ((∀ i : Nat, Q i → C i ≠ C x → M i = k) ↔ (∀ i : Nat, Q i → C i ≠ C x → M i = k)) := by
  rfl
theorem audit1fcab0f33e11c803 : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (x k : Nat), ((∀ i : Nat, Q i → C i ≠ C x → M i = k) ↔ (∀ i : Nat, Q i → i ≠ x → M i = k))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => True) (fun _ : Nat => 0) (fun _ : Nat => 1) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem auditab4e65fa7969e433 (P Q : Nat → Prop) (C _M : Nat → Nat) (x k : Nat) : ((C x = k → P x ∧ Q x) ↔ (C x = k → P x ∧ Q x)) := by
  rfl
theorem audit61226b50c5e3b659 : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (x k : Nat), ((C x = k → P x ∧ Q x) ↔ (C x = k → P x ∨ Q x))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit7545c13405519e4b (P Q : Nat → Prop) (C _M : Nat → Nat) (x k : Nat) : ((C x = k → P x ∧ Q x) ↔ (C x = k → Q x ∧ P x)) := by
  simp only [and_comm]
theorem auditcedbe3fcfef059d5 (P Q : Nat → Prop) (C _M : Nat → Nat) (x k : Nat) : ((C x = k → P x ∨ Q x) ↔ (C x = k → P x ∨ Q x)) := by
  rfl
theorem audit7a1f9414d4583cdd : ¬ (∀ (P Q : Nat → Prop) (C _M : Nat → Nat) (x k : Nat), ((C x = k → P x ∨ Q x) ↔ (C x = k → P x ∧ Q x))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit4e85b29103db99ef (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((Q x → ∀ i : Nat, P i → Q i) ↔ (Q x → ∀ i : Nat, P i → Q i)) := by
  rfl
theorem auditca6caab6b635e859 : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat), ((Q x → ∀ i : Nat, P i → Q i) ↔ ((∀ i : Nat, P i → Q i) → Q x))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit221f9efc40640375 (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((Q x → ∀ i : Nat, P i → Q i) ↔ (∀ i : Nat, P i → Q x → Q i)) := by
  exact ⟨fun h i p q => h q i p, fun h q i p => h i p q⟩
theorem auditb1ff778474775821 (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat) : ((Q x → ∀ i : Nat, P i → Q i) ↔ (Q x → ∀ i : Nat, P i → Q i)) := by
  rfl
theorem audit64508f909654f60e : ¬ (∀ (P Q : Nat → Prop) (_C _M : Nat → Nat) (x _k : Nat), ((Q x → ∀ i : Nat, P i → Q i) ↔ (∀ i : Nat, P i → Q i))) := by
  intro h
  have h0 := h (fun _ : Nat => True) (fun _ : Nat => False) (fun _ : Nat => 0) (fun _ : Nat => 0) 0 0
  simp at h0
theorem audit315f8d40c37e4099 (_P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, Q i → Q j → C i = C j → M i = M j) ↔ (∀ i j : Nat, Q i → Q j → C i = C j → M i = M j)) := by
  rfl
theorem audit39ab468a231963db : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat), ((∀ i j : Nat, Q i → Q j → C i = C j → M i = M j) ↔ (∀ i j : Nat, Q i → Q j → M i = M j → C i = C j))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => True) (fun _ : Nat => 0) (fun i : Nat => i) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
theorem audit13058973a578a76b (_P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, Q i → Q j → C i = C j → M i = M j) ↔ (∀ i j : Nat, Q i ∧ Q j ∧ C i = C j → M i = M j)) := by
  simp only [and_imp]
theorem auditd59cb318b283c686 (_P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat) : ((∀ i j : Nat, Q i → Q j → M i = M j → C i = C j) ↔ (∀ i j : Nat, Q i → Q j → M i = M j → C i = C j)) := by
  rfl
theorem audit22d6d8f3cbdedb65 : ¬ (∀ (_P Q : Nat → Prop) (C M : Nat → Nat) (_x _k : Nat), ((∀ i j : Nat, Q i → Q j → M i = M j → C i = C j) ↔ (∀ i j : Nat, Q i → Q j → C i = C j → M i = M j))) := by
  intro h
  have h0 := h (fun _ : Nat => False) (fun _ : Nat => True) (fun _ : Nat => 0) (fun i : Nat => i) 0 0
  simp at h0
  all_goals first | (have g := h0 0 1; simp at g) | (have g := h0 1; simp at g)
end AuthorAudit
#print axioms AuthorAudit.audit075516ba63235b5a
#print axioms AuthorAudit.audit37ce63d514e75699
#print axioms AuthorAudit.auditabaec34b1955c534
#print axioms AuthorAudit.auditc6028bdb80aaf92e
#print axioms AuthorAudit.audit0d4bed07513ff89b
#print axioms AuthorAudit.audit449c06723fe48ba1
#print axioms AuthorAudit.auditcd48963527a47f09
#print axioms AuthorAudit.audit2489edc2b06157ad
#print axioms AuthorAudit.auditaefe6deff15a795d
#print axioms AuthorAudit.audit7623477fa398de25
#print axioms AuthorAudit.auditb7c25822f6ad9bba
#print axioms AuthorAudit.auditb5c97d79a3f00309
#print axioms AuthorAudit.audit9a4c8dfef15c9cd7
#print axioms AuthorAudit.audit5293f770950409e9
#print axioms AuthorAudit.audita52a7d2f08a19f1a
#print axioms AuthorAudit.auditd0e7f74b3d786ca3
#print axioms AuthorAudit.audit870b4469fe24642f
#print axioms AuthorAudit.audit8a7f17ba049d3a20
#print axioms AuthorAudit.auditb275c2db023d424b
#print axioms AuthorAudit.audit2fcc6188c19bf62b
#print axioms AuthorAudit.auditcf300b10528b00cc
#print axioms AuthorAudit.auditb90c6405f877236f
#print axioms AuthorAudit.audit4cc2d5822f1bf13e
#print axioms AuthorAudit.auditde85377867530278
#print axioms AuthorAudit.audit5da8174cd77f26b6
#print axioms AuthorAudit.auditab90bb008decdaca
#print axioms AuthorAudit.audit4b296a66d53ab059
#print axioms AuthorAudit.audit5dbe2324150f4359
#print axioms AuthorAudit.audit50b431f732c950f5
#print axioms AuthorAudit.audit053979e7e25c5291
#print axioms AuthorAudit.auditff2633e8162b61b4
#print axioms AuthorAudit.audite9491cf00c29f826
#print axioms AuthorAudit.audit193fdae21f2bdc42
#print axioms AuthorAudit.auditb6201a8dfc723a1c
#print axioms AuthorAudit.audit4c3ed642f0a16793
#print axioms AuthorAudit.auditb99a57233e898183
#print axioms AuthorAudit.audit3dcae0a10e245226
#print axioms AuthorAudit.auditeaad8b1ce4a2827b
#print axioms AuthorAudit.audit65d0ff9f41580317
#print axioms AuthorAudit.audite6744369ee205b3d
#print axioms AuthorAudit.audit64a6ff3b76ba1f3e
#print axioms AuthorAudit.audit3f19c2cc7323bc97
#print axioms AuthorAudit.audit5d9dd97fbc6bf33b
#print axioms AuthorAudit.auditc5ebf7a9395d6d34
#print axioms AuthorAudit.auditc7412b0e5f3767b5
#print axioms AuthorAudit.audit027e2027bfd66d2f
#print axioms AuthorAudit.audit534399d2eb55f7d1
#print axioms AuthorAudit.audit7c38d2d385de90a8
#print axioms AuthorAudit.audit36d00cdacb082658
#print axioms AuthorAudit.auditb182968de22cff4c
#print axioms AuthorAudit.auditcd34ef7d347d3e58
#print axioms AuthorAudit.auditbea30210d0cbb746
#print axioms AuthorAudit.audite1c41d451cabaa16
#print axioms AuthorAudit.audit363cdb5ae6c1a793
#print axioms AuthorAudit.auditc381a0f4a4b69582
#print axioms AuthorAudit.audit4caaace63f2e43cd
#print axioms AuthorAudit.audit39ee9c589f7ede51
#print axioms AuthorAudit.audit3b9c99f123285805
#print axioms AuthorAudit.auditbe833ca5f10b96a9
#print axioms AuthorAudit.audit56a7ece600b9a9e6
#print axioms AuthorAudit.audit0788cccef36becdb
#print axioms AuthorAudit.audit76ec59b80cabc35e
#print axioms AuthorAudit.audite842ada4f188dae8
#print axioms AuthorAudit.audit89581f395dd7a763
#print axioms AuthorAudit.auditba272d68bb4d5a7e
#print axioms AuthorAudit.audit8ed778335875f197
#print axioms AuthorAudit.audita8d5d1052b145214
#print axioms AuthorAudit.audit95e005ace07deeab
#print axioms AuthorAudit.audit4958817313706f04
#print axioms AuthorAudit.auditb4adbd97b59509f8
#print axioms AuthorAudit.auditdc2d75a9516f86b0
#print axioms AuthorAudit.audit1cdfa162ab19e567
#print axioms AuthorAudit.audit78dbc889b4ebbeae
#print axioms AuthorAudit.audita116234df971ac81
#print axioms AuthorAudit.audit6c081757735ccea3
#print axioms AuthorAudit.audit3abd8ce2574a44a9
#print axioms AuthorAudit.audit3fa9545dbdf5a97a
#print axioms AuthorAudit.audit341d1d069f420b74
#print axioms AuthorAudit.audit887961c583ba2395
#print axioms AuthorAudit.auditca52a0418180c620
#print axioms AuthorAudit.audit7c508b0b25297e86
#print axioms AuthorAudit.audit9749779a3224ba35
#print axioms AuthorAudit.audit3810bf810163096e
#print axioms AuthorAudit.audit929bed419839ceb9
#print axioms AuthorAudit.audit47653dbf27ec951d
#print axioms AuthorAudit.audit99f047bacddc44c6
#print axioms AuthorAudit.audit33e4f45c503f35ac
#print axioms AuthorAudit.audit4f604e9079dcb10e
#print axioms AuthorAudit.audit06ed82bef8e04d8c
#print axioms AuthorAudit.audit565ede3888c337e7
#print axioms AuthorAudit.auditee02079e047f9aec
#print axioms AuthorAudit.audit27f9204c08c22783
#print axioms AuthorAudit.audit1fcab0f33e11c803
#print axioms AuthorAudit.auditab4e65fa7969e433
#print axioms AuthorAudit.audit61226b50c5e3b659
#print axioms AuthorAudit.audit7545c13405519e4b
#print axioms AuthorAudit.auditcedbe3fcfef059d5
#print axioms AuthorAudit.audit7a1f9414d4583cdd
#print axioms AuthorAudit.audit4e85b29103db99ef
#print axioms AuthorAudit.auditca6caab6b635e859
#print axioms AuthorAudit.audit221f9efc40640375
#print axioms AuthorAudit.auditb1ff778474775821
#print axioms AuthorAudit.audit64508f909654f60e
#print axioms AuthorAudit.audit315f8d40c37e4099
#print axioms AuthorAudit.audit39ab468a231963db
#print axioms AuthorAudit.audit13058973a578a76b
#print axioms AuthorAudit.auditd59cb318b283c686
#print axioms AuthorAudit.audit22d6d8f3cbdedb65
