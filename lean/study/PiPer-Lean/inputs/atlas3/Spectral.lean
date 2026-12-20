import Growth

namespace Orders
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def globalUpper (a : I → H) (n : ℕ) (u : ℝ) :=
  ∀ s : Finset I, s.card ≤ n → ∀ x, ‖W a x s‖^2 ≤ u*E x s
def restrictedLower (a : I → H) (k : ℕ) (l : ℝ) :=
  ∀ s : Finset I, s.card ≤ k → ∀ x, l*E x s ≤ ‖W a x s‖^2
def certificate (a : I → H) (k n : ℕ) (q : ℝ) :=
  ∃ l u, restrictedLower a k l ∧ globalUpper a n u ∧ q*u < 2*l

theorem repair {a : I → H} {k m n : ℕ} {q δ : ℝ}
    (hm : 2 ≤ m) (km : k ≤ m) (mn : m ≤ n) (hq : 0 < q) (q2 : q < 2)
    (hd : 0 ≤ δ) (hr : RIP a m δ)
    (thr : δ < (2-q)/(2-q + 2*q*((n:ℝ)/m))) :
    certificate a k n q := by
  refine ⟨1-δ,1+(2*(n:ℝ)/m-1)*δ,?_,?_,?_⟩
  · intro s hs x
    have lo := (abs_le.mp (hr s (hs.trans km) x)).1
    unfold gap at lo
    linarith
  · intro s hs x
    have hi := (abs_le.mp (global hm hr hd n mn s hs x)).2
    unfold gap at hi
    linarith
  · have pos : 0 < 2-q + 2*q*((n:ℝ)/m) :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr q2) (by positivity)
    rw [lt_div_iff₀ pos] at thr
    simp only [div_eq_mul_inv] at thr ⊢
    linarith

theorem printed {a : I → H} {k m n : ℕ} {q δ : ℝ}
    (hm : 2 ≤ m) (km : k ≤ m) (mn : m ≤ n) (hq : 0 < q) (q2 : q < 2)
    (hd : 0 ≤ δ) (hr : RIP a m δ)
    (thr : δ < (2-q)/(2 + 2*q*((n:ℝ)/m))) :
    certificate a k n q := by
  apply repair hm km mn hq q2 hd hr
  have pos : 0 < 2-q + 2*q*((n:ℝ)/m) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr q2) (by positivity)
  exact thr.trans_le (div_le_div_of_nonneg_left (sub_nonneg.mpr q2.le) pos (by linarith))

theorem halfFirst (r : ℝ) (h : 0 ≤ r) :
    (2-1/2)/(2 + 2*(1/2)*r) = 3/(4+2*r) := by
  field_simp
  ring
theorem halfSecond (r : ℝ) (h : 0 ≤ r) :
    (2-1/2)/(2 + (1/2)*r) = 3/(4+r) := by
  field_simp
  ring

theorem spectralInterval (q l u : ℝ) (hl : 0 < l) (hu : 0 < u) :
    q*u < 2*l ↔ ∃ μ : ℝ, q/(2*l) < μ ∧ μ < 1/u := by
  have e : q*u < 2*l ↔ q/(2*l) < 1/u := by
    rw [div_lt_div_iff₀ (by positivity : 0 < 2*l) hu,one_mul]
  exact e.trans ⟨exists_between,fun ⟨_,a,b⟩ => a.trans b⟩

def copies : Fin 5 → ℝ := fun _ => 1
theorem single (s : Finset (Fin 5)) (hs : s.card ≤ 1) (x : Fin 5 → ℝ) :
    ‖W copies x s‖^2 = E x s := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,W,E]
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (le_antisymm hs (Finset.card_pos.mpr h))
    simp [hi,W,E,copies,Real.norm_eq_abs]

theorem exactOne : RIP copies 1 0 := by
  intro s hs x
  rw [gap,single s hs x,sub_self,abs_zero,zero_mul]
theorem exactFive : IsLeast {u | globalUpper copies 5 u} 5 := by
  constructor
  · intro s hs x
    let v := ∑ i ∈ s, x i
    have le : 0 ≤ ∑ i ∈ s, (5*x i-v)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have z : ∑ i ∈ s,(5*x i-v)^2 = 25*E x s-10*v*v+s.card*v^2 := by
      rw [Finset.sum_congr (g:=fun i => 25*(x i)^2-10*v*x i+v^2) rfl (by intros;ring),
        Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
        Finset.sum_const,nsmul_eq_mul]
      rfl
    rw [z] at le
    have u : (s.card:ℝ)*v^2 ≤ 5*v^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg v)
    simp only [W,copies,smul_eq_mul,mul_one,Real.norm_eq_abs,sq_abs]
    change v^2 ≤ 5*E x s
    linarith
  · intro u h
    have e := h Finset.univ (by simp) (fun _ => 1)
    norm_num [W,E,copies,Real.norm_eq_abs] at e
    linarith

theorem exactRestricted : IsGreatest {l | restrictedLower copies 1 l} 1 := by
  constructor
  · intro s hs x;rw [single s hs,one_mul]
  · intro l h
    have e := h {0} (by simp) (fun _ => 1)
    simpa [W,E,copies] using e

theorem failureOne :
    2*1 < (5:ℕ) ∧ 0 < (1/10:ℝ) ∧ (1/10:ℝ) < 1 ∧ RIP copies 1 (1/10) ∧
    (1/10:ℝ) < (2-1/2)/(2 + 2*(1/2)*(5/1)) ∧
    (1/10:ℝ) < 3/(4+2*(5/1)) ∧ ¬certificate copies 1 5 (1/2) := by
  refine ⟨by decide,by norm_num,by norm_num,?_,by norm_num,by norm_num,?_⟩
  · intro s hs x
    rw [gap,single s hs,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rintro ⟨l,u,lo,hi,z⟩
    have a : l ≤ 1 := exactRestricted.2 lo
    have b : 5 ≤ u := exactFive.2 hi
    linarith
end
end Orders
