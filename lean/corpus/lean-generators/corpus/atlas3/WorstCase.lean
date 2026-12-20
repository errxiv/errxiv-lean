import Extremal
namespace Orders
noncomputable section
structure Params where
  n : ℕ
  k : ℕ
  m : ℕ
  q : ℝ
  δ : ℝ
  k2 : 2 ≤ k
  km : k ≤ m
  mn : m ≤ n
  q0 : 0 < q
  q2 : q < 2
  d0 : 0 ≤ δ
  d1 : δ < 1
variable (p : Params)
abbrev System := Fin p.n → Space (Fin p.n)
def below := p.δ < (2-p.q)/(2-p.q+2*p.q*((p.n:ℝ)/p.m))
def lower := 1-p.δ
def upper := 1+(2*(p.n:ℝ)/p.m-1)*p.δ
def gapTest := p.q*upper p < 2*lower p
def interval := ∃ μ : ℝ, p.q/(2*lower p) < μ ∧ μ < 1/upper p
def witness := certificate (extremum p.n p.m p.δ) p.k p.n p.q
def pointwise := ∀ a : System p, RIP a p.m p.δ → certificate a p.k p.n p.q
def uniform := ∃ l u : ℝ, p.q*u < 2*l ∧ ∀ a : System p, RIP a p.m p.δ →
  restrictedLower a p.k l ∧ globalUpper a p.n u

theorem scalarRule : below p ↔ gapTest p := by
  have h := p.q0
  have e : 0 < 2-p.q+2*p.q*((p.n:ℝ)/p.m) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr p.q2) (by positivity)
  rw [below,lt_div_iff₀ e,gapTest,lower,upper]
  simp only [div_eq_mul_inv]
  constructor <;> intro t <;> linarith

theorem intervalRule : gapTest p ↔ interval p := by
  have pos := lt_of_lt_of_le (by decide : 0 < 2) (p.k2.trans p.km)
  have m : (0:ℝ) < p.m := by exact_mod_cast pos
  have h : (p.m:ℝ) ≤ p.n := by exact_mod_cast p.mn
  have c : (0:ℝ) ≤ 2*(p.n:ℝ)/p.m-1 := sub_nonneg.mpr (by rw [le_div_iff₀ m];linarith)
  exact spectralInterval p.q _ _ (sub_pos.mpr p.d1)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg c p.d0))

theorem worstRule : witness p → gapTest p := by
  rintro ⟨l,u,lo,hi,g⟩
  have hn := (p.k2.trans p.km).trans p.mn
  have ha := sub_nonneg.mpr p.d1.le
  have hh := p.d0
  have hb : 0 ≤ 2*p.δ/(p.m:ℝ) := by positivity
  have a := necessaryLower hn p.k2 ha hb lo
  have b := necessaryUpper (by omega) ha hb hi
  have r := mul_le_mul_of_nonneg_left b p.q0.le
  unfold gapTest upper lower
  simp only [div_eq_mul_inv] at r ⊢
  linarith

theorem uniformRule : gapTest p → uniform p := by
  intro gap'
  refine ⟨lower p,upper p,gap',?_⟩
  intro a h
  constructor
  · intro s hs x
    have e := (abs_le.mp (h s (hs.trans p.km) x)).1
    unfold gap at e
    unfold lower
    linarith
  · intro s hs x
    have e := (abs_le.mp (global (p.k2.trans p.km) h p.d0 _ p.mn s hs x)).2
    unfold gap at e
    unfold upper
    linarith

theorem specializeRule : uniform p → pointwise p := by
  rintro ⟨l,u,g,v⟩ a ha
  exact ⟨l,u,(v a ha).1,(v a ha).2,g⟩

theorem testRule : pointwise p → witness p := by
  intro h
  exact h _ (admissible _ (lt_of_lt_of_le (by decide : 0 < 2) (p.k2.trans p.km)) p.d0 p.d1.le)

theorem iffUniform : pointwise p ↔ below p := by
  rw [scalarRule]
  exact ⟨fun h => worstRule p (testRule p h),fun h => specializeRule p (uniformRule p h)⟩
end
end Orders
