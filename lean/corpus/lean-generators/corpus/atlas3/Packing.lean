import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Metric Set
namespace Nets
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
def packed (s : Finset H) (ε : ℝ) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y
def covers (s : Finset H) (X : Set H) (ε : ℝ) := ∀ x ∈ X, ∃ y ∈ s, dist x y < ε

theorem volume [FiniteDimensional ℝ H] [Nontrivial H] {s : Finset H} {ε : ℝ} (he : 0 < ε)
    (hn : (s : Set H) ⊆ closedBall 0 1) (hs : packed s ε) :
    (s.card : ℝ) ≤ (1+2/ε)^Module.finrank ℝ H := by
  letI := FiniteDimensional.proper_real H
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.addHaar
  have h : ε/2 > 0 := by positivity
  have dis : (s : Set H).PairwiseDisjoint (fun x => ball x (ε/2)) := by
    intro x hx y hy v
    exact ball_disjoint_ball (by linarith [hs x hx y hy v])
  have sub : (⋃ x ∈ s, ball x (ε/2)) ⊆ ball (0:H) (1+ε/2) := by
    intro z hz
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hz
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle z x 0,mem_closedBall.mp (hn hx)]
  have top := ENNReal.toReal_mono (measure_ball_lt_top.ne) (measure_mono (μ:=μ) sub)
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_ball)] at top
  have u : 0 < 1+ε/2 := by positivity
  simp only [μ,Measure.addHaar_ball _ _ h.le,Measure.addHaar_ball _ _ u.le,
    Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg h.le _),ENNReal.toReal_ofReal (pow_nonneg u.le _)] at top
  have bp : 0 < (μ (ball 0 1)).toReal := ENNReal.toReal_pos
    (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [← mul_assoc] at top
  have lim := (mul_le_mul_iff_of_pos_right bp).mp top
  rw [show 1+2/ε = (1+ε/2)/(ε/2) by field_simp;ring,div_pow,le_div_iff₀ (by positivity)]
  exact lim

omit [NormedSpace ℝ H] in
theorem enlarge {s : Finset H} {ε : ℝ} (he : 0 < ε) (hs : packed s ε)
    {x : H} (h : ∀ y ∈ s, ε ≤ dist x y) [DecidableEq H] :
    x ∉ s ∧ packed (insert x s) ε := by
  refine ⟨fun hx => ?_,?_⟩
  · have t := h x hx
    rw [dist_self] at t
    exact not_le.mpr he t
  intro a ma b mb ne
  rcases Finset.mem_insert.mp ma with rfl|ha <;> rcases Finset.mem_insert.mp mb with rfl|hb
  · exact (ne rfl).elim
  · exact h _ hb
  · rw [dist_comm]
    exact h _ ha
  · exact hs _ ha _ hb ne

theorem net [FiniteDimensional ℝ H] [Nontrivial H] {ε : ℝ} (he : 0 < ε)
    (X : Set H) (hx : X ⊆ closedBall 0 1) :
    ∃ s : Finset H, (s:Set H) ⊆ X ∧ covers s X ε ∧ packed s ε ∧
      (s.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ H := by
  classical
  by_contra no
  have step (n : ℕ) : ∃ s : Finset H, (s:Set H) ⊆ X ∧ packed s ε ∧ s.card=n := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp [packed],rfl⟩
    | succ n ih =>
      obtain ⟨s,ss,ps,cs⟩ := ih
      have nc : ¬covers s X ε := fun c => no ⟨s,ss,c,ps,volume he (ss.trans hx) ps⟩
      unfold covers at nc
      push_neg at nc
      obtain ⟨x,mx,d⟩ := nc
      obtain ⟨ne,pk⟩ := enlarge he ps d
      exact ⟨insert x s,by rw [Finset.coe_insert];exact insert_subset mx ss,pk,
        by rw [Finset.card_insert_of_not_mem ne,cs]⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+2/ε)^Module.finrank ℝ H)
  obtain ⟨s,ss,ps,cs⟩ := step n
  exact not_le.mpr hn (cs ▸ volume he (ss.trans hx) ps)
end
end Nets
