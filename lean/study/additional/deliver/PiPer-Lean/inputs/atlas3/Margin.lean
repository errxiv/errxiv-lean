import Chain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open Metric Set Sparse
namespace SmallP
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)
abbrev addMap := A.toLinearMap.toAddMonoidHom
def spark := Chain.noShortKernel (addMap A) k
def injective := Chain.injectiveSparse (addMap A) k
def directions := {x : I → ℝ | ‖x‖ = 1 ∧ A x = 0}
def buffered (s : Set (I → ℝ)) (k : ℕ) :=
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, ∃ t : Finset I, 2*k < t.card ∧ ∀ i ∈ t, c ≤ |x i|
def margin := buffered (directions A) k

omit [DecidableEq I] in
theorem compactDirections : IsCompact (directions A) := by
  letI := FiniteDimensional.proper_real (I → ℝ)
  have e : directions A = sphere 0 1 ∩ A ⁻¹' {0} := by ext;simp [directions,mem_sphere]
  rw [e]
  exact (isCompact_sphere _ _).inter_right (isClosed_singleton.preimage A.continuous)

omit [DecidableEq I] in
theorem uniformMargin : spark A k → margin A k := by
  intro h
  refine (compactDirections A).induction_on (p:=fun s => buffered s k)
    ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro s t sub ⟨c,hc,b⟩
    exact ⟨c,hc,fun x hx => b x (sub hx)⟩
  · rintro s t ⟨c,hc,b⟩ ⟨d,hd,u⟩
    refine ⟨min c d,lt_min hc hd,?_⟩
    rintro x (hx|hx)
    · obtain ⟨v,hv,he⟩ := b x hx
      exact ⟨v,hv,fun i hi => (min_le_left _ _).trans (he i hi)⟩
    · obtain ⟨v,hv,he⟩ := u x hx
      exact ⟨v,hv,fun i hi => (min_le_right _ _).trans (he i hi)⟩
  · intro x hx
    have ne : x ≠ 0 := by intro e;have t := hx.1;rw [e,norm_zero] at t;norm_num at t
    have wide : 2*k < (supp x).card := h x hx.2 ne
    obtain ⟨i,hi,mi⟩ := (supp x).exists_min_image (fun j => |x j|)
      (Finset.card_pos.mp (by omega))
    have p := half_pos (abs_pos.mpr ((Sparse.mem x i).mp hi))
    refine ⟨ball x (|x i|/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),
      |x i|/2,p,?_⟩
    intro y hy
    refine ⟨supp x,wide,?_⟩
    intro j hj
    have b := (norm_le_pi_norm (y-x) j).trans_lt (show ‖y-x‖ < |x i|/2 by
      rw [← dist_eq_norm];exact hy)
    rw [Pi.sub_apply,Real.norm_eq_abs] at b
    have m : |x i| ≤ |x j| := mi j hj
    linarith [abs_sub_abs_le_abs_sub (x j) (y j),abs_sub_comm (y j) (x j)]

omit [DecidableEq I] in
theorem marginBack : margin A k → spark A k := by
  rintro ⟨c,hc,h⟩ x hx hn
  have e : A x = 0 := hx
  have p := norm_pos_iff.mpr hn
  obtain ⟨t,ht,large⟩ := h (‖x‖⁻¹ • x) (by
    change ‖‖x‖⁻¹ • x‖ = 1 ∧ A _ = 0
    simp [norm_smul,abs_of_pos p,inv_mul_cancel₀ p.ne',e])
  apply ht.trans_le
  apply Finset.card_le_card
  intro i hi
  rw [Sparse.mem]
  intro z
  have w := large i hi
  simp [z] at w
  exact (not_le.mpr hc) w

theorem sparkRule : spark A k ↔ injective A k := (Chain.sparkRule _ _).symm
end
end SmallP
