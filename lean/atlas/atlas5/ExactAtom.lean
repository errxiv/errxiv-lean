import HalfNoise
open Filter Topology MeasureTheory
namespace ExactAtom
noncomputable section
variable {Ω E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Ω → E →L[ℝ] F)
def error (i : Ω) (x : E) := ‖A i x‖^2 - ‖x‖^2
def point := ∀ x : E, ∃ i, error A i x = 0
def common := ∃ i, ∀ x : E, error A i x = 0
theorem parallel (i : Ω) (x y : E) (t : ℝ) :
    error A i (x + t • y) + error A i (x - t • y) =
       2 * error A i x + 2 * t^2 * error A i y := by
  simp only [error,map_add,map_sub,map_smul,norm_add_sq_real,norm_sub_sq_real,
     norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring
theorem escape (h : ¬ common A) (S : Finset Ω) :
    ∃ x : E, ∀ i ∈ S, error A i x ≠ 0 := by
  classical
  unfold common at h
  push_neg at h
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases e : error A i x = 0
    · obtain ⟨y,hy⟩ := h i
      have keep : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ S, error A j (x+t • y) ≠ 0 ∧ error A j (x-t • y) ≠ 0 := by
        apply (eventually_all_finset S).mpr
        intro j hj
        have a : ContinuousAt (fun t : ℝ => error A j (x+t • y)) 0 := by unfold error;fun_prop
        have b : ContinuousAt (fun t : ℝ => error A j (x-t • y)) 0 := by unfold error;fun_prop
        exact (a.eventually_ne (by simpa using hx j hj)).and (b.eventually_ne (by simpa using hx j hj))
      have ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
      obtain ⟨t,ht,q⟩ := (ne.and (keep.filter_mono nhdsWithin_le_nhds)).exists
      by_cases p : error A i (x+t • y) = 0
      · refine ⟨x-t • y,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|b
        · intro z
          have c := parallel A j x y t
          rw [p,z,e,add_zero,mul_zero,zero_add] at c
          exact (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht)) hy) c.symm
        exact (q j b).2
      · refine ⟨x+t • y,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|b
        · exact p
        exact (q j b).1
    · refine ⟨x,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|b
      · exact e
      exact hx j b

theorem collapse [Fintype Ω] : point A ↔ common A := by
  constructor
  · intro h
    by_contra e
    obtain ⟨x,n⟩ := escape A e Finset.univ
    obtain ⟨i,eq⟩ := h x
    exact n i (Finset.mem_univ _) eq
  · rintro ⟨i,h⟩ x
    exact ⟨i,h x⟩
theorem rank [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : common A) :
    Module.finrank ℝ E ≤ Module.finrank ℝ F := by
  obtain ⟨i,hi⟩ := h
  apply LinearMap.finrank_le_finrank_of_injective (f := (A i).toLinearMap)
  intro x y hxy
  change A i x = A i y at hxy
  have b := hi (x-y)
  rw [error,map_sub,hxy,sub_self,norm_zero] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
end
end ExactAtom
