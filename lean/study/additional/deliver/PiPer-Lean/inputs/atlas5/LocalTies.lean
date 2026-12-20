import LocalCases
open Finset LocalCert DualRepair RangeCert Fused Sparse Orders Noisy FibreTest
namespace LocalCases
noncomputable section

variable (d b : ℝ)
theorem weak (p : d ≠ 0) : dual (L d d) e 1 := by
  refine ⟨(1/d) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ),fun i => ?_⟩
  change (_ → (1/d) * a (L d d) i = _) ∧ (_ → |(1/d) * a (L d d) i| ≤ 1)
  fin_cases i <;> norm_num [e,Fused.sign,at0,at1,p]
theorem notWeak (p : 0 < d) (q : d < b) : ¬ dual (L d b) e 1 := by
  intro h
  have t := reduce _ _ _ h _ (kernel d b)
  norm_num [slope,outside,e,Fused.sign,Fin.sum_univ_two,abs_of_pos p,abs_of_pos (p.trans q)] at t
  exact (not_le.mpr q) t
theorem noApprox (p : 0 < d) (q : d ≤ b) : ¬ approximate (L d b) e := by
  rintro ⟨u,v,hu,_,lt,w,f,g⟩
  rw [coord,at0] at f
  have z := g 1 (by simp [se])
  rw [at1] at z
  have eval (r : ℝ) : w r = r*w 1 := by
    simpa using w.map_smul r (1:ℝ)
  rw [eval d] at f
  rw [eval b] at z
  have lo := (abs_le.mp f).2
  norm_num [e,Fused.sign] at lo
  have t : 0 < w 1 := by
    by_contra! no
    linarith [mul_nonpos_of_nonneg_of_nonpos p.le no,(abs_le.mp z).1,(abs_le.mp z).2]
  linarith [mul_le_mul_of_nonneg_right q t.le,(abs_le.mp z).2]

theorem bothBad (q : d ≠ 0) : ¬ strictDual (L d b) both := by
  intro h
  have eq := h.1 _ (kernel d b) (by norm_num [both,outside,Fin.sum_univ_two])
  have := congrFun eq 1
  simp [q] at this
theorem okBoth : dual (L 1 1) both 1 := by
  refine ⟨LinearMap.id,fun i => ?_⟩
  fin_cases i <;> norm_num [both,Fused.sign,L,design,basis,Pi.single_apply]
theorem notBoth : ¬ dual (L 1 (5/4)) both 1 := by
  intro h
  have t := reduce _ _ _ h _ (kernel 1 (5/4))
  norm_num [slope,outside,both,Fused.sign,Fin.sum_univ_two,abs_le] at t
theorem approxBoth (c : (1-b)^2 ≤ 1/16) : approximate (L 1 b) both := by
  refine ⟨1/4,0,by norm_num,le_rfl,by norm_num,LinearMap.id,?_,?_⟩
  · rw [sb]
    simp only [norm2,E,Fin.sum_univ_two,LinearMap.id_apply,at0,at1]
    rw [Real.sqrt_le_iff]
    norm_num [both,Fused.sign]
    linarith
  · intro i hi
    simp [sb] at hi
theorem noGram (c : (1-b)^2 ≤ 1/16) : ¬ good (L 1 b) both :=
  fun h => bothBad _ _ one_ne_zero (DualRepair.combine _ _ ⟨h,approxBoth b c⟩)
end
end LocalCases
