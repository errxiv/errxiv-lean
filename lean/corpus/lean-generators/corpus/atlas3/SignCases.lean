import Lines
open Atlas Uniform Fibres
namespace Lines
noncomputable section
theorem four (f : Fin 4 → ℝ) : (∑ i,f i) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]
def positiveOnly := base ![1,1] 1 2 0 (by norm_num) le_rfl
theorem goodC : constrained positiveOnly := by
  intro s hs x hx y hy pos ne
  have w : remove ![1,1] (y-x) = 0 := by
    change remove ![1,1] y = remove ![1,1] x at hy
    rw [map_sub,hy,sub_self]
  have same (i : Fin 2) : y i - x i = y 0 - x 0 := by
    have a := (kernel ![1,1] _).mp w i
    fin_cases i
    · rfl
    · simpa using a
  have ex : ∃ i : Fin 2, i ∉ s := by
    obtain ⟨j,hj⟩ := smallSet (show s.card ≤ 1 from hs)
    by_cases a : (0:Fin 2) = j
    · exact ⟨1,fun h => (by decide : (1:Fin 2) ≠ 0) ((Finset.mem_singleton.mp (hj h)).trans a.symm)⟩
    · exact ⟨0,fun h => a (Finset.mem_singleton.mp (hj h))⟩
  obtain ⟨i,hi⟩ := ex
  have nz := positive _ _ w (sub_ne_zero.mpr ne)
  rw [Pi.sub_apply] at nz
  have z := same i
  rw [hx.2 i hi] at z
  have p : 0 < y 0 - x 0 := lt_of_le_of_ne (by linarith [pos i]) (Ne.symm nz)
  unfold Positive.cost
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  rw [abs_of_nonneg (hx.1 j),abs_of_nonneg (pos j)]
  linarith [same j]
theorem badF : ¬free positiveOnly := by
  intro h
  have a := (Atlas.signed _).mp h {0} (by simp [positiveOnly,base]) ![-1,-1]
    ((kernel ![1,1] _).mpr (by intro i;fin_cases i <;> norm_num))
    (by intro z;have b := congrFun z 0;norm_num at b)
  norm_num [Fin.sum_univ_succ] at a

def positiveID := base ![1,1,-1,-4] 1 2 0 (by norm_num) le_rfl
theorem goodD : determined positiveID := by
  apply (Atlas.outside _).mpr
  intro s hs x hx ne
  obtain ⟨j,hj⟩ := smallSet (show s.card ≤ 1 from hs)
  have outside (i : Fin 4) (e : i ≠ j) : i ∉ s := fun h => e (Finset.mem_singleton.mp (hj h))
  have z : x 0 ≠ 0 := positive ![1,1,-1,-4] _ hx ne
  have v := (kernel ![1,1,-1,-4] x).mp hx
  rcases lt_or_gt_of_ne z with neg|pos
  · by_cases a : (0:Fin 4) = j
    · exact ⟨1,outside 1 (by rw [← a];decide),by simpa [v 1] using neg⟩
    · exact ⟨0,outside 0 a,neg⟩
  · by_cases a : (2:Fin 4) = j
    · refine ⟨3,outside 3 (by rw [← a];decide),?_⟩
      rw [v 3];change -4 * x 0 < 0;linarith
    · refine ⟨2,outside 2 a,?_⟩
      rw [v 2];change -1 * x 0 < 0;linarith
theorem badDF : ¬free positiveID := by
  intro h
  have a := (Atlas.signed _).mp h {3} (by simp [positiveID,base]) ![1,1,-1,-4]
    (inKer _ rfl) (by intro e;have b := congrFun e 0;norm_num at b)
  rw [four] at a
  simp only [Finset.mem_singleton] at a
  norm_num [show (2:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 3 by decide] at a
  change 0 < (1:ℝ)+(1+(|-1|+ -4)) at a
  norm_num at a

def massOnly := base ![1,1,1,-2] 2 2 0 (by norm_num) le_rfl
theorem noID : ¬injective massOnly := by
  intro h
  have t := (Atlas.kernel _).mp h ![1,1,1,-2] (inKer _ rfl)
    (by intro e;have b := congrFun e 0;norm_num at b)
  norm_num [massOnly,base,full ![1,1,1,-2] (by intro i;fin_cases i <;> norm_num)] at t

theorem goodF : free massOnly := by
  apply (Atlas.signed _).mpr
  intro s hs x hx ne
  have z := positive ![1,1,1,-2] x hx ne
  have w := (kernel ![1,1,1,-2] x).mp hx
  have v1 : x 1 = x 0 := by simpa using w 1
  have v2 : x 2 = x 0 := by simpa using w 2
  have v3 : x 3 = -2*x 0 := by simpa using w 3
  rcases lt_or_gt_of_ne z with neg|pos
  · have each (i : Fin 4) : |x i| + (if i ∈ s then 2*x 0 else 0) ≤
        if i ∈ s then x i else |x i| := by
      by_cases b : i ∈ s
      · simp only [if_pos b]
        have b' : x 0 ≤ x i := by
          fin_cases i <;> first | exact le_rfl | exact v1.ge | exact v2.ge | exact le_trans (show x 0 ≤ -2*x 0 by linarith) v3.ge
        rw [abs_eq_max_neg]
        rcases le_total (x i) (-x i) with le|le
        · rw [max_eq_right le];linarith
        · rw [max_eq_left le];linarith
      · simp [b]
    have e := Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at e
    have h : (s.card:ℝ) ≤ 2 := by exact_mod_cast (show s.card ≤ 2 from hs)
    have tot : (∑ i, |x i|) = -5*x 0 := by
      norm_num [four,v1,v2,v3,abs_mul,abs_of_neg neg];ring
    linarith [mul_le_mul_of_nonpos_right h neg.le]
  · have g (i : Fin 4) : x i ≤ if i ∈ s then x i else |x i| := by split <;> simp [le_abs_self]
    apply lt_of_lt_of_le _ (Finset.sum_le_sum (s:=Finset.univ) fun i _ => g i)
    norm_num [four,v1,v2,v3];linarith
end
end Lines
