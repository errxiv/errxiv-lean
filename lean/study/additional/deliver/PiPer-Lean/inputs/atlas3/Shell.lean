import Rearrange
open Uniform Orders
namespace Noisy
noncomputable section
variable {I H : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem cone (s : Finset I) (x y : I → ℝ) (cost : M Finset.univ y ≤ M Finset.univ x) :
    M sᶜ (y-x) ≤ M s (y-x)+2*M sᶜ x := by
  have a : M s x ≤ M s y + M s (y-x) := by
    unfold M
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa using abs_sub (y i) (y i-x i)
  have b : M sᶜ (y-x) ≤ M sᶜ y + M sᶜ x := by
    unfold M
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub (y i) (x i)
  linarith [Uniform.split s x,Uniform.split s y]

def norm2 (s : Finset I) (x : I → ℝ) := Real.sqrt (E x s)
omit [Fintype I] [DecidableEq I] in
theorem energy (s : Finset I) (x : I → ℝ) : 0 ≤ E x s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
omit [Fintype I] [DecidableEq I] in
theorem square (s : Finset I) (x : I → ℝ) : (norm2 s x)^2 = E x s := Real.sq_sqrt (energy s x)
omit [Fintype I] [DecidableEq I] in
theorem nonneg (s : Finset I) (x : I → ℝ) : 0 ≤ norm2 s x := Real.sqrt_nonneg _

omit [Fintype I] [DecidableEq I] in
theorem inside (x : I → ℝ) (s u : Finset I) (sub : s ⊆ u) (K : ℝ) (pos : 0 ≤ K)
    (cs : (s.card:ℝ) ≤ K^2) : M s x ≤ K*norm2 u x := by
  have e : E x s ≤ E x u := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg pos (nonneg _ _))
  rw [mul_pow,square]
  exact (sumMass _ _).trans (mul_le_mul cs e (energy _ _) (sq_nonneg _))

theorem select (s : Finset I) (x : I → ℝ) (m : ℕ) (hm : 0 < m) (mn : m ≤ Fintype.card I) :
    ∃ u : Finset I, s ⊆ u ∧ u.card ≤ s.card+m ∧
      ∃ L : ℝ, 0 ≤ L ∧ L + M uᶜ x ≤ M sᶜ x ∧ ∀ i ∈ uᶜ, |x i| ≤ L/m := by
  let y := Hard.cut sᶜ x
  obtain ⟨t,ht,b⟩ := Hard.existsLargest y m mn
  refine ⟨s ∪ t,Finset.subset_union_left,by rw [←ht];exact Finset.card_union_le _ _,M t y,Uniform.nonneg _ _,?_,?_⟩
  · have eq : M Finset.univ y = M sᶜ x := by
      rw [← Uniform.split s]
      have z : M s y = 0 := Finset.sum_eq_zero fun i hi => by simp [y,Hard.cut,hi]
      rw [z,zero_add]
      exact Finset.sum_congr rfl fun i hi => by simp only [y,Hard.cut,if_pos hi]
    rw [← eq,← Uniform.split t y]
    apply add_le_add le_rfl
    have z : M (s ∪ t)ᶜ x = M (s ∪ t)ᶜ y := by
      apply Finset.sum_congr rfl
      intro i hi
      have n : i ∉ s := fun u => Finset.mem_compl.mp hi (Finset.mem_union.mpr (Or.inl u))
      simp [y,Hard.cut,n]
    rw [z]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_compl.mpr (fun u => Finset.mem_compl.mp hi (Finset.mem_union.mpr (Or.inr u))))
      (fun _ _ _ => abs_nonneg _)
  intro i hi
  obtain ⟨is,it⟩ := not_or.mp (fun z => Finset.mem_compl.mp hi (Finset.mem_union.mpr z))
  have v := Finset.sum_le_sum (s:=t) (fun j hj => b j hj i it)
  rw [Finset.sum_const,nsmul_eq_mul,ht] at v
  have z : |y i| = |x i| := by simp [y,Hard.cut,is]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < m),mul_comm,←z]
  exact v

theorem residual (a : I → H) (x : I → ℝ) (s : Finset I) {m : ℕ} (hm : 0 < m)
    (mn : m ≤ Fintype.card I) (D B : ℝ) (hd : 0 < D) (hb : 0 ≤ B)
    (eq : (m:ℝ)=D^2) (b : globalUpper a m (B^2)) :
    ∃ u : Finset I, s ⊆ u ∧ u.card ≤ s.card+m ∧
      norm2 uᶜ x ≤ M sᶜ x / (2*D) ∧ ‖W a x uᶜ‖ ≤ B*(M sᶜ x / D) := by
  obtain ⟨u,su,cu,L,hL,hM,cap⟩ := select s x m hm mn
  have lm : M uᶜ x ≤ M sᶜ x := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_compl.mpr (fun c => Finset.mem_compl.mp hi (su c)))
    (fun _ _ _ => abs_nonneg _)
  have pos := Uniform.nonneg sᶜ x
  have q := div_nonneg pos (Nat.cast_nonneg m)
  have ep : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨u,su,cu,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [square,div_pow,mul_pow,←eq]
    calc
      _ ≤ ∑ i ∈ uᶜ,(L / m)*|x i| := Finset.sum_le_sum fun i hi => by
        rw [← sq_abs,sq];exact mul_le_mul_of_nonneg_right (cap _ hi) (abs_nonneg _)
      _ = L/m*M uᶜ x := by rw [← Finset.mul_sum];rfl
      _ ≤ L/m*(M sᶜ x-L) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL ep.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div,← div_div,div_le_div_iff_of_pos_right ep]
        nlinarith [sq_nonneg (M sᶜ x-2*L)]
  · have h0 := Uniform.nonneg uᶜ x
    have cap' : ∀ i ∈ uᶜ, |x i| ≤ M sᶜ x/m :=
      fun i hi => (cap i hi).trans (div_le_div_of_nonneg_right (by linarith) ep.le)
    have z := transfer a b hm mn x uᶜ _ (B*D) q (mul_nonneg hb hd.le)
      (by rw [mul_pow,←eq]) cap' (by rw [div_mul_cancel₀ _ ep.ne'];exact lm)
    exact z.trans (by rw [eq,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) hd];ring_nf;exact le_rfl)
end
end Noisy
