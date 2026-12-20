import Sources

namespace Sources
open Atlas Uniform
noncomputable section
def uneven : V := fun i => if i = 0 then 1 else if i = 1 then 1/2 else if i = 2 then -1 else -(1/2)
def alt : Model 4 V := {baseFrame true with A := line uneven}

theorem unevenKer : alt.A uneven = 0 :=
  (ker _ _).mpr fun _ => by simp [uneven]
theorem unevenNe : uneven ≠ 0 := by
  intro z
  have e := congrFun z 0
  norm_num [uneven] at e
theorem unevenNeg (x : V) (e : alt.A x = 0) (ne : x ≠ 0) :
    1 < (Cross.negs x).card ∧ Sparse.supp x = Finset.univ := by
  have h := (ker uneven x).mp e
  have a : x 0 ≠ 0 := by
    intro eq
    apply ne
    funext i
    rw [h i,eq,mul_zero]
    rfl
  have h1 : x 1 = 1/2*x 0 := by simpa [uneven] using h 1
  have h2 : x 2 = -x 0 := by simpa [uneven] using h 2
  have h3 : x 3 = -(1/2)*x 0 := by simpa [uneven] using h 3
  constructor
  · rcases lt_or_gt_of_ne a with lo|hi
    · have sub : ({0,1} : Finset (Fin 4)) ⊆ Cross.negs x := by
        intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> simp [Cross.negs] <;> linarith
      exact lt_of_lt_of_le (by decide) (Finset.card_le_card sub)
    · have sub : ({2,3} : Finset (Fin 4)) ⊆ Cross.negs x := by
        intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> simp [Cross.negs] <;> linarith
      exact lt_of_lt_of_le (by decide) (Finset.card_le_card sub)
  · apply Finset.eq_univ_of_forall
    simp only [Sparse.mem]
    rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_two]
    change x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0
    exact ⟨a,fun e => a (by linarith),fun e => a (by linarith),fun e => a (by linarith)⟩

theorem alternativeStrong : small alt ∧ room alt ∧ Positive.preserves alt.A ∧
    coherence alt ∧ lower alt ∧ determined alt ∧ ¬ strong alt := by
  have s : small alt := baseSmall true
  refine ⟨s,smallRoom _ s,?_,frameMu true 3 (by norm_num),?_,?_,?_⟩
  · intro x e
    have h := (ker uneven x).mp e
    rw [Finset.sum_congr rfl (fun i _ => h i),← Finset.sum_mul]
    have t : ∑ i, uneven i = 0 := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
      change uneven 0 + (uneven 1 + (uneven 2 + uneven 3)) = 0
      change (1:ℝ) + (1/2 + (-1 + -(1/2))) = 0
      norm_num
    rw [t,zero_mul]
  · intro x e ne
    rw [(unevenNeg x e ne).2]
    norm_num [alt,baseFrame,frame]
  · exact (count _).mp (fun x e ne => (unevenNeg x e ne).1)
  · intro hs
    have q := (ratio _).mp hs {0} (by simp [alt,baseFrame,frame]) uneven unevenKer
    unfold M at q
    rw [Finset.sum_singleton,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two] at q
    change (3+1:ℝ)*|1| ≤ |1|+(|1/2|+(|-1|+|-(1/2)|)) at q
    norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at q
end
end Sources
