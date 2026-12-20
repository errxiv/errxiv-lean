import SignCases
open Atlas Uniform Fibres
namespace Lines
noncomputable section
def tri (C : ℝ) (hc : 1<C) := base ![1,1,1] 1 C 0 hc le_rfl
def equal3 := tri 2 (by norm_num)
def moderate := tri 5 (by norm_num)
def demanding := tri 7 (by norm_num)

theorem strongGood : strong equal3 := by
  apply (Atlas.ratio _).mpr
  intro s hs x hx
  obtain ⟨i,hi⟩ := smallSet (show s.card ≤ 1 from hs)
  have b : M s x ≤ M {i} x := Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => abs_nonneg _)
  have a (j : Fin 3) : x j = x 0 := by
    have t := (kernel ![1,1,1] x).mp hx j
    have c : (![1,1,1] : V 3) j = 1 := by fin_cases j <;> norm_num
    rw [c,one_mul] at t
    exact t
  refine (mul_le_mul_of_nonneg_left b (by norm_num [equal3,tri,base] :
    0 ≤ equal3.C+1)).trans ?_
  simp only [M,Finset.sum_singleton]
  simp_rw [a]
  norm_num [equal3,tri,base]

theorem noD : ¬determined equal3 := by
  intro d
  obtain ⟨i,_,neg⟩ := (Atlas.outside _).mp d ∅ (by simp) ![1,1,1] (inKer _ rfl)
    (by intro e;have w := congrFun e 0;norm_num at w)
  fin_cases i <;> norm_num at neg

theorem moderateFails : ¬strong moderate := by
  intro h
  have z := (Atlas.ratio _).mp h {0} (by simp [moderate,tri,base]) ![1,1,1] (inKer _ rfl)
  norm_num [moderate,tri,base,M,Fin.sum_univ_succ] at z

theorem exactGood : exactL1 demanding :=
  (Atlas.recovery equal3).mpr (Atlas.stableGap equal3 strongGood)

theorem fibre3 (x y : V 3) :
    remove ![1,1,1] y = remove ![1,1,1] x ↔ ∃ t : ℝ, ∀ i, y i = x i + t := by
  rw [← sub_eq_zero,← map_sub,kernel]
  constructor
  · intro h
    refine ⟨y 0 - x 0,?_⟩
    intro i
    have a := h i
    have e : (![1,1,1] : V 3) i = 1 := by fin_cases i <;> norm_num
    rw [e,one_mul,Pi.sub_apply,Pi.sub_apply] at a
    linarith
  · rintro ⟨t,b⟩ i
    have e : (![1,1,1] : V 3) i = 1 := by fin_cases i <;> norm_num
    simp [Pi.sub_apply,e,b]

theorem three (x : V 3) : M Finset.univ x = |x 0|+|x 1|+|x 2| := by
  simp [M,Fin.sum_univ_succ,add_assoc]

theorem moderateGood : minimizers moderate := by
  intro s hs x y hy opt
  obtain ⟨t,ht⟩ := (fibre3 x y).mp hy
  have b : Stability.best (x 0) (x 1) (x 2) t := by
    intro d
    have v := opt (fun i => x i+d) ((fibre3 x _).mpr ⟨d,fun _ => rfl⟩)
    rw [three,three,ht,ht,ht] at v
    exact v
  have b1 : Stability.best (x 1) (x 0) (x 2) t := fun r => by
    unfold Stability.best at b;linarith [b r]
  have b2 : Stability.best (x 2) (x 0) (x 1) t := fun r => by
    unfold Stability.best at b;linarith [b r]
  obtain ⟨i,hi⟩ := smallSet (show s.card ≤ 1 from hs)
  have a : M s x ≤ M {i} x := Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => abs_nonneg _)
  have c := Uniform.split s x
  rw [three] at c
  have htail : |t| ≤ M sᶜ x := by
    simp only [M,Finset.sum_singleton] at a
    change M s x ≤ |x i| at a
    fin_cases i
    · change M s x ≤ |x 0| at a;linarith [Stability.tail _ _ _ _ b]
    · change M s x ≤ |x 1| at a;linarith [Stability.tail _ _ _ _ b1]
    · change M s x ≤ |x 2| at a;linarith [Stability.tail _ _ _ _ b2]
  rw [three,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,ht,ht,ht]
  norm_num [moderate,tri,base];linarith

theorem demandFails : ¬ minimizers demanding := by
  intro h
  let x : V 3 := ![1,1,0]
  let y : V 3 := ![0,0,-1]
  have h2 : x 2 = 0 := rfl
  have y2 : y 2 = -1 := rfl
  have e : remove ![1,1,1] y = remove ![1,1,1] x :=
    (fibre3 _ _).mpr ⟨-1,by intro i;fin_cases i <;> norm_num [x,y]⟩
  have b : ∀ z, remove ![1,1,1] z = remove ![1,1,1] x →
      M Finset.univ y ≤ M Finset.univ z := by
    intro z hz
    obtain ⟨t,ht⟩ := (fibre3 x z).mp hz
    rw [three,three,ht,ht,ht]
    rw [h2,y2];norm_num [x,y];linarith [le_abs_self (1+t),neg_le_abs t,abs_nonneg (1+t)]
  have a := h {0} (by simp [demanding,tri,base]) x y e b
  have v := Uniform.split ({0}:Finset (Fin 3)) x
  rw [three] at a v
  have q : M ({0}:Finset (Fin 3))ᶜ x = 1 := by
    have d : M {0} x = 1 := by simp [M,x]
    rw [d,h2] at v
    norm_num [x] at v ⊢;linarith
  rw [q,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,h2,y2] at a
  norm_num [demanding,tri,base,x,y] at a
end
end Lines
