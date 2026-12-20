import Six
open Atlas Fibres
namespace Six
noncomputable section

def heavy (i : I) : Bool := i = 0 || i = 3
def sg (i : I) : ℝ := if i.val < 3 then 1 else -1
def G (i j : I) : ℝ := if i=j then 0 else
  -(sg i*sg j)*(if heavy i || heavy j then 3/11 else 2/33)
theorem symmetric (i j : I) : G i j = G j i := by
  by_cases e : i=j
  · rw [e]
  · simp only [G,if_neg e,if_neg (Ne.symm e),mul_comm (sg i),Bool.or_comm (heavy i)]
theorem maxG (i j : I) : |G i j| ≤ 3/11 := by
  unfold G sg
  split_ifs <;> norm_num [abs_div]

theorem relation (i : I) : u i = - ∑ j, G i j * u j := by
  rw [six]
  have a : u 0 = 3 := rfl
  have b : u 1 = 2 := rfl
  have c : u 2 = 2 := rfl
  have d : u 3 = -3 := rfl
  have e : u 4 = -2 := rfl
  have f : u 5 = -2 := rfl
  rw [a,b,c,d,e,f]
  fin_cases i <;> simp +decide only [G,sg,heavy,if_true,if_false] <;> norm_num [u]

def compatibleCase : Model 6 (V 6) where
  A := B
  k := 2
  μ := 3/11
  C := 3/2
  G := G
  diag := by simp [G]
  symm := symmetric
  positive := by norm_num
  nonneg := by norm_num
def smallCase : Model 6 (V 6) := {compatibleCase with
  μ := 1/4, G := fun _ _ => 0, diag := by simp, symm := by simp, nonneg := by norm_num}

theorem comp : compatible compatibleCase := by
  intro x hx i
  obtain ⟨t,rfl⟩ := kernel x hx
  change t*u i = -∑ j, G i j * (t*u j)
  calc
    _ = t * (-∑ j,G i j*u j) := congrArg (fun v => t*v) (relation i)
    _ = _ := by
      rw [mul_neg,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intros;ring

theorem compMu : coherence compatibleCase := fun i j _ => maxG i j
theorem sizeRoom : room compatibleCase := by norm_num [room,compatibleCase]
theorem sizeSmall : small smallCase := by norm_num [small,smallCase,compatibleCase]
theorem smallMu : coherence smallCase := fun _ _ _ => by norm_num [smallCase]
theorem smallLower : lower smallCase := by
  intro x hx hn
  obtain ⟨t,rfl⟩ := kernel x hx
  have nz : t ≠ 0 := by intro e;rw [e,zero_smul] at hn;exact hn rfl
  have all : ∀ i, (t • u) i ≠ 0 := by
    intro i
    change t*u i ≠ 0
    exact mul_ne_zero nz (abs_pos.mp (lt_of_lt_of_le (by norm_num) (size i).1))
  rw [Lines.full _ all]
  norm_num [smallCase]
theorem exact : exactL1 compatibleCase :=
  Fibres.continuousRule compatibleCase ci enough
theorem det : determined compatibleCase :=
  (Atlas.posUnique compatibleCase preserves).mp (Atlas.restrict _ (Atlas.positiveTarget _ exact))
end
end Six
