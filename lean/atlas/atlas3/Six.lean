import TailBound
import Lines
open Atlas Uniform Fibres
namespace Six
noncomputable section
abbrev I := Fin 6
def u : V 6 := ![3,2,2,-3,-2,-2]
def B : V 6 →+ V 6 where
  toFun x i := 3*x i-u i*x 0
  map_zero' := by ext; simp
  map_add' := by intros;ext;simp;ring
theorem ci : Continuous B := continuous_pi fun _ =>
  (continuous_const.mul (continuous_apply _)).sub (continuous_const.mul (continuous_apply _))
theorem raw (x : V 6) : B x = 0 ↔ ∀ i, 3*x i = u i*x 0 := by
  rw [funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem kernel (x : V 6) (hx : B x = 0) : ∃ t : ℝ, x = t • u := by
  refine ⟨x 0/3,?_⟩
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  linarith [(raw x).mp hx i]
theorem scale (t : ℝ) : B (t • u) = 0 := by
  rw [raw]
  intro i
  change 3*(t*u i) = u i*(t*3)
  ring
theorem size (i : I) : 2 ≤ |u i| ∧ |u i| ≤ 3 := by
  fin_cases i <;> norm_num [u]
theorem six (f : Fin 6 → ℝ) : ∑ i,f i = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp [Fin.sum_univ_succ]
theorem totals : (∑ i,u i) = 0 ∧ M Finset.univ u = 14 := by
  rw [M,six,six]
  change (3:ℝ)+(2+(2+(-3+(-2+ -2))))=0 ∧
    |(3:ℝ)|+(|2|+(|2|+(|-3|+(|-2|+|-2|))))=14
  norm_num
theorem preserves : Positive.preserves B := by
  intro x hx
  obtain ⟨t,rfl⟩ := kernel x hx
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,totals.1,mul_zero]
theorem mass (t : ℝ) : M Finset.univ (t • u) = 14*|t| := by
  simp only [M,Pi.smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum]
  change |t| *M Finset.univ u = _
  rw [totals.2,mul_comm]
theorem gap (s : Finset I) (hs : s.card ≤ 2) (t : ℝ) (ne : t ≠ 0) :
    M s (t • u) < M sᶜ (t • u) := by
  have b : M s (t • u) ≤ ∑ _i ∈ s, |t| *3 := by
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (size i).2 (abs_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul] at b
  have h := b.trans (mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ 2 by exact_mod_cast hs)
    (by positivity))
  linarith [mass t,Uniform.split s (t • u),abs_pos.mpr ne]
theorem enough : ∀ s : Finset I, s.card ≤ 2 → Robust.minimizers B s (3/2) := by
  intro s hs x y hy opt
  obtain ⟨t,h⟩ := kernel (y-x) (by rw [map_sub,hy,sub_self])
  rw [h,mass]
  have e : y = x+t • u := by rw [← h];abel
  have b := Uniform.nonneg sᶜ x
  by_cases ht : t = 0
  · rw [ht,abs_zero];norm_num;linarith
  have q := Shrink.tail x (t • u) s (2*|t|) (by positivity) (by
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (size i).1 (abs_nonneg _))
    (gap s hs t ht) (by
      intro r
      rw [← e]
      apply opt
      rw [smul_smul,map_add,scale,add_zero])
  norm_num
  linarith
theorem notEnough : ¬ (∀ s : Finset I, s.card ≤ 2 → NSP B s (3/2)) := by
  intro h
  let s : Finset I := {0,3}
  have e : M s u = 6 := by
    rw [M,Finset.sum_pair (by decide : (0:I) ≠ 3)]
    change |(3:ℝ)|+|-3|=6
    norm_num
  have a := h s (by change ({0,3}:Finset I).card ≤ 2;decide) u
    (by simpa using scale 1)
  linarith [Uniform.split s u,totals.2]
end
end Six
