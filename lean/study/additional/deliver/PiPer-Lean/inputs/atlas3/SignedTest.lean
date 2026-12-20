import Demix
namespace FibreTest
noncomputable section
open Fused OnePoint
variable {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F]
def slope (x h : I → ℝ) := ∑ i, sign (x i)*h i
def outside (x h : I → ℝ) := ∑ i, if x i = 0 then |h i| else 0
def size (x h : I → ℝ) := 1 + ∑ i, |h i|/|x i|
def test (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) :=
  ∀ h, A h = 0 → h ≠ 0 → |slope x h| < outside x h
def weakTest (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) :=
  ∀ h, A h = 0 → |slope x h| ≤ outside x h
def least (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) :=
  ∀ y, A y = A x → mass x ≤ mass y
theorem sizePos (x h : I → ℝ) : 0 < size x h :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => by positivity)
theorem exactStep (x h : I → ℝ) (r : ℝ)
    (b : ∀ i, x i ≠ 0 → |h i| ≤ r*|x i|) :
    mass (r • x+h) = r*mass x + slope x h + outside x h := by
  unfold slope mass outside
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases lt_trichotomy (x i) 0 with q|q|q
  · have g := b i q.ne
    rw [abs_of_neg q] at g
    have n : r*x i+h i ≤ 0 := by linarith [le_abs_self (h i)]
    rw [abs_of_nonpos n,if_neg q.ne,sign,if_pos q,abs_of_neg q]
    ring
  · simp [q,sign]
  · have g := b i q.ne'
    rw [abs_of_pos q] at g
    have n : 0 ≤ r*x i+h i := by linarith [neg_le_abs (h i)]
    rw [abs_of_nonneg n,if_neg q.ne',sign,if_neg (not_lt.mpr q.le),if_pos q,abs_of_pos q]
    ring

theorem special (x h : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ mass (x+t • h) = mass x + t*(slope x h + outside x h) := by
  let r := size x h
  have p : 0 < r := sizePos x h
  have b (i : I) (q : x i ≠ 0) : |h i| ≤ r*|x i| := by
    apply (div_le_iff₀ (abs_pos.mpr q)).mp
    apply le_trans (Finset.single_le_sum (f:=fun j => |h j|/|x j|)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨r⁻¹,inv_pos.mpr p,?_⟩
  have e := SignedFace.scaled (r • x + h) r⁻¹ (inv_pos.mpr p).le
  rw [exactStep x h r b,smul_add,inv_smul_smul₀ p.ne'] at e
  rw [e];field_simp;ring

theorem lower (x h : I → ℝ) : mass x + slope x h + outside x h ≤ mass (x+h) := by
  unfold slope outside mass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply]
  rcases lt_trichotomy (x i) 0 with q|q|q
  · rw [sign,if_pos q,if_neg q.ne,abs_of_neg q]
    linarith [neg_le_abs (x i+h i)]
  · simp [q,sign]
  · rw [sign,if_neg (not_lt.mpr q.le),if_pos q,if_neg q.ne',abs_of_pos q]
    linarith [le_abs_self (x i+h i)]

theorem neg (x h : I → ℝ) : slope x (-h) = -slope x h ∧ outside x (-h) = outside x h := by
  simp [slope,outside,Finset.sum_neg_distrib]

variable (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ)
theorem strict : unique A.toAddMonoidHom x ↔ test A x := by
  constructor
  · intro u
    have aux (h : I → ℝ) (z : A h = 0) (ne : h ≠ 0) : 0 < slope x h + outside x h := by
      obtain ⟨t,p,e⟩ := special x h
      have q := u (x+t • h) (by change A _ = A _; rw [map_add,map_smul,z,smul_zero,add_zero])
        (by rw [Ne,add_eq_left];exact smul_ne_zero p.ne' ne)
      rw [e,lt_add_iff_pos_right] at q
      exact pos_of_mul_pos_right q p.le
    intro h z ne
    have a := aux h z ne
    have b := aux (-h) (by rw [map_neg,z,neg_zero]) (neg_ne_zero.mpr ne)
    rw [(neg x h).1,(neg x h).2] at b
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro u y g ne
    change A y = A x at g
    have e := u (y-x) (by rw [map_sub,g,sub_self]) (sub_ne_zero.mpr ne)
    have l := lower x (y-x)
    rw [add_sub_cancel] at l
    linarith [(abs_lt.mp e).1]
theorem optimal : least A x ↔ weakTest A x := by
  constructor
  · intro u
    have aux (h : I → ℝ) (z : A h = 0) : 0 ≤ slope x h + outside x h := by
      obtain ⟨t,p,e⟩ := special x h
      have q := u (x+t • h) (by rw [map_add,map_smul,z,smul_zero,add_zero])
      rw [e,le_add_iff_nonneg_right] at q
      exact nonneg_of_mul_nonneg_right q p
    intro h z
    have a := aux h z
    have b := aux (-h) (by rw [map_neg,z,neg_zero])
    rw [(neg x h).1,(neg x h).2] at b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro u y g
    have e := u (y-x) (by rw [map_sub,g,sub_self])
    have l := lower x (y-x)
    rw [add_sub_cancel] at l
    linarith [(abs_le.mp e).1]
end
end FibreTest
namespace FibreTest
noncomputable section
open OnePoint
variable {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F]
theorem forget (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) :
    unique A.toAddMonoidHom x → least A x := by
  intro a y e
  by_cases h : y = x
  · rw [h]
  exact (a _ e h).le
def sumTwo : (Bool → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x true + x false
  map_add' := by intros;simp;ring
  map_smul' := by intros;simp [mul_add]
def impulse (a i : Bool) : ℝ := if i=a then 1 else 0
theorem tie : least sumTwo (impulse true) ∧ ¬ unique sumTwo.toAddMonoidHom (impulse true) := by
  constructor
  · intro y e
    change y true + y false = impulse true true + impulse true false at e
    simp [mass,impulse] at e ⊢
    linarith [le_abs_self (y true),le_abs_self (y false)]
  · intro a
    have ne : impulse false ≠ impulse true := fun z => by
      have b := congrFun z true
      simp [impulse] at b
    have h := a (impulse false) (by change sumTwo _ = sumTwo _;simp [sumTwo,impulse]) ne
    simp [mass,impulse] at h
end
end FibreTest
