import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped RealInnerProductSpace
namespace PairScale
noncomputable section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] (A : H →ₗ[ℝ] K) (x y : H) (d : ℝ)
def fits := |‖A x‖^2 - ‖x‖^2| ≤ d*‖x‖^2
def pair := fits A (x-y) d ∧ fits A (x+y) d
def product := |⟪A x,A y⟫ - ⟪x,y⟫| ≤ d*‖x‖*‖y‖
theorem sharp (h : pair A x y d) :
    |⟪A x,A y⟫ - ⟪x,y⟫| ≤ d*(‖x‖^2+‖y‖^2)/2 := by
  simp only [pair,fits,map_add,map_sub,norm_add_sq_real,norm_sub_sq_real,abs_le] at h
  rw [abs_le]
  constructor <;> linarith [h.1.1,h.1.2,h.2.1,h.2.2]

theorem equal (h : pair A x y d) (e : ‖x‖=‖y‖) : product A x y d := by
  have s := sharp A x y d h
  unfold product
  rw [e] at s ⊢
  linarith

theorem normalized (h : ∀ r : ℝ, 0 < r → pair A x (r • y) d) : product A x y d := by
  by_cases a : x=0
  · simp [product,a]
  by_cases b : y=0
  · simp [product,b]
  let r := ‖x‖/‖y‖
  have p : 0 < r := div_pos (norm_pos_iff.mpr a) (norm_pos_iff.mpr b)
  have e : ‖x‖ = ‖r • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg p.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr b)]
  have s := equal A x (r • y) d (h r p) e
  unfold product at *
  rw [map_smul,real_inner_smul_right,real_inner_smul_right,← mul_sub,abs_mul,
    abs_of_pos p,norm_smul,Real.norm_of_nonneg p.le] at s
  apply le_of_mul_le_mul_left _ p
  linarith

theorem angle (u : 0 < ‖A x‖) (v : 0 < ‖A y‖) (a : 0 < ‖x‖) (b : 0 < ‖y‖)
    (rx : fits A x d) (ry : fits A y d) (h : product A x y d) :
    |⟪A x,A y⟫/(‖A x‖*‖A y‖)-⟪x,y⟫/(‖x‖*‖y‖)| ≤ 2*d := by
  have nq : 0 < ‖x‖ * ‖y‖ := mul_pos a b
  have np : 0 < ‖A x‖ * ‖A y‖ := mul_pos u v
  have r := (abs_le.mp rx)
  have s := (abs_le.mp ry)
  have low : (1-d)*(‖x‖*‖y‖) ≤ ‖A x‖*‖A y‖ := by
    by_cases t : d ≤ 1
    · have z := mul_le_mul (show (1-d)*‖x‖^2 ≤ ‖A x‖^2 by linarith [r.1])
        (show (1-d)*‖y‖^2 ≤ ‖A y‖^2 by linarith [s.1])
        (mul_nonneg (sub_nonneg.mpr t) (sq_nonneg _)) (sq_nonneg _)
      apply le_of_sq_le_sq _ np.le
      linarith
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) nq.le).trans np.le
  have nd : 0 ≤ d := by
    have p := (abs_nonneg _).trans rx
    exact nonneg_of_mul_nonneg_left p (pow_pos a 2)
  have high : ‖A x‖*‖A y‖ ≤ (1+d)*(‖x‖*‖y‖) := by
    have z := mul_le_mul (show ‖A x‖^2 ≤ (1+d)*‖x‖^2 by linarith [r.2])
      (show ‖A y‖^2 ≤ (1+d)*‖y‖^2 by linarith [s.2]) (sq_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    linarith
  have c : |⟪A x,A y⟫/(‖A x‖*‖A y‖)| ≤ 1 := by
    rw [abs_div,abs_of_pos np]
    exact (div_le_one np).mpr (abs_real_inner_le_norm (A x) (A y))
  have t := mul_le_mul c (show |‖x‖*‖y‖-‖A x‖*‖A y‖| ≤ d*(‖x‖*‖y‖) by
    rw [abs_le];constructor <;> linarith) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at t
  apply le_of_mul_le_mul_right _ nq
  conv_lhs => rhs;rw [← abs_of_pos nq]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ nq.ne']
  rw [mul_sub,div_mul_cancel₀ _ np.ne'] at t
  have e := abs_le.mp t
  have f := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith [e.1,e.2,f.1,f.2]

abbrev E := EuclideanSpace ℝ (Fin 2)
def l : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1,0]
def s : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0,5]
def B : E →ₗ[ℝ] ℝ where
  toFun z := z 0 + z 1
  map_add' v w := by simp;ring
  map_smul' a z := by simp;ring

theorem facts : ‖l‖=1 ∧ ‖s‖=5 ∧ ⟪l,s⟫=0 ∧ B l=1 ∧ B s=5 := by
  norm_num [l,s,B,EuclideanSpace.norm_eq,PiLp.inner_apply,Fin.sum_univ_two,Real.sqrt_eq_iff_mul_self_eq]

theorem distances : pair B l s (5/13) ∧ fits B l (5/13) ∧ fits B s (5/13) := by
  obtain ⟨a,b,c,f,g⟩ := facts
  norm_num [pair,fits,map_sub,map_add,norm_add_sq_real,norm_sub_sq_real,a,b,c,f,g,Real.norm_eq_abs]

theorem gap : ¬product B l s (5/13) ∧
    |⟪B l,B s⟫-⟪l,s⟫| = (5/13)*(‖l‖^2+‖s‖^2)/2 := by
  obtain ⟨a,b,c,f,g⟩ := facts
  norm_num [product,a,b,c,f,g]

theorem cosine : 2*(5/13:ℝ) <
    |⟪B l,B s⟫/(‖B l‖*‖B s‖)-⟪l,s⟫/(‖l‖*‖s‖)| := by
  obtain ⟨a,b,c,f,g⟩ := facts
  norm_num [a,b,c,f,g,Real.norm_eq_abs]
def embedded (U V : Set H) :=
  ∀ u ∈ U, ∀ v ∈ V, (1-d)*‖u-v‖^2 ≤ ‖A u-A v‖^2 ∧ ‖A u-A v‖^2 ≤ (1+d)*‖u-v‖^2

theorem ends (h : pair A x y d) (a : fits A x d) (b : fits A y d) :
    embedded A d {x,0} {y,-y,0} := by
  have s : ∀ u v, fits A (u-v) d →
      (1-d)*‖u-v‖^2 ≤ ‖A u-A v‖^2 ∧ ‖A u-A v‖^2 ≤ (1+d)*‖u-v‖^2 := by
    intro u v f
    rw [fits,map_sub,abs_le] at f
    constructor <;> linarith [f.1,f.2]
  intro u hu v hv
  apply s
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl|rfl
  · exact h.1
  · simpa only [sub_neg_eq_add] using h.2
  · simpa only [sub_zero] using a
  · simpa [fits] using b
  · simpa using b
  · simp [fits]

theorem explicit : embedded B (5/13) {l,0} {s,-s,0} ∧ ¬product B l s (5/13) ∧
    2*(5/13:ℝ) < |⟪B l,B s⟫/(‖B l‖*‖B s‖)-⟪l,s⟫/(‖l‖*‖s‖)| :=
  ⟨ends B l s _ distances.1 distances.2.1 distances.2.2,gap.1,cosine⟩

theorem family (δ : ℝ) (p : 0 < δ) (h : δ < 1/2) :
    ∃ z : E, pair B l z δ ∧ fits B l δ ∧ fits B z δ ∧ ¬product B l z δ ∧
      2*δ < |⟪B l,B z⟫/(‖B l‖*‖B z‖)-⟪l,z⟫/(‖l‖*‖z‖)| := by
  obtain ⟨a,b,c,f,g⟩ := facts
  let t := 2/δ
  have pos : 0 < t := by unfold t;positivity
  have v : δ*t = 2 := mul_div_cancel₀ _ p.ne'
  let z := (t/5) • s
  have yz : ‖z‖=t := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),b];ring
  have zz : ⟪l,z⟫=0 := by unfold z;rw [real_inner_smul_right,c,mul_zero]
  have u : B z = t := by simp [z,g]
  have w : 2*t ≤ δ*(1+t^2) := by nlinarith [congrArg (fun r => r*t) v]
  have j : δ*t < t := by nlinarith
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · simp only [pair,fits,map_sub,map_add,norm_add_sq_real,norm_sub_sq_real,a,yz,zz,
      f,u,Real.norm_eq_abs,sq_abs,abs_le]
    constructor <;> constructor <;> linarith
  · norm_num [fits,a,f,Real.norm_eq_abs];exact p.le
  · simp [fits,yz,u,Real.norm_eq_abs];positivity
  · simpa only [product,a,yz,zz,f,u,RCLike.inner_apply,conj_trivial,mul_one,sub_zero,abs_of_pos pos,not_le] using j
  · simpa [a,yz,zz,f,u,Real.norm_eq_abs,abs_of_pos pos,pos.ne'] using (show 2*δ < 1 by linarith)
end
end PairScale
