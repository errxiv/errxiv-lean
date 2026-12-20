import GaugeTransfer
open Finset Sparse RangeCert WeakSpark
namespace GaugeModel
noncomputable section
abbrev X := Fin 3 → ℝ
abbrev Sensor := X →L[ℝ] ℝ × ℝ
variable (a b : ℝ)
def design : X →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0-a*x 2,x 1-b*x 2)
  map_add' := by intros;ext <;> simp <;> ring
  map_smul' := by intros;ext <;> simp <;> ring
def A : Sensor := (design a b).toContinuousLinearMap
def v : X := fun i => if i = 0 then a else if i = 1 then b else 1

theorem onto : Function.Surjective (A a b) := by
  intro y
  refine ⟨fun i => if i=0 then y.1 else if i=1 then y.2 else 0,?_⟩
  change design a b _ = y
  ext <;> norm_num [design,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

theorem coord : v a b 0 = a ∧ v a b 1 = b ∧ v a b 2 = 1 := ⟨rfl,rfl,rfl⟩

theorem kernel : A a b (v a b) = 0 := by
  change (v a b 0-a*v a b 2,v a b 1-b*v a b 2) = ((0:ℝ),0)
  rw [(coord a b).1,(coord a b).2.1,(coord a b).2.2,mul_one,mul_one,sub_self,sub_self]

theorem nz : v a b ≠ 0 := fun h =>
  one_ne_zero (((coord a b).2.2).symm.trans (congrFun h 2))

theorem form (x : X) (e : A a b x = 0) : x = x 2 • v a b := by
  change (x 0-a*x 2,x 1-b*x 2) = ((0:ℝ),0) at e
  rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at e
  ext i;fin_cases i <;> simp [v,e.1,e.2,mul_comm]

theorem homogeneous (x : X) (s : Finset (Fin 3)) (t : ℝ) : cost (t • x) s = |t| * cost x s := by
  simp [cost,Finset.mul_sum,abs_mul]

variable (pa : 1 ≤ a) (pb : 0 ≤ b) (ub : b ≤ 1)
include pa pb ub
theorem threshold (r : ℝ) (p : 0 ≤ r) :
    ratio (A a b) 1 r ↔ a ≤ r*(1+b) := by
  have ca : cost (v a b) {0} = a := by
    simp [cost,(coord a b).1,abs_of_nonneg (show 0 ≤ a by linarith)]
  have tot : cost (v a b) univ = a+b+1 := by
    rw [cost,Fin.sum_univ_three,(coord a b).1,(coord a b).2.1,(coord a b).2.2,
      abs_of_nonneg (by linarith : 0 ≤ a),abs_of_nonneg pb,abs_one]
  have tail : cost (v a b) {0}ᶜ = 1+b := by
    linarith [RangeCert.split (v a b) {0}]
  constructor
  · intro h
    simpa only [ca,tail] using h (v a b) (kernel a b) {0} (by simp)
  intro h x e s sz
  have m : Hard.largest (v a b) {0} := by
    intro i hi j _
    rw [mem_singleton.mp hi,(coord a b).1,abs_of_nonneg (by linarith : 0 ≤ a)]
    fin_cases j <;> simp [v,abs_of_nonneg (show 0 ≤ a by linarith),abs_of_nonneg pb] <;> linarith
  have u : cost (v a b) s ≤ a := by
    exact (Hard.select _ _ m _ (by simpa using sz)).trans_eq ca
  have g : 1+b ≤ cost (v a b) sᶜ := by linarith [RangeCert.split (v a b) s]
  have t := u.trans (h.trans (mul_le_mul_of_nonneg_left g p))
  rw [form a b x e,homogeneous,homogeneous,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left t (abs_nonneg _)

theorem strictBound : rsp (A a b) 1 ↔ a < 1+b := by
  constructor
  · intro h
    obtain ⟨r,p,q,c⟩ := singleton _ _ h
    have z := (threshold a b pa pb ub r p).mp ((box _ _ _ p).mpr c)
    nlinarith
  intro h
  have c : 0 < 1+b := by linarith
  have p : 0 ≤ a/(1+b) := div_nonneg (by linarith) c.le
  apply off
  exact ⟨_,p,(div_lt_iff₀ c).mpr (by linarith),(box _ _ _ p).mp
    ((threshold a b pa pb ub _ p).mpr (by rw [div_mul_cancel₀ _ c.ne']))⟩
end
end GaugeModel
