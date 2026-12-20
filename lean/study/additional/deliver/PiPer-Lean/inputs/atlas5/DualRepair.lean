import LocalGapRule
import GreedyBound
open scoped RealInnerProductSpace
open Finset RangeCert Fused Orders Noisy Sparse LocalCert
namespace DualRepair
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ)
def a (i : I) := A (basis i)
def onSupport := ∀ e : I → ℝ, ∃ u : I → ℝ,
    (∀ i ∈ supp x, ⟪a A i,W (a A) u (supp x)⟫ = e i) ∧
    norm2 (supp x) u ≤ 2 * norm2 (supp x) e
def cross := ∀ i ∉ supp x, norm2 (supp x) (fun j => ⟪a A i,a A j⟫) ≤ 1
def near (e q : ℝ) := ∃ w : F →ₗ[ℝ] ℝ,
    norm2 (supp x) (fun i => sign (x i) - w (a A i)) ≤ e ∧
    ∀ i ∉ supp x, |w (a A i)| ≤ q

omit [DecidableEq I] [Fintype I] in
theorem cs (s : Finset I) (u v : I → ℝ) :
    |∑ i ∈ s, u i * v i| ≤ norm2 s u * norm2 s v := by
  apply le_of_sq_le_sq _ (mul_nonneg (Noisy.nonneg _ _) (Noisy.nonneg _ _))
  rw [sq_abs,mul_pow,Noisy.square,Noisy.square]
  exact sum_mul_sq_le_sq_mul_sq s u v

theorem correct (c : onSupport A x) (b : cross A x) (e : I → ℝ) :
    ∃ w : F →ₗ[ℝ] ℝ, (∀ i ∈ supp x, w (a A i) = e i) ∧
      ∀ i ∉ supp x, |w (a A i)| ≤ 2 * norm2 (supp x) e := by
  obtain ⟨u,p,q⟩ := c e
  refine ⟨innerₗ F (W (a A) u (supp x)),fun i hi => ?_,fun i hi => ?_⟩
  · exact (real_inner_comm _ _).trans (p i hi)
  · change |⟪W (a A) u (supp x),a A i⟫| ≤ _
    rw [real_inner_comm,W,inner_sum]
    simp only [real_inner_smul_right]
    exact (cs _ u _).trans ((mul_le_of_le_one_right (Noisy.nonneg _ _) (b i hi)).trans q)

theorem annihilate (h : I → ℝ) (z : A h = 0) (w : F →ₗ[ℝ] ℝ) :
    ∑ i, h i * w (a A i) = 0 := by
  have e : ∑ i, h i • basis i = h := by ext j; simp [basis,sum_apply,Pi.single_apply]
  simpa [map_sum,map_smul,z,a] using congrArg w (congrArg A e)

theorem full (c : onSupport A x) (b : cross A x) : free A x := by
  intro h z r
  have off (i : I) (hi : i ∉ supp x) : h i = 0 := by
    have le : (if x i = 0 then |h i| else 0) ≤ FibreTest.outside x h :=
      single_le_sum (f:=fun j => if x j = 0 then |h j| else 0)
        (fun j _ => by by_cases t : x j = 0 <;> simp [t]) (mem_univ i)
    simp [Sparse.mem] at hi
    simpa [hi,r] using le
  obtain ⟨w,p,_⟩ := correct A x c b h
  have e : ∑ i, (h i)^2 = 0 := by
    rw [← annihilate A h z w]
    apply sum_congr rfl
    intro i _
    by_cases a : i ∈ supp x
    · rw [p i a,sq]
    · simp [off i a]
  ext i
  have le := single_le_sum (f:=fun j => (h j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [e] at le
  exact sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))

theorem exactBound (c : onSupport A x) (b : cross A x) {e q : ℝ} (n : near A x e q) :
    dual A x (q+2*e) := by
  obtain ⟨w,h,g⟩ := n
  obtain ⟨l,r,s⟩ := correct A x c b (fun i => sign (x i)-w (a A i))
  refine ⟨w+l,fun i => ⟨fun v => ?_,fun v => ?_⟩⟩
  · change w (a A i) + l (a A i) = _
    rw [r i ((Sparse.mem x i).mpr v)]
    ring
  · have m : i ∉ supp x := by simp [Sparse.mem,v]
    exact (abs_add_le (w (a A i)) (l (a A i))).trans
      (add_le_add (g i m) ((s i m).trans (by linarith)))

def approximate := ∃ e q, 0 ≤ e ∧ 0 ≤ q ∧ q+2*e < 1 ∧ near A x e q
theorem enough (c : onSupport A x) (b : cross A x) : approximate A x → strictDual A x := by
  rintro ⟨e,q,p,r,h,n⟩
  exact ⟨full A x c b,_,by linarith,h,exactBound A x c b n⟩
theorem paper (c : onSupport A x) (b : cross A x) (n : near A x (1/4) (1/4)) :
    OnePoint.unique A.toLinearMap.toAddMonoidHom x :=
  (fixed A x).mpr (enough A x c b ⟨_,_,by norm_num,by norm_num,by norm_num,n⟩)

theorem necessary : strictDual A x → approximate A x := by
  rintro ⟨_,q,d,l,w,v⟩
  refine ⟨0,q,le_rfl,d,by linarith,w,?_,fun i hi => (v i).2 (by simpa [Sparse.mem] using hi)⟩
  have z : ∑ i ∈ supp x, (sign (x i) - w (a A i))^2 = 0 :=
    sum_eq_zero fun i hi => by simp [a,(v i).1 ((Sparse.mem x i).mp hi)]
  simp [norm2,E,z]

def good := onSupport A x ∧ cross A x
theorem combine : good A x ∧ approximate A x → strictDual A x := by
  rintro ⟨⟨s,t⟩,n⟩
  exact enough A x s t n

end
end DualRepair
