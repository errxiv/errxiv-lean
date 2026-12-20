import Envelope
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

def line (v : I → ℝ) := v ≠ 0 ∧ M v = 0 ∧ ∀ h, M h = 0 → ∃ t : ℝ, h = t • v
variable {M} {v : I → ℝ}
namespace line

omit [Fintype I] [DecidableEq I] in
theorem param (l : line M v) {h : I → ℝ} (z : M h = 0) (n : h ≠ 0) :
    ∃ t : ℝ, 0 < |t| ∧ h = t • v := by
  obtain ⟨t,rfl⟩ := l.2.2 h z
  exact ⟨t,abs_pos.mpr (by rintro rfl;simp at n),rfl⟩

omit [DecidableEq I] in
theorem support (l : line M v) {h : I → ℝ} (z : M h = 0) (n : h ≠ 0) :
    supp h = supp v := by
  obtain ⟨t,p,rfl⟩ := l.param z n
  ext i
  simp [Sparse.mem,(abs_pos.mp p)]

omit [DecidableEq I] in
theorem lower (l : line M v) (k : ℕ) : limit M k ↔ 2*k ≤ (supp v).card := by
  refine ⟨fun f => f _ l.2.1 l.1,fun a h z n => ?_⟩
  rwa [l.support z n]

theorem distinguish (l : line M v) (k : ℕ) :
    SmallP.injective M k ↔ 2*k < (supp v).card := by
  rw [← SmallP.sparkRule]
  refine ⟨fun f => f _ l.2.1 l.1,fun a h z n => ?_⟩
  rwa [l.support z n]

omit [Fintype I] [DecidableEq I] in
theorem scalePrice (t : ℝ) (s : Finset I) : cost (t • v) s = |t| * cost v s := by
  simp [cost,mul_sum,abs_mul]

theorem allWeak (l : line M v) (k : ℕ) :
    optimal M k ↔ ∀ s : Finset I, s.card ≤ k → cost v s ≤ cost v sᶜ := by
  rw [← RangeCert.weak]
  refine ⟨fun f s size => by simpa using f _ l.2.1 s size,fun a h z s size => ?_⟩
  obtain ⟨t,rfl⟩ := l.2.2 h z
  rw [one_mul,scalePrice,scalePrice]
  exact mul_le_mul_of_nonneg_left (a s size) (abs_nonneg _)

theorem allStrict (l : line M v) (k : ℕ) :
    rsp M k ↔ ∀ s : Finset I, s.card ≤ k → cost v s < cost v sᶜ := by
  rw [← rangeIff]
  refine ⟨fun f s size => ?_,fun a h z n s size => ?_⟩
  · rw [← massCost,← massCost]
    exact f _ l.2.1 l.1 s size
  · obtain ⟨t,p,rfl⟩ := l.param z n
    rw [massCost,massCost,scalePrice,scalePrice]
    exact mul_lt_mul_of_pos_left (a s size) p

omit [DecidableEq I] in
theorem scaleSlope (t : ℝ) : |slope x (t • v)| = |t| * |slope x v| := by
  rw [← abs_mul]
  congr 1
  unfold slope
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp [mul_left_comm]

theorem localWeak (l : line M v) :
    dual M x 1 ↔ |slope x v| ≤ outside x v := by
  refine ⟨fun b => by simpa using LocalCert.reduce _ _ _ b _ l.2.1,?_⟩
  intro a
  apply LocalCert.extend _ _ _ zero_le_one
  intro h z
  obtain ⟨t,rfl⟩ := l.2.2 h z
  rw [scaleSlope,scaleTail,one_mul]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)

theorem localStrict (l : line M v) :
    strictDual M x ↔ |slope x v| < outside x v := by
  rw [← LocalCert.fixed,FibreTest.strict]
  refine ⟨fun a => a _ l.2.1 l.1,fun a h z n => ?_⟩
  obtain ⟨t,p,rfl⟩ := l.param z n
  rw [scaleSlope,scaleTail]
  exact mul_lt_mul_of_pos_left a p

theorem fit (l : line M v) {e q : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) :
    near M x e q ↔ |slope x v| ≤ norm2 (supp x) v * e + outside x v * q := by
  rw [nearIff M x he hq]
  refine ⟨fun f => f _ l.2.1, fun f h z => ?_⟩
  obtain ⟨t,rfl⟩ := l.2.2 h z
  rw [envelope,scaleSlope,scaleNorm,scaleTail,mul_assoc,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left f (abs_nonneg _)

theorem control (l : line M v) (L : ℝ) :
    risk M x L ↔ (outside x v ≤ |slope x v| → norm2 (supp x) v ≤ L * |slope x v|) := by
  refine ⟨fun f => f _ l.2.1,fun f h z b => ?_⟩
  by_cases n : h = 0
  · simp [n,norm2,E,slope]
  obtain ⟨t,p,rfl⟩ := l.param z n
  rw [scaleSlope,scaleTail] at b
  rw [scaleNorm,scaleSlope,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (f (le_of_mul_le_mul_left b p)) p.le

end line
end
end PaperLab
