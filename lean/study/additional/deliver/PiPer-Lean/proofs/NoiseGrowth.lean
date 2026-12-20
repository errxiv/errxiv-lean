import NoiseRows
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Noise
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)
open OnePoint

def target (i : I) := sign (x i)

omit [DecidableEq I] in
theorem evaluate (h : I → ℝ) : action x (target x) h = slope x h := by
  rw [action,slope]
  refine sum_subset (subset_univ (supp x)) ?_
  intro i _ n
  simp [Sparse.mem] at n
  simp [target,n,sign]

/-- Global objective growth with support error, tail rebate and measurement price. -/
def growth (e q B : ℝ) := ∀ h, (1-q)*outside x h ≤ mass (x+h) - mass x +
    e*norm2 (supp x) h + B*‖M h‖

theorem fromCertificate {e q B : ℝ} (r : row M x (target x) e q B) : growth M x e q B := by
  intro h
  have v := priced M x _ r h
  rw [evaluate,envelope] at v
  linarith only [FibreTest.lower x h, (abs_le.mp v).1]

theorem tangent {e q B : ℝ} (r : growth M x e q B) (h : I → ℝ) :
    -slope x h ≤ envelope x e q h + ‖M h‖ * B := by
  obtain ⟨t,p,w⟩ := FibreTest.special x h
  have j := r (t • h)
  rw [w,scaleTail,scaleNorm,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos p] at j
  unfold envelope
  exact le_of_mul_le_mul_left (by linarith only [j]) p

theorem exactGrowth {e q B : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hb : 0 ≤ B) :
    row M x (target x) e q B ↔ growth M x e q B := by
  refine ⟨fromCertificate M x,fun p => inverse M x _ he hq hb ?_⟩
  intro h
  rw [evaluate]
  have lo := tangent M x p h
  have hi := tangent M x p (-h)
  have t : norm2 (supp x) (-h) = norm2 (supp x) h := by
    rw [← neg_one_smul ℝ h,scaleNorm,abs_neg,abs_one,one_mul]
  unfold envelope at *
  rw [(FibreTest.neg x h).1,(FibreTest.neg x h).2,map_neg,norm_neg,neg_neg,t] at hi
  exact abs_le.mpr ⟨neg_le.mp lo,hi⟩

omit [DecidableEq I] in
/-- Trading a support defect for a tail penalty and a measurement penalty. -/
theorem trade {C D e q B : ℝ} (he : 0 ≤ e)
    (p : stable M x C D) (r : growth M x e q B) : growth M x 0 (q+C*e) (B+D*e) := by
  intro h
  linarith only [r h,mul_le_mul_of_nonneg_left (p h) he]

theorem repaired {C D e q B : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ e)
    (hq : 0 ≤ q) (hb : 0 ≤ B) (p : stable M x C D) (r : row M x (target x) e q B) :
    row M x (target x) 0 (q+C*e) (B+D*e) := by
  apply (exactGrowth M x le_rfl (by positivity) (by positivity)).mpr
  exact trade M x he p (fromCertificate M x r)

theorem tailError {C D e q B δ ρ : ℝ} (hd : 0 ≤ D) (he : 0 ≤ e) (hb : 0 ≤ B)
    (gap : q+C*e < 1) (p : stable M x C D) (r : row M x (target x) e q B)
    (h : I → ℝ) (fit : ‖M h‖ ≤ δ) (obj : mass (x+h) ≤ mass x + ρ) :
    outside x h ≤ (ρ + (B+D*e)*δ)/(1-(q+C*e)) := by
  apply (le_div_iff₀ (by linarith)).mpr
  have g := trade M x he p (fromCertificate M x r) h
  linarith only [g, obj, mul_le_mul_of_nonneg_left fit (show 0 ≤ B+D*e by positivity)]

theorem supportError {C D e q B δ ρ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ e)
    (hb : 0 ≤ B) (gap : q+C*e < 1) (p : stable M x C D) (r : row M x (target x) e q B)
    (h : I → ℝ) (fit : ‖M h‖ ≤ δ) (obj : mass (x+h) ≤ mass x + ρ) :
    norm2 (supp x) h ≤ (ρ + (B+D*e)*δ)/(1-(q+C*e))*C + δ*D :=
  (p h).trans (add_le_add
    (mul_le_mul_of_nonneg_right (tailError M x hd he hb gap p r h fit obj) hc)
    (mul_le_mul_of_nonneg_right fit hd))

end Noise
end
end PaperLab
