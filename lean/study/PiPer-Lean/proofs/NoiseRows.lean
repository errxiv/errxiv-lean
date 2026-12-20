import GraphExtension
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Noise
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

/-- Target d lives on S only; no sign pattern is prescribed. -/
def row (d : I → ℝ) (e q B : ℝ) := ∃ w : F →ₗ[ℝ] ℝ, boundedBy w B ∧
    norm2 (supp x) (fun i => d i - w (a M i)) ≤ e ∧
    ∀ i ∉ supp x, |w (a M i)| ≤ q

def action (d h : I → ℝ) : ℝ := ∑ i ∈ supp x, d i * h i

theorem expands (w : F →ₗ[ℝ] ℝ) (h : I → ℝ) : ∑ i, h i * w (a M i) = w (M h) := by
  have v : ∑ i, h i • basis i = h := by ext j; simp [basis,sum_apply,Pi.single_apply]
  simpa [map_sum,map_smul,a] using congrArg w (congrArg M v)

theorem priced (d : I → ℝ) {e q B : ℝ} (r : row M x d e q B) (h : I → ℝ) :
    |action x d h| ≤ envelope x e q h + ‖M h‖ * B := by
  obtain ⟨w,m,err,cap⟩ := r
  let y := fun i => d i - w (a M i)
  let b := fun i => h i * w (a M i)
  have l : |∑ i ∈ supp x, h i * y i| ≤ norm2 (supp x) h * e :=
    (cs _ h y).trans (mul_le_mul_of_nonneg_left err (Noisy.nonneg _ _))
  have t : |∑ i ∈ (supp x)ᶜ, b i| ≤ outside x h * q := by
    rw [tail,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => ?_
    rw [show b i = h i * w (a M i) from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left (cap i (mem_compl.mp hi)) (abs_nonneg _)
  have val : action x d h = ((∑ i ∈ supp x, h i * y i) - ∑ i ∈ (supp x)ᶜ, b i) + w (M h) := by
    have comb := sum_add_sum_compl (supp x) b
    have c : ∑ i, b i = w (M h) := expands M w h
    have identity : action x d h = (∑ i ∈ supp x, h i * y i) + ∑ i ∈ supp x, b i := by
      rw [action,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold b y;ring
    rw [← c, ← comb,identity]
    ring
  rw [val,envelope]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_sub _ _).trans (add_le_add l t)) (m _)

theorem inverse (d : I → ℝ) {e q B : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hb : 0 ≤ B)
    (p : ∀ h, |action x d h| ≤ envelope x e q h + ‖M h‖ * B) : row M x d e q B := by
  let u := signedSum (supp x) d
  obtain ⟨g,w,l,b,m⟩ := decompose M x u he hq hb p
  have eq (i : I) : w (a M i) = (if i ∈ supp x then d i else 0) - g (basis i) := by
    have a₀ : u (basis i) = if i ∈ supp x then d i else 0 := by
      simp [u,signedSum,basis,Pi.single_apply]
    rw [← a₀,l,a]
    ring
  refine ⟨w,m,?_,fun i hi => ?_⟩
  · have v := priceInside x g he b
    have j : E (fun i => d i - w (a M i)) (supp x) = E (fun i => g (basis i)) (supp x) :=
      sum_congr rfl fun i hi => by simp [eq,hi]
    unfold norm2 at *
    rwa [j]
  · simpa [eq,hi] using priceOutside x g b i hi

theorem rowIff (d : I → ℝ) {e q B : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) (hb : 0 ≤ B) :
    row M x d e q B ↔ ∀ h, |action x d h| ≤ envelope x e q h + ‖M h‖ * B :=
  ⟨priced M x d,inverse M x d he hq hb⟩

def stable (C D : ℝ) := ∀ h, norm2 (supp x) h ≤ outside x h * C + ‖M h‖ * D

def correctable (C D : ℝ) := ∀ d, row M x d 0 (norm2 (supp x) d * C) (norm2 (supp x) d * D)

theorem priceIff {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) :
    correctable M x C D ↔ stable M x C D := by
  constructor
  · intro r h
    have v := priced M x h (r h) h
    have eq : action x h h = norm2 (supp x) h ^ 2 := by
      rw [Noisy.square]
      simp [action,E,sq]
    rw [eq,abs_of_nonneg (sq_nonneg _),envelope] at v
    rcases (Noisy.nonneg (supp x) h).eq_or_lt with z|p
    · have u : 0 ≤ outside x h := by rw [tail];exact sum_nonneg fun _ _ => abs_nonneg _
      exact z.ge.trans (by positivity)
    exact le_of_mul_le_mul_right (by linarith) p
  · intro p d
    have nn := Noisy.nonneg (supp x) d
    apply inverse M x d le_rfl (mul_nonneg nn hc) (mul_nonneg nn hd)
    intro h
    apply (cs _ d h).trans
    exact (mul_le_mul_of_nonneg_left (p h) nn).trans_eq (by unfold envelope;ring)

end Noise
end
end PaperLab
