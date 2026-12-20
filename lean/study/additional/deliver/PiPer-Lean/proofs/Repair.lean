import Envelope
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Repair
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

/-- The row used to repair an error may depend on its direction. -/
def price (C : ℝ) := ∀ d : I → ℝ, ∃ w : F →ₗ[ℝ] ℝ,
    (∀ i ∈ supp x, w (a M i) = d i) ∧
    ∀ i ∉ supp x, |w (a M i)| ≤ C * norm2 (supp x) d

def bound (C : ℝ) := ∀ h, M h = 0 → norm2 (supp x) h ≤ C * outside x h

theorem fromRows {C : ℝ} (p : price M x C) (nn : 0 ≤ C) : bound M x C := by
  intro h z
  let v := norm2 (supp x) h
  have vp : 0 ≤ v := Noisy.nonneg _ _
  obtain ⟨w,eq,c⟩ := p h
  have u := payTail M x h z w c
  have ev : (∑ i ∈ supp x, h i * w (a M i)) = v^2 := by
    unfold v
    rw [Noisy.square,E]
    exact sum_congr rfl fun i hi => by rw [eq i hi,sq]
  rw [ev,abs_of_nonneg (sq_nonneg _)] at u
  rcases vp.eq_or_lt with zero|pos
  · have a : 0 ≤ outside x h := by rw [tail]; exact sum_nonneg fun _ _ => abs_nonneg _
    exact zero.ge.trans (mul_nonneg nn a)
  apply le_of_mul_le_mul_right _ pos
  unfold v at *
  linarith

theorem extend (u : (I → ℝ) →ₗ[ℝ] ℝ) (q : ℝ) (hq : 0 ≤ q)
    (b : ∀ h, M h = 0 → |u h| ≤ outside x h * q) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, (∀ h, M h = 0 → g h = u h) ∧
       ∀ h, |g h| ≤ outside x h * q := by
  let f := u.toPMap (LinearMap.ker M.toLinearMap)
  let N := fun h => outside x h * q
  have hom (t : ℝ) (p : 0 < t) (h : I → ℝ) : N (t • h) = t * N h := by
    unfold N
    rw [scaleTail,abs_of_pos p,mul_assoc]
  have add (v z : I → ℝ) : N (v+z) ≤ N v + N z := by
    unfold N
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (addTail x v z) hq
  have base (z : f.domain) : f z ≤ N z := (le_abs_self (u z)).trans (b z z.property)
  obtain ⟨g,eq,le⟩ := exists_extension_of_le_sublinear f N hom add base
  refine ⟨g,fun h z => eq ⟨h,z⟩,fun h => abs_le.mpr ⟨?_,le h⟩⟩
  have d := le ((-1:ℝ) • h)
  unfold N at d
  rw [scaleTail,abs_neg,abs_one,one_mul,neg_one_smul,map_neg] at d
  exact neg_le.mp d

theorem toRows {C : ℝ} (p : bound M x C) (nn : 0 ≤ C) : price M x C := by
  intro d
  let u := signedSum (supp x) d
  let q := C * norm2 (supp x) d
  have hq : 0 ≤ q := mul_nonneg nn (Noisy.nonneg _ _)
  have b (h : I → ℝ) (z : M h = 0) : |u h| ≤ outside x h * q := by
    apply (cs (supp x) d h).trans
    exact (mul_le_mul_of_nonneg_left (p h z) (Noisy.nonneg _ _)).trans_eq (by unfold q;ring)
  obtain ⟨g,agree,cap⟩ := extend M x u q hq b
  obtain ⟨w,t⟩ := factor M (u-g) (fun h z => sub_eq_zero.mpr (agree h z).symm)
  have eq (i : I) : w (a M i) = (if i ∈ supp x then d i else 0) - g (basis i) := by
    rw [a,t,LinearMap.sub_apply]
    simp [u,signedSum,basis,Pi.single_apply]
  refine ⟨w,fun i hi => ?_,fun i hi => ?_⟩
  · have a₀ : outside x (basis i) = 0 := by
      rw [tail]
      refine sum_eq_zero fun j hj => ?_
      have ne : j ≠ i := by rintro rfl;exact mem_compl.mp hj hi
      simp [basis,Pi.single_apply,ne]
    have d₀ := cap (basis i)
    rw [a₀,zero_mul] at d₀
    simp [eq,hi,abs_nonpos_iff.mp d₀]
  · have a₀ : ∀ h, |g h| ≤ envelope x 0 q h := by simpa [envelope] using cap
    simpa [eq,hi,q] using priceOutside x g a₀ i hi

theorem equivalence (C : ℝ) (nn : 0 ≤ C) : price M x C ↔ bound M x C :=
  ⟨fun p => fromRows M x p nn,fun p => toRows M x p nn⟩

theorem viaGram (h : good M x) : price M x 2 := correct M x h.1 h.2

theorem risky {C : ℝ} (nn : 0 ≤ C) (p : price M x C) : risk M x C :=
  fun h z o => (fromRows M x p nn h z).trans (mul_le_mul_of_nonneg_left o nn)

end Repair
end
end PaperLab
