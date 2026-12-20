import RiskRoutes
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

omit [Fintype I] [DecidableEq I] in
theorem scaleNorm (s : Finset I) (t : ℝ) (h : I → ℝ) :
    norm2 s (t • h) = |t| * norm2 s h := by
  have eq : E (t • h) s = t^2 * E h s := by
    simp [E,mul_sum,mul_pow]
  rw [norm2,eq,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,norm2]

omit [Fintype I] [DecidableEq I] in
theorem triangle (s : Finset I) (v z : I → ℝ) :
    norm2 s (v+z) ≤ norm2 s v + norm2 s z := by
  apply le_of_sq_le_sq _ (add_nonneg (Noisy.nonneg _ _) (Noisy.nonneg _ _))
  have c := (le_abs_self _).trans (cs s v z)
  have e : E (v+z) s = E v s + 2*(∑ i ∈ s, v i * z i) + E z s := by
    rw [E,E,E,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp;ring
  rw [Noisy.square,e,add_sq,Noisy.square,Noisy.square]
  linarith

theorem scaleTail (t : ℝ) (h : I → ℝ) : outside x (t • h) = |t| * outside x h := by
  simp only [tail,mul_sum,Pi.smul_apply,smul_eq_mul,abs_mul]

theorem addTail (v z : I → ℝ) : outside x (v+z) ≤ outside x v + outside x z := by
  simp only [tail,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

def envelope (e q : ℝ) (h : I → ℝ) := norm2 (supp x) h * e + outside x h * q

theorem buildFunctional {e q : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q)
    (b : ∀ h, M h = 0 → |slope x h| ≤ envelope x e q h) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, (∀ h, M h = 0 → g h = slope x h) ∧
       ∀ h, |g h| ≤ envelope x e q h := by
  let u := signedSum univ (fun i => sign (x i))
  let f := u.toPMap (LinearMap.ker M.toLinearMap)
  let N := envelope x e q
  have hom (t : ℝ) (p : 0 < t) (h : I → ℝ) : N (t • h) = t * N h := by
    rw [show N = envelope x e q from rfl]
    unfold envelope
    rw [scaleNorm,scaleTail,abs_of_pos p]
    ring
  have add (v z : I → ℝ) : N (v+z) ≤ N v + N z := by
    unfold N envelope
    linarith [mul_le_mul_of_nonneg_right (triangle (supp x) v z) he,
      mul_le_mul_of_nonneg_right (addTail x v z) hq]
  have base (z : f.domain) : f z ≤ N z := (le_abs_self (slope x z)).trans (b z z.property)
  obtain ⟨g,eq,le⟩ := exists_extension_of_le_sublinear f N hom add base
  refine ⟨g,fun h z => eq ⟨h,z⟩,fun h => abs_le.mpr ⟨?_,le h⟩⟩
  have d := le ((-1:ℝ) • h)
  unfold N envelope at d
  rw [scaleNorm,scaleTail,abs_neg,abs_one,one_mul,one_mul,neg_one_smul,map_neg] at d
  exact neg_le.mp d

theorem priceInside {e q : ℝ} (g : (I → ℝ) →ₗ[ℝ] ℝ) (he : 0 ≤ e)
    (b : ∀ h, |g h| ≤ envelope x e q h) :
    norm2 (supp x) (fun i => g (basis i)) ≤ e := by
  let d := fun i => g (basis i)
  let v := ∑ i ∈ supp x, d i • basis i
  have coord (j : I) : v j = if j ∈ supp x then d j else 0 := by
    simp [v,sum_apply,basis,Pi.single_apply]
  have nn : norm2 (supp x) v = norm2 (supp x) d := by
    unfold norm2 E
    congr 1
    exact sum_congr rfl fun i hi => by rw [coord, if_pos hi]
  have empty : outside x v = 0 := by
    rw [tail]
    exact sum_eq_zero fun i hi => by rw [coord,if_neg (mem_compl.mp hi),abs_zero]
  have value : g v = norm2 (supp x) d ^ 2 := by
    rw [Noisy.square]
    simp [v,map_sum,map_smul,E,d,pow_two]
  have a := b v
  rw [envelope,nn,empty,zero_mul,add_zero,value,abs_of_nonneg (sq_nonneg _)] at a
  rcases (Noisy.nonneg (supp x) d).eq_or_lt with zero|pos
  · exact zero.ge.trans he
  exact le_of_mul_le_mul_left (by rwa [sq] at a) pos

theorem priceOutside {e q : ℝ} (g : (I → ℝ) →ₗ[ℝ] ℝ)
    (b : ∀ h, |g h| ≤ envelope x e q h) (i : I) (hi : i ∉ supp x) :
    |g (basis i)| ≤ q := by
  have eq : E (basis i) (supp x) = 0 := by
    apply sum_eq_zero
    intro j hj
    have ne : j ≠ i := by rintro rfl;exact hi hj
    simp [basis,Pi.single_apply,ne]
  have out : outside x (basis i) = 1 := by
    rw [tail,sum_eq_single i]
    · simp [basis]
    · intro j _ ne
      simp [basis,Pi.single_apply,ne]
    · exact fun f => (f (mem_compl.mpr hi)).elim
  simpa [envelope,norm2,eq,out] using b (basis i)

theorem nearIff {e q : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q) :
    near M x e q ↔ ∀ h, M h = 0 → |slope x h| ≤ envelope x e q h := by
  refine ⟨residual M x, ?_⟩
  intro b
  obtain ⟨g,agree,bound⟩ := buildFunctional M x he hq b
  let u := signedSum univ (fun i => sign (x i))
  obtain ⟨w,t⟩ := factor M (u-g) (fun h z => sub_eq_zero.mpr (agree h z).symm)
  have eq (i : I) : w (a M i) = sign (x i) - g (basis i) := by
    rw [a,t,LinearMap.sub_apply]
    simp [u,signedSum,basis,Pi.single_apply]
  refine ⟨w,?_,fun i hi => ?_⟩
  · simp only [eq,sub_sub_cancel]
    exact priceInside x g he bound
  · have a₀ := hi
    simp [Sparse.mem] at hi
    simpa [eq,hi,sign] using priceOutside x g bound i a₀

end
end PaperLab
