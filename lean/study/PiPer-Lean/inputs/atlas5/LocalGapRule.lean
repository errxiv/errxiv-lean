import LocalCert
open FibreTest Fused Finset RangeCert
namespace LocalCert
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

omit [DecidableEq I] in
theorem normalize (r : ℝ) (b : ∀ h ∈ SmallP.directions A, |slope x h| ≤ r * outside x h) :
    bound A x r := by
  intro z hz
  by_cases e : z = 0
  · simp [e,slope,outside]
  let t := ‖z‖⁻¹
  have p : 0 < t := inv_pos.mpr (norm_pos_iff.mpr e)
  have u := b (t • z) ⟨norm_smul_inv_norm e,by rw [map_smul,hz,smul_zero]⟩
  have d : slope x (t • z) = t * slope x z := by
    unfold slope
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [mul_left_comm]
  have f : outside x (t • z) = t * outside x z := by
    unfold outside
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases z0 : x i = 0 <;> simp [z0,abs_mul,abs_of_pos p]
  rw [d,f,abs_mul,abs_of_pos p,mul_left_comm r] at u
  exact le_of_mul_le_mul_left u p

omit [DecidableEq I] in
theorem compact (a : test A.toLinearMap x) : room A x := by
  constructor
  · intro h z e
    by_contra n
    exact (not_lt_of_ge (e.le.trans (abs_nonneg (slope x h)))) (a _ z n)
  have strict (h) (p : h ∈ SmallP.directions A) : |slope x h| < outside x h := by
    exact a h p.2 (by intro e;have u := p.1;simp [e] at u)
  have pos (h) (p : h ∈ SmallP.directions A) :=
    lt_of_le_of_lt (abs_nonneg _) (strict h p)
  rcases (SmallP.directions A).eq_empty_or_nonempty with t|t
  · exact ⟨0,le_rfl,zero_lt_one,normalize A x _ (by simp [t])⟩
  have c : Continuous (outside x) := by
    unfold outside; apply continuous_finset_sum
    intro i _
    by_cases e : x i = 0 <;> simp [e] <;> fun_prop
  have s : Continuous (fun h => |slope x h|) := by unfold slope;fun_prop
  obtain ⟨y,u,m⟩ := (SmallP.compactDirections A).exists_isMaxOn t
    (s.continuousOn.div c.continuousOn (fun h e => (pos h e).ne'))
  refine ⟨|slope x y| / outside x y,div_nonneg (abs_nonneg _) (pos y u).le,
    (div_lt_one (pos y u)).mpr (strict y u),normalize A x _ ?_⟩
  intro h e
  exact (div_le_iff₀ (pos h e)).mp (m e)

omit [DecidableEq I] in
theorem close : room A x → test A.toLinearMap x := by
  rintro ⟨f,r,_,p,b⟩ h e n
  have u : 0 < outside x h :=
    lt_of_le_of_ne (nonneg x h) (fun z => n (f _ e z.symm))
  exact (b h e).trans_lt (mul_lt_of_lt_one_left u p)

theorem exactRule : room A x ↔ strictDual A x := by
  constructor
  · rintro ⟨f,r,a,b,p⟩;exact ⟨f,r,a,b,extend A x r a p⟩
  · rintro ⟨f,r,a,b,p⟩;exact ⟨f,r,a,b,reduce A x r p⟩

theorem fixed : OnePoint.unique A.toLinearMap.toAddMonoidHom x ↔ strictDual A x :=
  (FibreTest.strict A.toLinearMap x).trans ((Iff.intro (compact A x) (close A x)).trans
    (exactRule A x))

theorem ties : FibreTest.least A.toLinearMap x ↔ dual A x 1 := by
  rw [FibreTest.optimal]
  have e : weakTest A.toLinearMap x ↔ bound A x 1 := by
    simp only [weakTest,bound,one_mul];rfl
  exact e.trans ⟨extend A x 1 zero_le_one,reduce A x 1⟩
end
end LocalCert
