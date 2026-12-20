import OnePoint
import Fused
import Mathlib.Tactic.FieldSimp
namespace SignedFace
open OnePoint
noncomputable section
variable {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F]
variable (A : (I → ℝ) →ₗ[ℝ] F) (S : Finset I)
def fits (x : I → ℝ) := ∀ i, i ∉ S → x i = 0
def exactOn := ∀ x, fits S x → unique A.toAddMonoidHom x
def unitRule := ∀ x, fits S x → mass x = 1 → ∀ y, mass y ≤ 1 → A y = A x → y = x
def value (c x : I → ℝ) := ∑ i, c i * x i
def normals (c : I → ℝ) := fits S c ∧ ∀ i, |c i| ≤ 1
def onFace (c x : I → ℝ) := mass x ≤ 1 ∧ value c x = 1
def simplex := ∀ c, normals S c → ∀ x y, onFace c x → onFace c y → A x = A y → x=y
-- Pull the midpoint property back to the input ball, including every lift of the midpoint.
def midpoint := ∀ c, normals S c → ∀ x u v, onFace c x → mass u ≤ 1 → mass v ≤ 1 →
  A u+A v=A x+A x → onFace c u ∧ onFace c v
def projected := simplex A S ∧ midpoint A S
def noExtra := ∀ c, normals S c → ∀ x y, onFace c x → mass y ≤ 1 → A y=A x → onFace c y
def saturated := simplex A S ∧ noExtra A S

theorem normalAt (x : I → ℝ) (e : fits S x) (h : mass x = 1) :
    ∃ c, normals S c ∧ onFace c x := by
  let c := fun i => Fused.sign (x i)
  refine ⟨c,⟨fun i hi => by simp [c,Fused.sign,e i hi],?_⟩,h.le,?_⟩
  · intro i
    unfold c Fused.sign
    split_ifs <;> norm_num
  · rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (x i) 0 with n|n|n
    · simp [c,Fused.sign,n,abs_of_neg n]
    · simp [c,Fused.sign,n]
    · simp [c,Fused.sign,n,not_lt.mpr n.le,abs_of_pos n]

theorem bounded {c : I → ℝ} (g : normals S c) (x : I → ℝ) : value c x ≤ mass x := by
  apply Finset.sum_le_sum
  intro i _
  exact (le_abs_self _).trans (by rw [abs_mul];simpa using mul_le_mul_of_nonneg_right (g.2 i) (abs_nonneg (x i)))

theorem faceFits {c x : I → ℝ} (g : normals S c) (h : onFace c x) : fits S x ∧ mass x = 1 := by
  have m : mass x = 1 := le_antisymm h.1 (h.2 ▸ bounded S g x)
  refine ⟨?_,m⟩
  intro i hi
  by_contra hn
  have bad : value c x < mass x := by
    apply Finset.sum_lt_sum
    · intro j _
      exact (le_abs_self _).trans (by rw [abs_mul];simpa using mul_le_mul_of_nonneg_right (g.2 j) (abs_nonneg (x j)))
    · exact ⟨i,Finset.mem_univ _,by rw [g.1 i hi,zero_mul];exact abs_pos.mpr hn⟩
  linarith [h.2]

theorem scaled (x : I → ℝ) (t : ℝ) (p : 0 ≤ t) : mass (t • x) = t*mass x := by
  simp [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg p,Finset.mul_sum]

theorem sphere : exactOn A S ↔ unitRule A S := by
  constructor
  · intro a x f m y h e
    by_contra ne
    exact not_lt.mpr (h.trans_eq m.symm) (a x f y e ne)
  intro a x f y e ne
  change A y = A x at e
  apply lt_of_not_ge
  intro b
  have zero (u : I → ℝ) (p : mass u ≤ 0) : u = 0 := by
    funext i
    exact abs_nonpos_iff.mp ((Finset.single_le_sum (f:=fun i => |u i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans p)
  rcases lt_or_ge 0 (mass x) with p|p
  · let t := (mass x)⁻¹
    have tp := inv_pos.mpr p
    have q : t*mass x = 1 := inv_mul_cancel₀ p.ne'
    have j := a (t • x) (fun i hi => by simp [f i hi]) ((scaled x t tp.le).trans q)
      (t • y) (by rw [scaled y t tp.le,← q];exact mul_le_mul_of_nonneg_left b tp.le)
      (by rw [map_smul,map_smul,e])
    exact ne (smul_right_injective _ tp.ne' j)
  · exact ne ((zero y (b.trans p)).trans (zero x p).symm)

theorem faceRule : unitRule A S → projected A S := by
  intro a
  constructor
  · intro c g x y u v e
    obtain ⟨f,m⟩ := faceFits S g v
    exact a y f m x u.1 e
  intro c g x u v j l r e
  obtain ⟨f,m⟩ := faceFits S g j
  have b : mass (u+v) ≤ 2 := by
    calc
      _ ≤ mass u + mass v := by
        unfold mass;rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ ≤ _ := by linarith
  have y := a x f m ((2⁻¹:ℝ) • (u+v)) (by rw [scaled _ _ (by norm_num)];linarith)
    (by rw [map_smul,map_add,e,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)])
  have eq : u+v = x+x := by
    rw [← two_smul ℝ x,← y,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have add (s t : I → ℝ) : value c (s+t) = value c s + value c t := by
    simp [value,mul_add,Finset.sum_add_distrib]
  have h := congrArg (value c) eq
  rw [add,add,j.2] at h
  have vu := (bounded S g u).trans l
  have vv := (bounded S g v).trans r
  exact ⟨⟨l,by linarith⟩,⟨r,by linarith⟩⟩

theorem pull : projected A S → saturated A S :=
  fun p => ⟨p.1,fun c g x y j l e => (p.2 c g x y y j l l (by rw [e])).1⟩
theorem back : saturated A S → unitRule A S := by
  intro a x f m y l e
  obtain ⟨c,g,j⟩ := normalAt S x f m
  exact a.1 c g y x (a.2 c g x y j l e) j e
end
end SignedFace
