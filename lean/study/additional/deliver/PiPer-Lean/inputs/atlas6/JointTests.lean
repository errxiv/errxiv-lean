import JointProfiles
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal JointLocal.Atom
abbrev Test := Atom → Bool
instance finiteAtoms : Fintype Atom :=
  ⟨{.globalU,.globalL,.inject,.shortest,.gram,.approx,.localL,.localU},by intro i; cases i <;> decide⟩

def tests : Finset Test := {input 127, input 63, input 95, input 15, input 247, input 122, input 56, input 52, input 54}
def Covers (T : Finset Test) :=
  (∀ t ∈ T, Law (yes t)) ∧
  ∀ (s : Atom → Prop) j, (∀ t ∈ T, (∀ i, s i → yes t i) → yes t j) → follows s j

theorem count : tests.card = 9 := by decide
theorem force {T : Finset Test} (c : Covers T) {t : Test} (j : Atom)
    (l : Law (yes t)) (n : ¬yes t j)
    (m : ∀ v : Atom → Prop, Law v → (∀ i, yes t i → v i) → ¬v j → ∀ i, v i → yes t i) :
    t ∈ T := by
  by_contra bad
  apply n
  apply (complete (yes t) j).mp _ _ l (fun _ => id)
  apply c.2
  intro r hr ext
  by_contra no
  have q := m _ (c.1 _ hr) ext no
  have e : r = t := by
    funext i
    exact Bool.eq_iff_iff.mpr ⟨q i,ext i⟩
  exact bad (e ▸ hr)

theorem lawOf {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : (I → ℝ) →L[ℝ] F} {k : ℕ} {x : I → ℝ} {n : ℕ} (p : profile A k x n) :
    Law (yes (input n)) := by
  rw [← (show holds A k x = yes (input n) from funext fun j => propext (p.2 j))]
  exact sound A k x p.1

end
end CompleteEight
