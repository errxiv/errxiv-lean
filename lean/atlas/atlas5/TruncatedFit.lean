import RankDual
open scoped RealInnerProductSpace
open Finset SpectralFit
namespace Truncation
noncomputable section
variable {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I]
variable (P Q : BasisPair I M N) (a b : I → ℝ) (s : Finset I)

def err := ‖matrix P a - matrix Q b‖^2
def best := ∀ (R : BasisPair I M N) (e : I → ℝ), low e s → err P Q a b ≤ err P R a e
def value := err P Q a b = ‖matrix P a‖^2 - (∑ i ∈ s, a i^2)
def alignedTop := ‖matrix Q b‖^2 = ∑ i ∈ s, a i^2 ∧
    ⟪matrix P a,matrix Q b⟫ = ‖matrix Q b‖^2
def spectra := b = top a s ∧ defect P Q a b = 0

theorem lowerErr (h : shape a) (l : low b s) :
    ‖matrix P a‖^2 - (∑ i ∈ s,a i^2) + ‖matrix P (top a s)-matrix P b‖^2 ≤
    err P Q a b := by
  have t := traceBound P Q a b h.1 l.1.1 h.2 l.1.2
  have v : (∑ i, top a s i * b i) = ∑ i, a i*b i := by
    apply sum_congr rfl
    intro i _
    by_cases p : i ∈ s
    · simp [top,p]
    · simp [l.2 i p]
  rw [err,norm_sub_sq_real,norm_sub_sq_real,onAxis,v,energy,SpectralFit.norm Q,
    SpectralFit.norm P b]
  linarith

theorem optimum (h : shape a) (d : Rearrange.initialSet s) (l : low b s) :
    best P Q a b s ↔ value P Q a b s := by
  constructor
  · intro t
    have r := t P _ (feasible a s h d)
    change err P Q a b ≤ ‖matrix P a - matrix P (top a s)‖^2 at r
    rw [norm_sub_sq_real,same,energy] at r
    have u := lowerErr P Q a b s h l
    unfold value
    linarith [sq_nonneg ‖matrix P (top a s) - matrix P b‖]
  · intro t R e v
    have u := lowerErr P R a e s h v
    unfold value at t
    linarith [sq_nonneg ‖matrix P (top a s)-matrix P e‖]

theorem saturation (h : shape a) (l : low b s) : value P Q a b s → spectra P Q a b s := by
  intro t
  have z : matrix P (top a s) - matrix P b = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have u := lowerErr P Q a b s h l
    unfold value at t
    nlinarith
  have e : b = top a s := by
    funext i
    have r := congrArg (fun y => ⟪axis P i,y⟫) (sub_eq_zero.mp z)
    simp only [matrix,(ortho P).inner_right_fintype] at r
    exact r.symm
  refine ⟨e,?_⟩
  have v := same P a s
  have k := energy P a s
  have p := onAxis P a (top a s)
  have w : ‖matrix Q b‖^2 = ‖matrix P (top a s)‖^2 := by
    rw [e,SpectralFit.norm,SpectralFit.norm]
  rw [value,err,norm_sub_sq_real,w] at t
  rw [defect,e]
  rw [e] at t
  linarith

theorem equality : spectra P Q a b s → alignedTop P Q a b s := by
  rintro ⟨eq,t⟩
  have m : ‖matrix Q b‖^2 = ∑ i ∈ s,a i^2 := by rw [eq,energy]
  refine ⟨m,?_⟩
  rw [defect] at t
  rw [m]
  rw [eq,← onAxis P,same,energy] at t
  rw [eq];linarith

omit [LinearOrder I] in
theorem distance : alignedTop P Q a b s → value P Q a b s := by
  rintro ⟨e,t⟩
  rw [value,err,norm_sub_sq_real,t,e]
  ring
end
end Truncation
