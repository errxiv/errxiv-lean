import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Ring

theorem piperSelectedProof :
  (∀ (ι : Type) (l : Filter ι) (f : ℂ → ℂ) (a b : ι → ℂ),
    (∀ i, DifferentiableOn ℂ f
      (Complex.reProdIm (Set.uIcc (a i).re (b i).re) (Set.uIcc (a i).im (b i).im))) →
    Asymptotics.IsLittleO l
      (fun i =>
        (∫ x : ℝ in (a i).re..(b i).re, f ((x : ℂ) + ((a i).im : ℂ) * Complex.I)) -
        (∫ x : ℝ in (a i).re..(b i).re, f ((x : ℂ) + ((b i).im : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (a i).im..(b i).im, f (((b i).re : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (a i).im..(b i).im, f (((a i).re : ℂ) + (y : ℂ) * Complex.I)))
      (fun i => (2 * (|(b i).re - (a i).re| + |(b i).im - (a i).im|)) ^ 2)) :=
  (by
    intro ι l f a b H
    have hzero : ∀ i,
        (∫ x : ℝ in (a i).re..(b i).re, f ((x : ℂ) + ((a i).im : ℂ) * Complex.I)) -
        (∫ x : ℝ in (a i).re..(b i).re, f ((x : ℂ) + ((b i).im : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (a i).im..(b i).im, f (((b i).re : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (a i).im..(b i).im, f (((a i).re : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
      fun i => Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a i) (b i) (H i)
    exact (Asymptotics.isLittleO_zero (E' := ℂ) (fun i => (2 * (|(b i).re - (a i).re| + |(b i).im - (a i).im|)) ^ 2) l).congr_left (fun i => (hzero i).symm))
