import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Diverse Beam Search (P096), PDF p.4, Equation (3) and Algorithm 1 line 5: the
augmented search objective `Θ(y) + Σ_{h<g} λ_g ∆(y, Y^h_{[t]})`.

Boundary: two candidate continuations of one group at one time step, previous groups fixed,
over the exact reals.  `Θ` is the joint log-score and `d` the already-accumulated diversity
term `Σ_{h<g} ∆(·, Y^h)`, so the augmented score is `Θ + λ * d`.  With the paper's convention
(`∆` a dissimilarity, hence a bonus for differing, and `λ ≥ 0`), a raw log-score advantage
strictly smaller than the `λ`-weighted diversity advantage makes the other candidate win the
augmented comparison.  The identity is linear, so it holds for any real `λ`.  No claim about
beam widths, the dictionary-wide argmax, or the `T + G` parallel schedule.
-/

namespace DiverseBeamP096

/-- Algorithm 1, line 5: augment a joint log-score by the `λ`-weighted diversity term
accumulated against the previously optimized groups. -/
noncomputable def augmented (Θ d lam : ℝ) : ℝ := Θ + lam * d

/-- p.4, Eq. (3): if candidate `a`'s raw log-score advantage over `b` is smaller than `b`'s
`λ`-weighted diversity advantage, then `b` overtakes `a` in the augmented ranking. -/
theorem rerank_of_diversity_dominates (Θa Θb da db lam : ℝ)
    (h : Θa - Θb < lam * (db - da)) :
    augmented Θa da lam < augmented Θb db lam := by
  have hexpand : lam * (db - da) = lam * db - lam * da := by ring
  rw [hexpand] at h
  simp only [augmented]
  linarith

end DiverseBeamP096
