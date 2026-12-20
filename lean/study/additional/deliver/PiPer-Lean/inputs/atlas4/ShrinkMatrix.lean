import RankOne
open scoped RealInnerProductSpace
open Finset
namespace SpectralFit
noncomputable section
variable {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I]
variable (P Q : BasisPair I M N) (a b w : I → ℝ)

def cut (i : I) := max (a i - w i) 0
def shape (t : I → ℝ) := Antitone t ∧ ∀ i, 0 ≤ t i
def loss := ‖matrix P a - matrix Q b‖^2/2 + ∑ i, w i*b i
def cost := ∑ i, ((a i-b i)^2/2 + w i*b i)
def defect := ∑ i,a i*b i - ⟪matrix P a,matrix Q b⟫
theorem expand : loss P Q a b w = cost a b w + defect P Q a b := by
  unfold loss cost defect
  rw [norm_sub_sq_real,norm,norm]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_div,mul_assoc,← mul_sum]
  ring
theorem aligned : defect P P a b = 0 := by
  unfold defect matrix
  rw [sum_inner]
  apply sub_eq_zero.mpr
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_left,(ortho P).inner_right_fintype]
omit [Fintype I] in
theorem ordered (ma : Antitone a) (mw : Monotone w) : shape (cut a w) := by
  exact ⟨fun _ _ h => max_le_max (sub_le_sub (ma h) (mw h)) le_rfl, fun _ => le_max_right _ _⟩

theorem scalar (x y t : ℝ) (h : 0 ≤ y) :
    (x-max (x-t) 0)^2/2 + t*max (x-t) 0 + (y-max (x-t) 0)^2/2 ≤ (x-y)^2/2+t*y := by
  rcases le_total (x-t) 0 with e|e
  · rw [max_eq_right e]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg e h]
  · rw [max_eq_left e]
    exact le_of_eq (by ring)

omit [LinearOrder I] in
theorem distance (n : ∀ i, 0 ≤ b i) :
    cost a (cut a w) w + ∑ i,(b i-cut a w i)^2/2 ≤ cost a b w := by
  unfold cost cut
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => scalar _ _ _ (n i))

theorem sharp (ha : shape a) (hb : shape b) :
    loss P P a (cut a w) w + (∑ i,(b i-cut a w i)^2/2) + defect P Q a b ≤
      loss P Q a b w ∧ 0 ≤ defect P Q a b := by
  rw [expand,aligned,add_zero,expand]
  exact ⟨add_le_add (distance a b w hb.2) le_rfl,
    sub_nonneg.mpr (traceBound _ _ _ _ ha.1 hb.1 ha.2 hb.2)⟩

def best := ∀ (R : BasisPair I M N) (s : I → ℝ), shape s → loss P Q a b w ≤ loss P R a s w
def reference := loss P Q a b w ≤ loss P P a (cut a w) w
def tie := loss P Q a b w = loss P P a (cut a w) w
def matching := b = cut a w ∧ defect P Q a b = 0

theorem optimum (ha : shape a) : best P P a (cut a w) w := by
  intro R s hs
  have h := sharp P R _ _ w ha hs
  linarith [show 0 ≤ ∑ i,(s i-cut a w i)^2/2 from sum_nonneg fun _ _ => by positivity]

theorem compare (ha : shape a) (mw : Monotone w) :
    best P Q a b w → reference P Q a b w := fun h => h P _ (ordered _ _ ha.1 mw)
theorem necessary (ha : shape a) (hb : shape b) :
    reference P Q a b w → matching P Q a b w := by
  intro ref
  unfold reference at ref
  have h := sharp P Q a b w ha hb
  have zz (i : I) (_ : i ∈ univ) : 0 ≤ (b i-cut a w i)^2/2 := by positivity
  have eq : (∑ i,(b i-cut a w i)^2/2) = 0 := by linarith [sum_nonneg zz]
  refine ⟨?_,by linarith⟩
  ext i
  have e := (sum_eq_zero_iff_of_nonneg zz).mp eq i (mem_univ i)
  nlinarith [sq_nonneg (b i-cut a w i)]
theorem sufficient : matching P Q a b w → tie P Q a b w := by
  rintro ⟨e,h⟩
  unfold tie
  rw [expand,h,expand,aligned,e]
theorem recover (ha : shape a) : tie P Q a b w → best P Q a b w := by
  intro e R s hs
  exact le_trans (le_of_eq e) (optimum P a w ha R s hs)
end
end SpectralFit
