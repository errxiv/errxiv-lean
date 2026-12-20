import JointPrice
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ)

theorem inside (hx : (supp x).card ≤ k) (l : optimal A k) : free A x := by
  intro h z t
  have b : supp h ⊆ supp x := by
    intro i v
    by_contra u
    have le : (if x i = 0 then |h i| else 0) ≤ outside x h :=
      single_le_sum (f:=fun j => if x j = 0 then |h j| else 0)
        (fun j _ => by by_cases t : x j = 0 <;> simp [t]) (mem_univ i)
    simp [Sparse.mem] at u
    simp [u,t,(Sparse.mem h i).mp v] at le
  by_contra p
  have j := WeakSpark.minimal A k l h z p
  have q := card_le_card b
  have n := WeakSpark.positive h p
  omega

theorem lift (hx : (supp x).card ≤ k) (l : optimal A k) {e q : ℝ}
    (p : 0 ≤ e) (r : 0 ≤ q) (gap : q+e < 1) (w : near A x e q) : strictDual A x := by
  obtain ⟨v,n,o⟩ := w
  let t := (1-q+e)/2
  have m : e < t := by unfold t;linarith
  have u := p.trans_lt m
  let a₀ := fun i => sign (x i)-v (a A i)
  have h : ∀ i ∈ supp x, |a₀ i / t| ≤ 1 := by
    intro i hi
    rw [abs_div,abs_of_pos u,div_le_one u]
    have d : (a₀ i)^2 ≤ E a₀ (supp x) :=
      single_le_sum (f:=fun j => (a₀ j)^2) (fun j _ => sq_nonneg _) hi
    apply le_of_sq_le_sq _ u.le
    rw [sq_abs]
    refine d.trans ?_
    have s : norm2 (supp x) a₀ ≤ t := n.trans m.le
    rw [norm2,Real.sqrt_le_iff] at s
    exact s.2
  obtain ⟨f,s,c⟩ := (box A k 1 zero_le_one).mp ((RangeCert.weak A k).mpr l)
    (supp x) hx _ h
  refine ⟨inside A k x hx l,q+t,by linarith,by unfold t;linarith,v+t • f,fun i =>
    ⟨fun hi => ?_,fun hi => ?_⟩⟩
  · change v (a A i) + t * f (A (basis i)) = _
    rw [s i ((Sparse.mem x i).mpr hi),mul_div_cancel₀ _ u.ne']
    unfold a₀
    ring
  · have b : i ∉ supp x := by simp [Sparse.mem,hi]
    change |v (a A i) + t * f (A (basis i))| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (o i b) ?_)
    rw [abs_mul,abs_of_pos u]
    exact mul_le_of_le_one_right u.le (c i (mem_compl.mpr b))

theorem bridge (hx : (supp x).card ≤ k) (l : optimal A k) (app : approximate A x) :
    strictDual A x := by
  obtain ⟨e,q,p,r,g,w⟩ := app
  exact lift A k x hx l p r (by linarith) w
end
end CompleteEight
