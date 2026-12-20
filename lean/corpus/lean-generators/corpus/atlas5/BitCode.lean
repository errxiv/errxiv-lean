import BitSystem
open Finset Real Orders
namespace BitSystem
noncomputable section
variable {r m : ℕ} (t : Fin m → Sample r)
def code (i : Fin r) (k : Fin m) := (t k).1 i
def col (i : Label r) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun k => ψ i (t k) / √m)
def seen := ∀ i : Label r, col t i ≠ 0

theorem visible (p : 0 < m) : seen t ↔ Function.Injective (code t) := by
  have pos : (0:ℝ) < √m := by positivity
  constructor
  · intro h i j e
    by_contra g
    apply h ⟨(i,j),g⟩
    ext k
    change ψ ⟨(i,j),g⟩ (t k) / √m = 0
    have v : (t k).1 i = (t k).1 j := congrFun e k
    simp [ψ,v]
  · intro h i e
    apply i.property
    apply h
    ext k
    have f : ψ i (t k) / √m = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x k) e
    by_contra g
    change (t k).1 i.val.1 ≠ (t k).1 i.val.2 at g
    simp [ψ,g,pos.ne',div_eq_zero_iff] at f
    split at f <;> norm_num at f

theorem capacity (p : 0 < m) :
    (∃ s : Fin m → Sample r, seen s) ↔ r ≤ 2^m := by
  have size : Fintype.card (Fin m → Bool) = 2^m := by simp [Fintype.card_fun]
  constructor
  · rintro ⟨s,b⟩
    have d := Fintype.card_le_of_injective _ ((visible s p).mp b)
    rwa [size,Fintype.card_fin] at d
  · intro b
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card (Fin m → Bool) by simpa only [Fintype.card_fin,size] using b)
    let s : Fin m → Sample r := fun k => (fun i => f i k,fun _ => false)
    exact ⟨s,(visible s p).mpr f.injective⟩

theorem ripTest {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : I → H) (δ : ℝ) :
    RIP a 1 δ ↔ ∀ i, |‖a i‖^2-1| ≤ δ := by
  constructor
  · intro h i
    simpa [gap,W,E] using h {i} (by simp) (fun _ => 1)
  · intro h s hs x
    rcases (Nat.eq_zero_or_pos s.card) with e|p
    · simp [card_eq_zero.mp e,gap,E,W]
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
      simp only [gap,W,E,sum_singleton,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      rw [show x i ^ 2 * ‖a i‖ ^ 2 - x i ^ 2 = (‖a i‖^2 - 1) * x i ^ 2 by ring,
          abs_mul,abs_of_nonneg (sq_nonneg (x i))]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem blind (p : 0 < m) (large : 2^m < r) (δ : ℝ) (small : δ < 1) :
    ¬ RIP (col t) 1 δ := by
  intro h
  apply (not_le.mpr large)
  apply (capacity p).mp
  refine ⟨t,fun i b => ?_⟩
  have d := (ripTest (col t) δ).mp h i
  rw [b] at d
  norm_num at d
  linarith
end
end BitSystem
