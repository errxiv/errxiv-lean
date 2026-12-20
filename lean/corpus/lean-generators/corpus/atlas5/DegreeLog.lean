import Mathlib.Analysis.SpecialFunctions.Log.Basic
import HardProjection
open Finset Real
namespace DegreeLog
noncomputable section
def regular (n m d : ℕ) (f : ℕ → Finset ℕ) :=
  ∀ i ∈ range n, f i ⊆ range m ∧ (f i).card = d
def expands (n k d : ℕ) (f : ℕ → Finset ℕ) :=
  ∀ s ⊆ range n, 0 < s.card → s.card ≤ k → 3*d*s.card < 4*(s.biUnion f).card

variable {n m k d : ℕ} {f : ℕ → Finset ℕ}

theorem distinct (a : regular n m d f) (b : expands n k d f) (hk : 2 ≤ k) :
    Set.InjOn f (range n) := by
  intro i hi j hj eq
  by_contra ne
  have sub : ({i,j}:Finset ℕ) ⊆ range n := by
    intro l hl
    rcases mem_insert.mp hl with h|h
    · exact h.symm ▸ hi
    · exact (mem_singleton.mp h).symm ▸ hj
  have e : ({i,j}:Finset ℕ).card = 2 := by simp [ne]
  have h := b _ sub (by omega) (by omega)
  rw [e,biUnion_insert,eq] at h
  simp [(a _ hj).2] at h
  omega

theorem counting (a : regular n m d f) (inj : Set.InjOn f (range n)) (x : ℝ) (p : 0 < x) :
    (n:ℝ) * x^d ≤ (1+x)^m := by
  have sub : (range n).image f ⊆ (range m).powerset := by
    intro t h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (a i u).1
  calc
    _ = ∑ i ∈ range n, x^(f i).card := by
      rw [sum_congr rfl (g:=fun _ => x^d) (fun i hi => by rw [(a _ hi).2])]
      simp
    _ = ∑ t ∈ (range n).image f, x^t.card := by rw [sum_image inj]
    _ ≤ ∑ t ∈ (range m).powerset, x^t.card :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by simpa using (prod_one_add (f:=fun _ => x) (range m)).symm

theorem repair (C : ℝ) (p : 0 < C) (hn : 1 ≤ n) (u : (m:ℝ) ≤ C * log n)
    (a : regular n m d f) (b : expands n k d f) (hk : 2 ≤ k) :
    log n / (2 * log (2*C+2)) ≤ d := by
  let t := 2*C+2
  have ht : 1 < t := by unfold t;linarith
  have l := log_pos ht
  have pt : 0 < t := by linarith
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  have e := counting a (distinct a b hk) t⁻¹ (by positivity)
  have w := log_le_log (by positivity) e
  rw [log_mul pn.ne' (by positivity),log_pow,log_pow,log_inv] at w
  have r : log (1+t⁻¹) ≤ t⁻¹ := by linarith [log_le_sub_one_of_pos (show 0 < 1 + t⁻¹ by positivity)]
  have bound : (m:ℝ)*t⁻¹ ≤ log n / 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ pt]
    unfold t
    linarith [log_nonneg nn]
  apply (div_le_iff₀ (by linarith : 0 < 2 * log t)).mpr
  linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg m)]

def star (_ : ℕ) : Finset ℕ := {0}
theorem singleton (n : ℕ) : regular n 1 1 star ∧ expands n 1 1 star := by
  constructor
  · intro i _
    simp [star]
  · intro s _ hs hk
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    simp [star]

theorem noLower (B : ℝ) (p : 0 < B) (N : ℕ) :
    ∃ n > N, 2 < n ∧ regular n 1 1 star ∧ expands n 1 1 star ∧
      1 ≤ log n ∧ 1 < B * log n := by
  obtain ⟨n,h⟩ := exists_nat_gt (max (max (N:ℝ) 2) (exp (max 1 (1/B))))
  have v := (max_lt_iff.mp h)
  have q := log_lt_log (exp_pos _) v.2
  rw [log_exp] at q
  have y := (max_lt_iff.mp q)
  have a : (N:ℝ) < n := (max_lt_iff.mp v.1).1
  have b : (2:ℝ) < n := (max_lt_iff.mp v.1).2
  exact ⟨n,by exact_mod_cast a,by exact_mod_cast b,(singleton n).1,(singleton n).2,
    y.1.le,by rw [mul_comm];exact (div_lt_iff₀ p).mp y.2⟩
end
end DegreeLog
