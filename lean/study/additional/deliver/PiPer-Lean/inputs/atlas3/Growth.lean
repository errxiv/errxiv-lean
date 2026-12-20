import Orders
namespace Orders
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a : I → H} {k : ℕ} {δ : ℝ}

theorem inductionBound (hk : 2 ≤ k) (hr : RIP a k δ) (x : I → ℝ) (s : Finset I)
    (big : k ≤ s.card) :
    |((k:ℝ)-1)*gap a x s + ((s.card:ℝ)-k)*diag a x s| ≤ ((s.card:ℝ)-1)*δ*E x s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_or_lt_of_le big with e|lt
    · rw [← e,sub_self,zero_mul,add_zero,abs_mul,abs_of_nonneg
        (show (0:ℝ) ≤ k-1 by exact sub_nonneg.mpr (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk)),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hr s e.ge x) (by
        have : (2:ℝ) ≤ k := by exact_mod_cast hk
        linarith)
    have pos : (0:ℝ) < s.card - 2 := sub_pos.mpr (by exact_mod_cast lt_of_le_of_lt hk lt)
    have each (i : I) (hi : i ∈ s) :
        |((k:ℝ)-1)*gap a x (s.erase i) + (((s.card:ℝ)-1)-k)*diag a x (s.erase i)| ≤
        ((s.card:ℝ)-2)*δ*E x (s.erase i) := by
      have er := Finset.card_erase_of_mem hi
      have v := ih _ (Finset.erase_ssubset hi) (by rw [er];omega)
      rw [er,Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one,
        show (s.card:ℝ)-1-1 = s.card-2 by ring] at v
      exact v
    have t := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum each)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,eraseGap] at t
    have dd : (∑ i ∈ s, diag a x (s.erase i)) = ((s.card:ℝ)-1)*diag a x s := eraseSum _ _
    have ee : (∑ i ∈ s, E x (s.erase i)) = ((s.card:ℝ)-1)*E x s := eraseSum _ _
    rw [dd,ee] at t
    apply (mul_le_mul_iff_of_pos_left pos).mp
    rw [← abs_of_pos pos,← abs_mul]
    convert t using 1
    · congr 1
      ring
    · rw [abs_of_pos pos]
      ring

theorem extrapolate (hk : 2 ≤ k) (hr : RIP a k δ) (x : I → ℝ)
    (s : Finset I) (big : k ≤ s.card) :
    (k:ℝ)*|gap a x s| ≤ (2*(s.card:ℝ)-k)*δ*E x s := by
  have a1 := inductionBound hk hr x s big
  have a2 := pairBound hk hr x s
  have p : (0:ℝ) < s.card - 1 := sub_pos.mpr
    (by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 2) hk) big)
  have u : (0:ℝ) ≤ s.card - k := sub_nonneg.mpr (by exact_mod_cast big)
  have v : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
  let c := ((k:ℝ)-1)*gap a x s + (s.card-k:ℝ)*diag a x s
  let d := (s.card:ℝ)*diag a x s - gap a x s
  have eq : ((s.card:ℝ)-1)*k*gap a x s = s.card*c - ((s.card:ℝ)-k)*d := by unfold c d;ring
  apply (mul_le_mul_iff_of_pos_left p).mp
  rw [← mul_assoc,← abs_of_nonneg (mul_nonneg p.le (Nat.cast_nonneg k)),← abs_mul,eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg v]
  exact (add_le_add (mul_le_mul_of_nonneg_left a1 v) (mul_le_mul_of_nonneg_left a2 u)).trans
    (by ring_nf;exact le_rfl)

theorem global (hk : 2 ≤ k) (hr : RIP a k δ) (hd : 0 ≤ δ) (n : ℕ) (big : k ≤ n) :
    RIP a n ((2*(n:ℝ)/k-1)*δ) := by
  have p : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hk
  intro s hs x
  have en : 0 ≤ E x s := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases c : k ≤ s.card
  · apply (mul_le_mul_iff_of_pos_left p).mp
    refine (extrapolate hk hr x s c).trans ?_
    have u : (s.card:ℝ) ≤ n := by exact_mod_cast hs
    calc
      _ ≤ (2*(n:ℝ)-k)*δ*E x s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd) en
      _ = _ := by field_simp
  · refine (hr s (le_of_not_ge c) x).trans (mul_le_mul_of_nonneg_right ?_ en)
    have u : (k:ℝ) ≤ n := by exact_mod_cast big
    have b : 1 ≤ (2*(n:ℝ)/k-1) := by rw [le_sub_iff_add_le,le_div_iff₀ p];linarith
    exact le_mul_of_one_le_left hd b
end Orders
