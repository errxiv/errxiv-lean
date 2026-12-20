import Uniform
import Mathlib.Analysis.Normed.Group.Basic
open Uniform
namespace Hard
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def cut (s : Finset I) (x : I → ℝ) (i : I) := if i ∈ s then x i else 0
def dist1 (x y : I → ℝ) := M Finset.univ (x-y)
def fits (s : Finset I) (z : I → ℝ) := ∀ i, i ∉ s → z i = 0
def sparse (k : ℕ) (z : I → ℝ) := ∃ s : Finset I, s.card ≤ k ∧ fits s z
variable (x : I → ℝ) (s : Finset I)
def maximum := ∀ t : Finset I, t.card ≤ s.card → M t x ≤ M s x
def tail := ∀ t : Finset I, t.card ≤ s.card → M sᶜ x ≤ M tᶜ x
def best := ∀ z, sparse s.card z → dist1 x (cut s x) ≤ dist1 x z
def allCuts := ∀ t : Finset I, t.card ≤ s.card → dist1 x (cut s x) ≤ dist1 x (cut t x)
def largest := ∀ i ∈ s, ∀ j ∉ s, |x j| ≤ |x i|
omit [DecidableEq I] in
theorem triangle (y z : I → ℝ) : dist1 x z ≤ dist1 x y + dist1 y z := by
  unfold dist1 M
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Pi.sub_apply]
  simpa using abs_add_le (x i - y i) (y i - z i)

omit [Fintype I] in
theorem sparseCut : sparse s.card (cut s x) :=
  ⟨s,le_rfl,fun i hi => by simp [cut,hi]⟩

theorem error : dist1 x (cut s x) = M sᶜ x := by
  have e : M s (x-cut s x) = 0 := Finset.sum_eq_zero fun i hi => by simp [cut,hi]
  have f : M sᶜ (x-cut s x) = M sᶜ x := Finset.sum_congr rfl
    fun i hi => by simp [cut,Finset.mem_compl.mp hi]
  unfold dist1
  rw [← Uniform.split s,e,f,zero_add]

theorem slack (z : I → ℝ) (h : fits s z) : M sᶜ x ≤ dist1 x z := by
  have f : M sᶜ (x-z) = M sᶜ x := Finset.sum_congr rfl
    fun i hi => by simp [h i (Finset.mem_compl.mp hi)]
  unfold dist1
  rw [← Uniform.split s,f]
  exact le_add_of_nonneg_left (Uniform.nonneg _ _)

theorem tailRule : maximum x s ↔ tail x s := by
  constructor <;> intro m t ht <;> linarith [m t ht,Uniform.split t x,Uniform.split s x]
theorem cutRule : allCuts x s ↔ tail x s := by simp only [allCuts,tail,error]
theorem bestRule : tail x s → best x s := by
  rintro h z ⟨t,ht,v⟩
  rw [error]
  exact (h t ht).trans (slack x t z v)
theorem restrictRule : best x s → allCuts x s := fun h t ht =>
  h _ ⟨t,ht,fun i hi => by simp [cut,hi]⟩

omit [Fintype I] in
theorem exchange : maximum x s → largest x s := by
  intro h i hi j hj
  have ne : j ∉ s.erase i := fun u => hj (Finset.mem_of_mem_erase u)
  have e := h (insert j (s.erase i)) (by
    rw [Finset.card_insert_of_not_mem ne,Finset.card_erase_add_one hi])
  unfold M at e
  rw [Finset.sum_insert ne] at e
  linarith [Finset.sum_erase_add s (fun a => |x a|) hi]

omit [Fintype I] in
theorem select : largest x s → maximum x s := by
  intro h t ht
  have cmp : M (t \ s) x ≤ M (s \ t) x := by
    rcases (s \ t).eq_empty_or_nonempty with e|e
    · have a := Finset.card_sdiff_add_card_inter s t
      have b := Finset.card_sdiff_add_card_inter t s
      rw [Finset.inter_comm t] at b
      rw [e,Finset.card_empty] at a
      have z : (t \ s).card = 0 := by omega
      simp [M,e,Finset.card_eq_zero.mp z]
    obtain ⟨i,hi,m⟩ := (s \ t).exists_min_image (fun j => |x j|) e
    have a := Finset.card_sdiff_add_card_inter s t
    have b := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t] at b
    have card : (t \ s).card ≤ (s \ t).card := by omega
    calc
      M (t \ s) x ≤ ∑ _j ∈ t \ s, |x i| := Finset.sum_le_sum fun j hj =>
        h i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2
      _ ≤ ∑ _j ∈ s \ t, |x i| := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (abs_nonneg _)
      _ ≤ _ := Finset.sum_le_sum m
  have a := Finset.sum_inter_add_sum_diff s t (fun i => |x i|)
  have b := Finset.sum_inter_add_sum_diff t s (fun i => |x i|)
  rw [Finset.inter_comm t] at b
  unfold M at *
  linarith

theorem recovery (h : largest x s) (z : I → ℝ) (hz : sparse s.card z) :
    dist1 (cut s x) z ≤ 2*dist1 x z := by
  have b := bestRule x s ((tailRule x s).mp (select x s h)) z hz
  have symm : dist1 (cut s x) x = dist1 x (cut s x) :=
    Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply,abs_sub_comm (cut s x i)]
  linarith [triangle (cut s x) x z]

theorem existsLargest (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ t : Finset I, t.card = k ∧ largest x t := by
  obtain ⟨s0,_,cs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset I).card by simpa using hk)
  let c := Finset.univ.filter (fun s : Finset I => s.card ≤ k)
  obtain ⟨t,ht,ma⟩ := c.exists_max_image (fun a => M a x) ⟨s0,by simp [c,cs]⟩
  have ct := (Finset.mem_filter.mp ht).2
  obtain ⟨u,sub,_,cu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ct (by simpa using hk)
  refine ⟨u,cu,exchange x u ?_⟩
  intro z hz
  rw [cu] at hz
  exact (ma z (by simp [c,hz])).trans (Finset.sum_le_sum_of_subset_of_nonneg
    sub (fun _ _ _ => abs_nonneg _))

theorem optimalFactor {C : ℝ}
    (h : ∀ (v : Bool → ℝ) (t : Finset Bool), largest v t →
      ∀ z, sparse t.card z → dist1 (cut t v) z ≤ C*dist1 v z) : 2 ≤ C := by
  let v := fun _ : Bool => (1:ℝ)
  let z := fun i : Bool => if i then (1:ℝ) else 0
  have a : largest v {false} := by intros i hi j hj;exact le_rfl
  have b : sparse ({false}:Finset Bool).card z := by
    refine ⟨{true},by simp,?_⟩
    intro i hi
    cases i <;> simp_all [z]
  have w := h v _ a z b
  norm_num [dist1,cut,v,z,M,Fintype.sum_bool] at w
  exact w
end
end Hard
