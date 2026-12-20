import RankOne
open SpectralFit
open scoped RealInnerProductSpace
namespace KroneckerCoh
noncomputable section
variable {I J M N : Type} [Fintype M] [Fintype N]
def unit (u : I → V M) := ∀ i, ‖u i‖ = 1
def bound (u : I → V M) (c : ℝ) := ∀ i j, i ≠ j → |⟪u i,u j⟫| ≤ c
def exactMax (u : I → V M) (c : ℝ) := bound u c ∧ ∃ i j, i ≠ j ∧ |⟪u i,u j⟫| = c
variable (u : I → V M) (v : J → V N) (c : ℝ)
def tensor (ij : I × J) := outer (u ij.1) (v ij.2)
def rowcol :=
  (∀ i j k, i ≠ j → |⟪tensor u v (i,k),tensor u v (j,k)⟫| ≤ c) ∧
  (∀ i j k, i ≠ j → |⟪tensor u v (k,i),tensor u v (k,j)⟫| ≤ c)
def both := bound u c ∧ bound v c

theorem normalized (hu : unit u) (hv : unit v) : unit (tensor u v) := by
  rintro ⟨i,j⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  rw [tensor,product,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp [hu i,hv j]

theorem restrict : bound (tensor u v) c → rowcol u v c := by
  intro h
  constructor
  · exact fun i j k ne => h _ _ (fun eq => ne (congrArg Prod.fst eq))
  · exact fun i j k ne => h _ _ (fun eq => ne (congrArg Prod.snd eq))

theorem separate [Nonempty I] [Nonempty J] (hu : unit u) (hv : unit v) :
    rowcol u v c → both u v c := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  rintro ⟨x,y⟩
  constructor
  · intro l m h
    simpa only [tensor,product,one_pow,one_mul,mul_one,real_inner_self_eq_norm_sq,hv j] using x _ _ j h
  · intro l m h
    simpa only [tensor,product,one_pow,one_mul,mul_one,real_inner_self_eq_norm_sq,hu i] using y _ _ i h

theorem combine (hu : unit u) (hv : unit v) : both u v c → bound (tensor u v) c := by
  rintro ⟨a,b⟩ ⟨i,j⟩ ⟨k,l⟩ ne
  simp only [tensor,product,abs_mul]
  by_cases h : i = k
  · subst k
    have n : j ≠ l := fun e => ne (by rw [e])
    simpa only [real_inner_self_eq_norm_sq,hu i,one_pow,abs_one,one_mul] using b _ _ n
  have p := abs_real_inner_le_norm (v j) (v l)
  rw [hv j,hv l,one_mul] at p
  exact (mul_le_of_le_one_right (abs_nonneg _) p).trans (a _ _ h)

theorem maximum (hu : unit u) (hv : unit v) (a b : ℝ) (x : exactMax u a) (y : exactMax v b) :
    exactMax (tensor u v) (max a b) := by
  obtain ⟨hx,i,j,ne,e⟩ := x
  obtain ⟨hy,k,l,nh,f⟩ := y
  refine ⟨combine u v _ hu hv ⟨fun m n h => (hx m n h).trans (le_max_left _ _),
      fun m n h => (hy m n h).trans (le_max_right _ _)⟩,?_⟩
  rcases le_total a b with h|h
  · refine ⟨(i,k),(i,l),fun z => nh (congrArg Prod.snd z),?_⟩
    simp only [tensor,product,one_pow,one_mul,mul_one,real_inner_self_eq_norm_sq,hu i,f,max_eq_right h]
  · refine ⟨(i,k),(j,k),fun z => ne (congrArg Prod.fst z),?_⟩
    simp only [tensor,product,one_pow,one_mul,mul_one,real_inner_self_eq_norm_sq,hv k,e,max_eq_left h]
end
end KroneckerCoh
