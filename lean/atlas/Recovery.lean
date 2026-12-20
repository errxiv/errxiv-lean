import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith

/- A common kernel for W2127455914, Thm IV.1, and W2147846067, Thm 1.1.
   The signal is a family of rows. The measurement map acts on the whole family.
   No restricted isometry or probabilistic assumption is used. -/
namespace Recovery
variable {ι E F : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [AddCommGroup F]
variable (A : (ι → E) →+ F) (c : ι → E → ℝ) (S : Finset ι)

def mass (s : Finset ι) (x : ι → E) : ℝ := ∑ i ∈ s, c i (x i)

def Unique : Prop :=
  ∀ x : ι → E, (∀ i, i ∉ S → x i = 0) →
    ∀ y : ι → E, A y = A x → y ≠ x → mass c Finset.univ x < mass c Finset.univ y

def NSP : Prop :=
  ∀ h : ι → E, A h = 0 → h ≠ 0 → mass c S h < mass c Sᶜ h

def BelowHalf : Prop :=
  ∀ h : ι → E, A h = 0 → h ≠ 0 → 2 * mass c S h < mass c Finset.univ h

omit [AddCommGroup E] in
theorem split (x : ι → E) :
    mass c S x + mass c Sᶜ x = mass c Finset.univ x :=
  Finset.sum_add_sum_compl S (fun i => c i (x i))

theorem nsp_iff_belowHalf : NSP A c S ↔ BelowHalf A c S := by
  constructor
  · intro H h ha hn
    linarith only [H h ha hn, split c S h]
  · intro H h ha hn
    linarith only [H h ha hn, split c S h]

-- Necessity uses only zero cost at zero and symmetry.
theorem necessary (zero : ∀ i, c i 0 = 0) (sym : ∀ i x, c i (-x) = c i x)
    (recovers : Unique A c S) : NSP A c S := by
  intro h ha hn
  let x : ι → E := fun i => if i ∈ S then h i else 0
  let y := x - h
  have hx : ∀ i, i ∉ S → x i = 0 := by intro i hi; simp [x, hi]
  have hy : A y = A x := by simp [y, map_sub, ha]
  have ne : y ≠ x := by
    intro he
    exact hn (by simpa [y] using (sub_eq_zero.mpr he : y - x = 0))
  have l : mass c S x = mass c S h := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [x, hi]
  have r : mass c Sᶜ x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hx i (Finset.mem_compl.mp hi), zero]
  have u : mass c S y = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [y,x,hi,zero]
  have v : mass c Sᶜ y = mass c Sᶜ h := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [y,hx i (Finset.mem_compl.mp hi),sym]
  linarith only [recovers x hx y hy ne, split c S x, split c S y, l, r, u, v]

theorem sufficient (zero : ∀ i, c i 0 = 0)
    (tri : ∀ i x y, c i (x - y) ≤ c i x + c i y)
    (nsp : NSP A c S) : Unique A c S := by
  intro x hx y hy ne
  have gap := nsp (y - x) (by rw [map_sub,hy,sub_self]) (sub_ne_zero.mpr ne)
  have bound : mass c S x ≤ mass c S y + mass c S (y - x) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa using tri i (y i) (y i - x i)
  have eq : mass c Sᶜ (y - x) = mass c Sᶜ y := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hx i (Finset.mem_compl.mp hi)]
  have z : mass c Sᶜ x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hx i (Finset.mem_compl.mp hi), zero]
  linarith only [gap,bound,eq,z,split c S x,split c S y]

theorem recovery_iff (zero : ∀ i, c i 0 = 0) (sym : ∀ i x, c i (-x) = c i x)
    (tri : ∀ i x y, c i (x - y) ≤ c i x + c i y) :
    Unique A c S ↔ NSP A c S :=
  ⟨necessary A c S zero sym, sufficient A c S zero tri⟩

-- W2127455914, PDF page 4. We allow nonnegative weights including zero.
theorem weighted (B : (ι → ℝ) →+ F) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Unique B (fun i t => w i * |t|) S ↔ NSP B (fun i t => w i * |t|) S := by
  apply recovery_iff
  · intro i; simp
  · intro i x; simp
  · intro i x y
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (abs_sub x y) (hw i)

-- W2147846067, PDF page 2. Columns all use the same measurement map.
def columns {r : ℕ} (B : (ι → ℝ) →+ F) : (ι → Fin r → ℝ) →+ (Fin r → F) where
  toFun x j := B (fun i => x i j)
  map_zero' := by ext j; exact map_zero B
  map_add' x y := by ext j; exact map_add B (fun i => x i j) (fun i => y i j)

theorem multiple {r : ℕ} (B : (ι → ℝ) →+ F) (q : (Fin r → ℝ) → ℝ)
    (zero : q 0 = 0) (sym : ∀ x, q (-x) = q x)
    (tri : ∀ x y, q (x-y) ≤ q x + q y) :
    Unique (columns B) (fun _ => q) S ↔ NSP (columns B) (fun _ => q) S :=
  recovery_iff _ _ _ (fun _ => zero) (fun _ => sym) (fun _ => tri)

#print axioms necessary
#print axioms sufficient
#print axioms nsp_iff_belowHalf
#print axioms weighted
#print axioms multiple
end Recovery
