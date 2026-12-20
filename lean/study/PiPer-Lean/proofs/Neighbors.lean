import SlopeBound
open scoped RealInnerProductSpace
namespace PaperLab.Neighbors
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ)

/-- Same f, g and L at both sources. The roles of x and y in the printed
    estimates are reversed, including the evaluation point and displacement. -/
def eq24A := ∀ x y, f x ≤ f y + ⟪g y, x-y⟫ + L/2 * ‖x-y‖^2

theorem reverseNames : eq24A f g L ↔ SlopeBound.upper f g L :=
  ⟨fun h x y => h y x, fun h x y => h y x⟩

theorem shared24 (d : SlopeBound.hasG f g) (lip : SlopeBound.bounded g L) :
    eq24A f g L ∧ SlopeBound.upper f g L := by
  have a := SlopeBound.descent f g L d (SlopeBound.weak g L lip)
  exact ⟨(reverseNames f g L).mpr a, a⟩

/-- A tempting mistranslation evaluates the gradient at the other endpoint.
    It too is true! Apply the usual estimate to -f and reverse the segment. -/
theorem otherEndpoint (d : SlopeBound.hasG f g) (lip : SlopeBound.bounded g L) :
    ∀ x y, f x ≤ f y + ⟪g x, x-y⟫ + L/2 * ‖x-y‖^2 := by
  have dn : SlopeBound.hasG (-f) (-g) := by
    intro x
    change HasFDerivAt (-f) (innerSL ℝ (-(g x))) x
    rw [map_neg]
    exact (d x).neg
  have l : SlopeBound.bounded (-g) L := by
    intro x y
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev (g y)]
    exact lip x y
  intro x y
  have v := (shared24 (-f) (-g) L dn l).2 x y
  rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, inner_neg_left, ← neg_sub x y,
    inner_neg_right, norm_neg] at v
  linarith

/-- Comparing only truth values misses this translation error.
    f(t)=t², L=2. At (1,0), the right sides are 1 and 3. -/
theorem differentValue :
    ((0:ℝ)^2 + (2*0)*(1-0) + 2/2*(1-0)^2 = 1) ∧
    ((0:ℝ)^2 + (2*1)*(1-0) + 2/2*(1-0)^2 = 3) := by norm_num

/-- At most one on a midpoint-closed domain. Finite objective values only. -/
def minOn {X : Type} (S : Set X) (F : X → ℝ) (x : X) :=
  x ∈ S ∧ ∀ y ∈ S, F x ≤ F y

def strictHalf {X : Type} (S : Set X) (F : X → ℝ) (m : X → X → X) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → m x y ∈ S ∧ 2*F (m x y) < F x+F y

theorem atMostOne {X : Type} {S : Set X} {F : X → ℝ} {m : X → X → X}
    (h : strictHalf S F m) : Set.Subsingleton {x | minOn S F x} := by
  intro x hx y hy
  by_contra ne
  obtain ⟨z,lt⟩ := h x hx.1 y hy.1 ne
  linarith only [lt, hx.2 _ z, hy.2 _ z]

/-- The second source uses a single objective, and the first a sum of two. -/
theorem sumCase (a b : E → ℝ)
    (h : ∀ x y : E, x ≠ y → ∀ t : ℝ, 0 < t → t < 1 →
      (a+b) (t • x + (1-t) • y) < t*(a+b) x + (1-t)*(a+b) y) :
    Set.Subsingleton {x | ∀ y, a x + b x ≤ a y + b y} := by
  have k : strictHalf Set.univ (a+b) (fun x y => (1/2:ℝ) • x + (1-1/2:ℝ) • y) := by
    intro x _ y _ ne
    exact ⟨Set.mem_univ _, by linarith only [h x y ne (1/2) (by norm_num) (by norm_num)]⟩
  intro x hx y hy
  exact atMostOne k (show x ∈ {z | minOn Set.univ (a+b) z} from ⟨Set.mem_univ _, fun z _ => hx z⟩)
    (show y ∈ {z | minOn Set.univ (a+b) z} from ⟨Set.mem_univ _, fun z _ => hy z⟩)

theorem openDomain :
    strictHalf {x : ℝ | 0 < x} (fun x => x^2) (fun x y => (x+y)/2) ∧
    ¬ ∃ x, minOn {x : ℝ | 0 < x} (fun x => x^2) x := by
  constructor
  · intro x hx y hy ne
    change 0 < x at hx
    change 0 < y at hy
    exact ⟨show 0 < (x+y)/2 by linarith, by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]⟩
  · rintro ⟨x, (hx : 0 < x), hd⟩
    have lt := hd (x/2) (show 0 < x/2 by linarith)
    nlinarith [sq_pos_of_pos hx]

end
end PaperLab.Neighbors
