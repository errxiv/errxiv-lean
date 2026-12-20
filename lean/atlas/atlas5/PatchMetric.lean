import Fused
import Hilbert

/- Reduced real, frozen-coordinate model to test implications from (40) and
   scalar soft thresholding. No assertion about an image-dependent SVD update. -/
namespace PatchMetric
noncomputable section
structure Pic where
  x : ℝ
  y : ℝ
  z : ℝ

structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

-- Two patches (x,y) and (x,z). First basis is rotated, second unchanged.
def analysis (p : Pic) : Four :=
  ⟨(3*p.x+4*p.y)/5,(-4*p.x+3*p.y)/5,p.x,p.z⟩

def back (u : Four) : Pic :=
  ⟨(3*u.a-4*u.b)/5+u.c,(4*u.a+3*u.b)/5,u.d⟩

def synth (u : Four) : Pic :=
  ⟨(back u).x / 2,(back u).y,(back u).z⟩

def sq (k : ℝ) (p q : Pic) := k*(p.x-q.x)^2+(p.y-q.y)^2+(p.z-q.z)^2
def energy (u v : Four) := (u.a-v.a)^2+(u.b-v.b)^2+(u.c-v.c)^2+(u.d-v.d)^2
def dot (p q : Pic) := p.x*q.x+p.y*q.y+p.z*q.z
def ip (u v : Four) := u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d
def soft4 (t : ℝ) (u : Four) : Four :=
  ⟨Fused.soft t u.a,Fused.soft t u.b,Fused.soft t u.c,Fused.soft t u.d⟩
def step (t : ℝ) (p : Pic) := synth (soft4 t (analysis p))
def update (t r : ℝ) (p : Pic) : Pic :=
  ⟨r*(step t p).x,r*(step t p).y,r*(step t p).z⟩
def nonexp (k : ℝ) (T : Pic → Pic) := ∀ p q, sq k (T p) (T q) ≤ sq k p q

theorem adjoint (p : Pic) (u : Four) : ip (analysis p) u = dot p (back u) := by
  unfold ip analysis dot back;dsimp;ring

theorem count (p : Pic) : back (analysis p) = ⟨2*p.x,p.y,p.z⟩ := by
  simp [back,analysis];constructor <;> ring

theorem left (p : Pic) : synth (analysis p) = p := by
  simp [synth,count]

theorem exact (p q : Pic) : energy (analysis p) (analysis q) = sq 2 p q := by
  simp only [energy,analysis,sq];ring

theorem gap (u v : Four) : energy u v - sq 2 (synth u) (synth v) =
    (((3*(u.a-v.a)-4*(u.b-v.b))/5)-(u.c-v.c))^2 / 2 := by
  simp only [energy,sq,synth,back];ring

theorem shrink (t : ℝ) (ht : 0 ≤ t) (x y : ℝ) :
    (Fused.soft t x-Fused.soft t y)^2 ≤ (x-y)^2 := by
  have h := Proximal.of_cert _ _ (Fused.threshold ht) x y
  nlinarith [sq_nonneg (x-y-(Fused.soft t x-Fused.soft t y))]

theorem preserve (t : ℝ) (ht : 0 ≤ t) : nonexp 2 (step t) := by
  intro p q
  let u := analysis p
  let v := analysis q
  have a : energy (soft4 t u) (soft4 t v) ≤ energy u v := by
    simp only [energy,soft4]
    exact add_le_add (add_le_add (add_le_add (shrink t ht _ _) (shrink t ht _ _))
      (shrink t ht _ _)) (shrink t ht _ _)
  rw [← exact p q]
  unfold step
  apply le_trans _ a
  apply sub_nonneg.mp
  rw [gap]
  positivity

def p : Pic := ⟨3,4,0⟩
def q : Pic := ⟨7,8,0⟩

theorem witness : sq 1 p q = 32 ∧
    sq 1 (step 1 p) (step 1 q) = 21008/625 ∧
    sq 2 p q = 48 ∧ sq 2 (step 1 p) (step 1 q) = 29472/625 := by
  norm_num [sq,p,q,step,soft4,Fused.soft,analysis,synth,back,max_def,min_def]

theorem fails : ¬nonexp 1 (step 1) ∧ ¬nonexp 1 (update 1 (100/101)) := by
  constructor <;> intro h <;> have b := h p q <;>
    norm_num [sq,p,q,step,soft4,Fused.soft,analysis,synth,back,max_def,min_def,update] at b
end
end PatchMetric
