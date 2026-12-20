import MedianCases
import Extremal
open Atlas Uniform Fibres
namespace Tables
noncomputable section
def off {n : ℕ} (a : ℝ) (i j : Fin n) := if i=j then (0:ℝ) else a
def data (n : ℕ) (a : ℝ) : Model n (V n) where
  A := AddMonoidHom.id _
  G := off a
  k := 2
  C := 2
  μ := 1
  positive := by norm_num
  nonneg := by norm_num
  diag := by simp [off]
  symm := by intro i j;by_cases e : i=j <;> simp [off,e,Ne.symm]

variable {n : ℕ} (a : ℝ)
theorem rank : lower (data n a) := fun _ e ne => (ne e).elim
theorem pos : determined (data n a) := fun _ _ _ _ _ e _ => e
theorem strong : Atlas.strong (data n a) := by
  intro s _ x hx
  change x = 0 at hx
  subst x
  simp [M]
theorem product (s : Finset (Fin n)) (x y : V n) :
    Descent.cross (off a) s x y = a * ((∑ i ∈ s,x i)*(∑ j ∈ s,y j) - ∑ i ∈ s,x i*y i) := by
  have e (i j : Fin n) : off a i j*x i*y j = a*(x i*y j - if i=j then x i*y j else 0) := by
    by_cases h : i=j <;> simp [off,h];ring
  unfold Descent.cross
  have z (i : Fin n) (hi : i ∈ s) : (∑ j ∈ s, if i=j then x i*y j else 0) = x i*y i := by
    rw [Finset.sum_ite_eq,if_pos hi]
  simp_rw [e,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_congr (s₁:=s) rfl z,Finset.sum_mul_sum]
theorem quadratic (s : Finset (Fin n)) (x : V n) :
    Isometry.error (off a) s x = a * ((∑ i ∈ s,x i)^2 - Descent.e s x) := by
  simpa only [Descent.e,sq] using product a s x x

def high := data 2 2
def negative := data 4 (-2)
def positive := data 4 (3/2)
theorem badCoherence : ¬coherence high := by
  intro h
  have b := h 0 1 (by decide)
  norm_num [high,data,off] at b

theorem goodRip : rip high := by
  intro s _ x
  have l := Orders.sumEstimate s x
  have z : (s.card:ℝ) ≤ 2 := by exact_mod_cast (by simpa using Finset.card_le_univ s : s.card ≤ 2)
  have p : 0 ≤ Orders.E x s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have r := l.trans (mul_le_mul_of_nonneg_right z p)
  change |Isometry.error (off 2) s x| ≤ (((2*2:ℕ):ℝ)-1)*1*Orders.E x s
  rw [quadratic,abs_le]
  change 0 ≤ Descent.e s x at p
  change _ ≤ 2*Descent.e s x at r
  unfold Orders.E Descent.e at *
  norm_num
  constructor <;> linarith [sq_nonneg (∑ i ∈ s,x i)]

theorem upperGood : upper negative := by
  apply (Atlas.spec _).mpr
  intro s _ x
  change Isometry.error (off (-2)) s x ≤ (1+(((2*2:ℕ):ℝ)-1)*1-1)*Descent.e s x
  rw [quadratic]
  have p : 0 ≤ Descent.e s x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  norm_num;linarith [sq_nonneg (∑ i ∈ s,x i)]

theorem upperFails : ¬upper positive := by
  intro h
  have q := (Atlas.spec _).mp h Finset.univ (by norm_num [positive,data]) (fun _ => 1)
  change Isometry.error (off (3/2)) (Finset.univ : Finset (Fin 4)) _ ≤ _ at q
  rw [quadratic] at q
  norm_num [positive,data,Descent.e] at q

theorem orthGood : orthogonal positive := by
  intro s hs x y d ex ey
  have dot : ∑ i ∈ s, x i*y i = 0 := Finset.sum_eq_zero d
  have bound (z : V 4) (h : Descent.e s z = 2) : (∑ i ∈ s,z i)^2 ≤ 8 := by
    have u := Orders.sumEstimate s z
    change Orders.E z s = 2 at h
    have c : (s.card:ℝ) ≤ 4 := by exact_mod_cast (show s.card ≤ 4 from hs)
    rw [h] at u;linarith
  have sqs (f : V 4) (hf : ∀ i ∈ s, f i ^ 2 = (x i)^2+(y i)^2) : Descent.e s f = 2 := by
    unfold Descent.e at *
    rw [Finset.sum_congr rfl hf,Finset.sum_add_distrib,ex,ey];norm_num
  have plus := bound (x+y) (sqs _ (by intro i hi;rw [Pi.add_apply];nlinarith [d i hi]))
  have minus := bound (x-y) (sqs _ (by intro i hi;rw [Pi.sub_apply];nlinarith [d i hi]))
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib] at plus minus
  change |Descent.cross (off (3/2)) s x y| ≤ (((2*2:ℕ):ℝ)-1)*1
  rw [product,dot,abs_le]
  norm_num
  constructor <;> linarith [sq_nonneg ((∑ i ∈ s,x i)+(∑ i ∈ s,y i)),
    sq_nonneg ((∑ i ∈ s,x i)-(∑ i ∈ s,y i))]

theorem orthFails : ¬orthogonal negative := by
  intro h
  let t := Real.sqrt (1/2)
  let x : V 4 := ![t,t,0,0]
  let y : V 4 := ![0,0,t,t]
  have v : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have dot (i : Fin 4) (_ : i ∈ Finset.univ) : x i*y i = 0 := by
    fin_cases i <;> norm_num [x,y]
  have b := h Finset.univ (by norm_num [negative,data]) x y dot
    (by rw [Descent.e,Lines.four];change t^2+(t^2+((0:ℝ)^2+0^2))=1;linarith)
    (by rw [Descent.e,Lines.four];change (0:ℝ)^2+(0^2+(t^2+t^2))=1;linarith)
  change |Descent.cross (off (-2)) Finset.univ x y| ≤ (((2*2:ℕ):ℝ)-1)*1 at b
  rw [product,Finset.sum_eq_zero dot,Lines.four,Lines.four] at b
  change |(-2:ℝ)*((t+(t+(0+0)))*(0+(0+(t+t)))-0)| ≤ _ at b
  rw [abs_le] at b
  norm_num at b
  linarith [b.1]
end
end Tables
