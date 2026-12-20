import Shared
import Mathlib.Tactic.Linarith
namespace OnePoint
variable {I F : Type} [Fintype I] [AddCommGroup F]
variable (A : (I → ℝ) →+ F) (x : I → ℝ)
def mass (x : I → ℝ) := ∑ i, |x i|
def unique := ∀ y, A y = A x → y ≠ x → mass x < mass y
def noKernel := ∀ h, A h = 0 → mass (h+x) ≤ mass x → h = 0
def epi := ∀ (h t : I → ℝ), A h = 0 → (∀ i, |h i+x i| ≤ t i) →
  (∑ i, t i) ≤ mass x → h = 0 ∧ ∀ i, t i = |x i|
def slackForm := ∀ (h t u v : I → ℝ) (r : ℝ), A h = 0 →
    (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ t i - (h i+x i) = u i ∧ t i + (h i+x i) = v i) →
    0 ≤ r → (∑ i, t i)+r = mass x →
    h=0 ∧ r=0 ∧ ∀ i, t i=|x i| ∧ u i=|x i|-x i ∧ v i=|x i|+x i
def split := ∀ p n : I → ℝ, (∀ i,0 ≤ p i ∧ 0 ≤ n i) → A (p-n)=A x →
    (∑ i,(p i+n i)) ≤ mass x → ∀ i, p i=(|x i|+x i)/2 ∧ n i=(|x i|-x i)/2

theorem kernel : unique A x ↔ noKernel A x := by
  constructor
  · intro a h e b
    by_contra ne
    exact not_le_of_gt (a _ (by rw [map_add,e,zero_add]) (show h+x ≠ x from by simpa using ne)) b
  · intro a y e ne
    apply lt_of_not_ge; intro bad
    exact sub_ne_zero.mpr ne (a (y-x) (by rw [map_sub,e,sub_self]) (by simpa using bad))

theorem epiRule : noKernel A x ↔ epi A x := by
  constructor
  · intro g h t a b c
    have eq := g h a ((Finset.sum_le_sum fun i _ => b i).trans c)
    subst h
    simp only [Pi.zero_apply,zero_add] at b
    refine ⟨rfl,fun i => ?_⟩
    apply le_antisymm _ (b i)
    by_contra! fail
    exact not_le_of_gt (Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => b j)
      ⟨i,Finset.mem_univ i,fail⟩) c
  · intro g h e b
    exact (g h (fun i => |h i+x i|) e (fun _ => le_rfl) b).1

theorem slackRule : epi A x ↔ slackForm A x := by
  constructor
  · intro a h t u v r e b f c
    obtain ⟨eq,y⟩ := a h t e (fun i => by
      obtain ⟨p,q,s,d⟩ := b i
      exact abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
    subst h
    have w : (∑ i,t i) = mass x := Finset.sum_congr rfl (fun i _ => y i)
    refine ⟨rfl,by linarith,fun i => ?_⟩
    simpa [y i] using ((b i).2.2.imp Eq.symm Eq.symm)
  · intro a h t e b c
    have r := a h t (fun i => t i-(h i+x i)) (fun i => t i+(h i+x i))
      (mass x-∑ i,t i) e (fun i => by
        obtain ⟨u,v⟩ := abs_le.mp (b i)
        exact ⟨by dsimp; linarith,by dsimp; linarith,rfl,rfl⟩) (sub_nonneg.mpr c) (by ring)
    exact ⟨r.1,fun i => (r.2.2 i).1⟩

theorem splitRule : epi A x → split A x := by
  intro a p n b e c
  obtain ⟨eq,f⟩ := a (p-n-x) (fun i => p i+n i) (by rw [map_sub,e,sub_self])
    (fun i => by
      obtain ⟨r,s⟩ := b i
      simp only [Pi.sub_apply]
      exact abs_le.mpr ⟨by linarith,by linarith⟩) c
  intro i
  have h := congrFun (sub_eq_zero.mp eq) i
  rw [Pi.sub_apply] at h
  constructor <;> linarith [f i]

theorem splitBack : split A x → unique A x := by
  intro a y e ne
  apply lt_of_not_ge; intro bad
  have z := a (fun i => (|y i|+y i)/2) (fun i => (|y i|-y i)/2)
    (fun i => ⟨by linarith [neg_le_abs (y i)],by linarith [le_abs_self (y i)]⟩)
    (by convert e using 2;funext i;rw [Pi.sub_apply];ring)
    (by apply le_trans _ bad;apply le_of_eq;unfold mass;apply Finset.sum_congr rfl;intros;ring)
  apply ne
  funext i
  linarith [(z i).1,(z i).2]
end OnePoint
