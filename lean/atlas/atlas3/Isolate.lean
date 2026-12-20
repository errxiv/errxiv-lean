import TailCases
import Complete
import Profiles
open Atlas Sources Cost
namespace Separate
noncomputable section
def tiny : Model 2 (Fibres.V 2) := {Tables.data 2 (1/5) with μ:=1/10, nonneg:=by norm_num}
theorem tinyFails : ¬coherence tiny := by
  intro h
  have z := h 0 1 (by decide)
  norm_num [tiny,Tables.data,Tables.off,abs_div] at z
theorem tinyRip : rip tiny := by
  intro s _ x
  have h : Isometry.coherent tiny.G (1/5) := by
    intro i j ne
    norm_num [tiny,Tables.data,Tables.off,ne,abs_div]
  have t := Isometry.coherence_bound tiny.G tiny.diag (1/5) (by norm_num) h 2 s
    (by simpa using Finset.card_le_univ s) x
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  norm_num [tiny,Tables.data]

theorem tinyGiven (e : Env) : given e tiny := by
  have b : small tiny := by norm_num [small,tiny,Tables.data]
  refine ⟨?_,fun _ => smallRoom _ b,fun _ => b,?_⟩
  · intro _ x hx i
    change x = 0 at hx
    subst x
    simp
  · intro _ x hx
    change x = 0 at hx
    subst x
    simp

variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)
def except (r : Role) := ∀ g : Complete.Group, g ≠ Complete.tag (representative r) →
  Complete.member p g

theorem fill (r : Role)
    (hm : r ≠ .gram → coherence p) (hr : rip p)
    (hl : r ≠ .rank → lower p)
    (hs : r ≠ .tail → strong p) (hmin : minimizers p) (he : exactL1 p)
    (hd : r ≠ .positive → determined p) : except p r := by
  have hf := positiveTarget p he
  intro g ne
  have neq (a : Role) (u : g = Complete.tag (representative a)) : r ≠ a :=
    fun f => ne (by rw [f,u])
  cases g with
  | coherence => exact hm (neq .gram rfl)
  | rip => exact hr
  | upper => exact up p ((both p).mp hr)
  | orthogonal => exact orth p hr
  | lower => exact hl (neq .rank rfl)
  | strong => exact hs (neq .tail rfl)
  | minimizers => exact hmin
  | exactL1 => exact he
  | free => exact hf
  | constrained => exact Atlas.restrict p hf
  | determined => exact hd (neq .positive rfl)
  | injective => exact exactInj p he

theorem noTail (m : coherence p) (l : lower p) (mm : minimizers p)
    (e : exactL1 p) (d : determined p) : except p .tail :=
  fill p .tail (fun _ => m) (many p m) (fun _ => l) (fun h => (h rfl).elim) mm e (fun _ => d)
theorem withTail (r : Role)
    (hm : r ≠ .gram → coherence p) (hr : rip p)
    (hl : r ≠ .rank → lower p) (hs : strong p)
    (hd : r ≠ .positive → determined p) : except p r :=
  fill p r hm hr hl (fun _ => hs) (weak p ((stability p).mp hs))
    ((recovery p).mpr (stableGap p hs)) hd

theorem isolate (e : Env) (r : Role) (h : r ∈ required e) :
    ∃ (m : ℕ) (q : Model m (Fibres.V m)), given e q ∧ ¬anchor q r ∧ except q r := by
  cases r with
  | gram =>
    refine ⟨2,tiny,tinyGiven e,tinyFails,withTail _ _ (fun f => (f rfl).elim)
      tinyRip (fun _ => ?_) ?_ (fun _ => ?_)⟩
    · intro x eq ne;exact (ne eq).elim
    · intro s _ x eq;change x = 0 at eq;subst x;simp [Uniform.M]
    · exact fun _ _ _ _ _ eq _ => eq
  | rank =>
    obtain ⟨m,s,d,pr,sz,no⟩ := indispensableLower
    have k : ¬ e.kernel := by intro b;simp [required,b] at h;split_ifs at h <;> simp_all
    refine ⟨4,noLower,⟨fun u => (k u).elim,fun _ => smallRoom _ sz,fun _ => sz,
      fun _ => pr⟩,no,?_⟩
    exact withTail _ _ (fun _ => m) (many _ m) (fun f => (f rfl).elim) s (fun _ => d)
  | positive =>
    obtain ⟨k,sz,rm,m,l,s,no⟩ := indispensableDet
    have ns : ¬e.sum := by intro b;simp [required,b] at h;split_ifs at h <;> simp_all
    refine ⟨4,baseFrame false,⟨fun _ => k,fun _ => rm,fun _ => sz,
      fun f => (ns f).elim⟩,no,?_⟩
    exact withTail _ _ (fun _ => m) (many _ m) (fun _ => l) s (fun f => (f rfl).elim)
  | tail =>
    by_cases k : e.kernel
    · have ns : ¬e.stableSize := by intro b;simp [required,k,b] at h;split_ifs at h <;> simp_all
      refine ⟨6,Six.compatibleCase,⟨fun _ => Six.comp,fun _ => Six.sizeRoom,
        fun f => (ns f).elim,fun _ => Six.preserves⟩,Six.notEnough,?_⟩
      exact noTail _ Six.compMu (gramLower _ Six.comp Six.compMu) Six.enough Six.exact Six.det
    · refine ⟨6,Six.smallCase,⟨fun f => (k f).elim,fun _ => smallRoom _ Six.sizeSmall,
        fun _ => Six.sizeSmall,fun _ => Six.preserves⟩,Six.notEnough,?_⟩
      exact noTail _ Six.smallMu Six.smallLower Six.enough Six.exact Six.det
end
end Separate
