import JointComplete
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal JointLocal.Atom
def close (s : Atom → Bool) : Atom → Bool
  | .globalU => s .globalU
  | .globalL => s .globalU || s .globalL
  | .inject => s .globalU || s .inject
  | .shortest => s .globalU || s .globalL || s .inject || s .shortest
  | .gram => s .gram
  | .approx => s .globalU || s .localU || s .approx
  | .localL => s .globalU || s .globalL || s .localU || s .localL || (s .gram && s .approx)
  | .localU => s .globalU || s .localU || ((s .gram || s .globalL) && s .approx)

def yes (s : Atom → Bool) (j : Atom) : Prop := s j = true

theorem legal (s : Atom → Bool) : Law (yes (close s)) := by
  simp only [Law,yes,close,Bool.or_eq_true,Bool.and_eq_true]
  tauto
theorem more (s : Atom → Bool) (j : Atom) : yes s j → yes (close s) j := by
  cases j <;> simp only [yes,close,Bool.or_eq_true,Bool.and_eq_true] <;> tauto

theorem least (s : Atom → Bool) (v : Atom → Prop) (l : Law v)
    (t : ∀ i, yes s i → v i) (j : Atom) : yes (close s) j → v j := by
  obtain ⟨u,w,d,a,g,b⟩ := l
  have U := t .globalU
  have L := t .globalL
  have I := t .inject
  have S := t .shortest
  have G := t .gram
  have A := t .approx
  have T := t .localL
  have V := t .localU
  clear t
  have W := fun h => (u (U h)).1
  have Y := fun h => (u (U h)).2.2
  have J := fun h => (u (U h)).2.1
  cases j <;> simp only [yes,close,Bool.or_eq_true,Bool.and_eq_true] at *
  · exact U
  · exact fun h => h.elim W L
  · exact fun h => h.elim J I
  · rintro (((p|p)|p)|p)
    · exact d (J p)
    · exact (w (L p)).1
    · exact d (I p)
    · exact S p
  · exact G
  · rintro ((p|p)|p)
    · exact (a (Y p)).1
    · exact (a (V p)).1
    · exact A p
  · rintro ((((p|p)|p)|p)|⟨p,q⟩)
    · exact (a (Y p)).2
    · exact (w (L p)).2
    · exact (a (V p)).2
    · exact T p
    · exact (a (g (G p) (A q))).2
  · rintro ((p|p)|⟨p|p,q⟩)
    · exact Y p
    · exact V p
    · exact g (G p) (A q)
    · exact b (L p) (A q)

theorem algorithm (s : Atom → Bool) (j : Atom) : follows (yes s) j ↔ close s j = true := by
  rw [complete]
  exact ⟨fun h => h _ (legal s) (more s),fun h v l t => least s v l t j h⟩

def bits : List Atom := [.globalU,.globalL,.inject,.shortest,.gram,.approx,.localL,.localU]
def num : Atom → ℕ
  | .globalU => 7
  | .globalL => 6
  | .inject => 5
  | .shortest => 4
  | .gram => 3
  | .approx => 2
  | .localL => 1
  | .localU => 0

def input (n : ℕ) (j : Atom) : Bool := n.testBit (num j)
def printBits (s : Atom → Bool) := String.mk (bits.map fun j => if s j then '1' else '0')
end
end CompleteEight
