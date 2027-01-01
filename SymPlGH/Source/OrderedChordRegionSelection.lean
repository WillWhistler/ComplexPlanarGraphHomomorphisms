module

public import SymPlGH.Source.Fixed.FixedPairingCurveLocal

/-!
# Selecting chords with one common boundary region

The intervals of a noncrossing matching are nested or disjoint.
If a chord separates two others, both sides contain fewer
separators. A closest pair from two different classes therefore
has no separator.
-/

@[expose] public section

namespace SymPlGH.Source

/-- A chord in a linearization of the cyclic port order. -/
structure OrderedPortChord (n : ℕ) where
  first : Fin n
  last : Fin n
  ordered : first < last
  deriving DecidableEq

namespace OrderedPortChord

variable {n : ℕ}

/-- Both ends of the first chord lie strictly between the ends
of the second. -/
def Inside (small large : OrderedPortChord n) : Prop :=
  large.first < small.first ∧ small.last < large.last

instance (small large : OrderedPortChord n) : Decidable (small.Inside large) := by
  unfold Inside
  infer_instance

/-- The two closed intervals have disjoint endpoints and interiors. -/
def Disjoint (first second : OrderedPortChord n) : Prop :=
  first.last < second.first ∨ second.last < first.first

/-- The two old chords lie on opposite sides of this chord. -/
def Separates (separator first second : OrderedPortChord n) : Prop :=
  separator ≠ first ∧ separator ≠ second ∧
    ((first.Inside separator ∧ ¬ second.Inside separator) ∨
      (second.Inside separator ∧ ¬ first.Inside separator))

instance (separator first second : OrderedPortChord n) : Decidable (separator.Separates first second) := by
  unfold Separates
  infer_instance

variable (chords : Finset (OrderedPortChord n))

end OrderedPortChord
end SymPlGH.Source
