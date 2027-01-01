module

public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.Table.TableFolds

/-!
# The coupons beyond the old ones are actual

See Lemmas 14.13, 14.21 and 14.22. The decoders, the charts and the transports
of the replay table are read at types that contain the strand letters. A strand letter is placed on the one port of
its shore, with the colour coordinates (`tableRailFine`, `tableRailEmbed`, `tableRailCurrent`). A coupon is **actual at a type**
when on that type it is a nonzero multiple of the compression of an actual placed gadget between the physical words
(`ReplayTable.ActualAt`), and **actual or zero** when it is actual or vanishes there (`ReplayTable.ActualOrZero`: a
transport through a letter that carries no current is the zero coupon).

* `ReplayTable.ActualMaps`: every decoder and chart at each listed type, and every transport at its type, is
  actual or zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  {K' : Type} [Field K'] [StarRing K'] (ι : P.field.K →+* K')

local notation "Colour" => Fin q ⊕ Fin q

/-- The physical word of a letter of the table, the strands included: a strand letter is the one port of its
shore. -/
def tableRailFine (Lb : PhysicalLabels) (fine : ℕ → List Bool) (a : ℕ) : List Bool :=
  if a = Lb.strandL then [false] else if a = Lb.strandR then [true] else fine a

/-- The coordinates of a letter of the table, the strands included: a strand letter reads the colour of its port. -/
def tableRailEmbed (Lb : PhysicalLabels) (embed : ℕ → ℕ → List Colour → K') (a j : ℕ) (w : List Colour) : K' :=
  if a = Lb.strandL then (if ∃ h : j < q, w = [strandColour false ⟨j, h⟩] then 1 else 0)
  else if a = Lb.strandR then (if ∃ h : j < q, w = [strandColour true ⟨j, h⟩] then 1 else 0)
  else embed a j w

/-- The current word of a letter of the table, the strands included: a strand carries the current `0`. -/
def tableRailCurrent (Lb : PhysicalLabels) (current : ℕ → List R.PortCurrent) (a : ℕ) : List R.PortCurrent :=
  if a = Lb.strandL ∨ a = Lb.strandR then [0] else current a

/-- **A coupon is actual at a type** (Section 14): on the type `t` it is a nonzero multiple of the compression,
by the coordinates of the letters (strands included), of an actual placed gadget between the physical words. -/
def ReplayTable.ActualAt (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (l : ℕ) (t : Word × Word) : Prop :=
  ∃ (G : MarkedRectangularOperator R (wordFine (tableRailFine T.L fine) t.1).get (wordFine (tableRailFine T.L fine) t.2).get
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) t.1))
      (currentAt R (wordCurrent R (tableRailCurrent R T.L current) t.2)))
    (c : K'), c ≠ 0 ∧ ∀ o i, Valid T.alphabet.dim t.2 o → Valid T.alphabet.dim t.1 i →
      T.alphabet.coupon l t.1 t.2 o i = c * compress ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) t.1 t.2 G.table o i

/-- **A coupon is actual or zero at a type**: it is actual there, or every entry on the type vanishes. -/
def ReplayTable.ActualOrZero (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (l : ℕ) (t : Word × Word) : Prop :=
  (∀ o i, T.alphabet.coupon l t.1 t.2 o i = 0) ∨ T.ActualAt R ι fine embed current l t

/-- **The decoders, charts and transports are actual or zero** (Section 14): every decoder and every
chart at each of its
listed types, and the transport label at the type of the transport of a current `M` through an old word `X` onto the
current `N`. -/
structure ReplayTable.ActualMaps (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (types : ℕ → List (Word × Word)) : Prop where
  decoders : ∀ s, ∀ l ∈ T.decoders s, ∀ t ∈ types l, T.ActualOrZero R ι fine embed current l t
  charts : ∀ s, ∀ l ∈ T.charts s, ∀ t ∈ types l, T.ActualOrZero R ι fine embed current l t
  transports : ∀ (X : Word) (M N : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) → M ∈ T.oldLetters → N ∈ T.oldLetters →
    T.ActualOrZero R ι fine embed current T.transportLabel ([], transportWord X M N)

end SymPlGH.Record.Direct
