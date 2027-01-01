module

public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms

/-!
# The atoms read as one (Section 15)

Lemma 15.17 (the corner read as one by the character `ζ_α`).

An atom of a letter algebra read as one by the reading of the datum (`LetterAlgebra.IsReadingAtom`): the atoms at which
the selected pieces are consumed, the corners of the reading. Its projections are `IsReadingAtom.isAtom` and
`IsReadingAtom.reading`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

namespace LetterAlgebra

/-- **An atom of a letter algebra read as one** (Section 15). -/
def IsReadingAtom (P : R.LetterAlgebra laws ls) (c : R.Reg → L.K) : Prop :=
  P.IsAtom c ∧ ∑ i, R.reading i * c i = 1

variable {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K}

/-- A reading atom is an atom. -/
theorem IsReadingAtom.isAtom (h : P.IsReadingAtom c) : P.IsAtom c := h.1

/-- A reading atom has reading one. -/
theorem IsReadingAtom.reading (h : P.IsReadingAtom c) : ∑ i, R.reading i * c i = 1 := h.2

/-- A reading atom is an atom with reading one. -/
@[simp] theorem isReadingAtom_iff : P.IsReadingAtom c ↔ P.IsAtom c ∧ ∑ i, R.reading i * c i = 1 := Iff.rfl

/-- An atom with reading one is a reading atom. -/
theorem IsReadingAtom.mk (ha : P.IsAtom c) (hr : ∑ i, R.reading i * c i = 1) : P.IsReadingAtom c := ⟨ha, hr⟩

end LetterAlgebra

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
