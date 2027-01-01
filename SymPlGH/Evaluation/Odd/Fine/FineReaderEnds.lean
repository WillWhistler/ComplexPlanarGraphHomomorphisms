module

public import SymPlGH.Evaluation.Odd.Fine.ReaderStrand
public import SymPlGH.Evaluation.Odd.Fine.FineComponent

/-!
# The opened readers of a fine strand as endomorphisms of the letter at a component (Lemma 15.16)

Lemma 15.16 and (e) (the exposed identity). The opened fine strands at a passing component are the
opened COPY letters of the strand carriers (`FineCodeData.strandLetters`, an instance of
`readerLetters`), and the opened readers of the atoms of a strand compress to endomorphisms of its
letter (`FineCodeData.readerEnd`, an instance of `readerProj`), self-adjoint, orthogonal, summing to
the identity, with the exposed identity in the balanced word category
(`FineCodeData.readerEnd_exposed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The opened fine strands at the component. -/
abbrev strandLetters : Bool → OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp :=
  readerLetters R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass

/-- The opened readers of a fine strand commute with the letter actions. -/
theorem openedReader_commutes (p : Bool) (i : Fin (d.codeFamily.slotCount sort p)) :
    OpenedLetterData.Commutes (d.strandLetters R hV hp pass) p (d.openedReader R p i) :=
  carrierSlotReader_commutes R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p
    (d.strandReader p) i

/-- **The opened reader of a fine strand at a slot, on the letter at the component.** -/
def readerEnd (p : Bool) (i : Fin (d.codeFamily.slotCount sort p)) :
    letterObj (openedLetters (d.strandLetters R hV hp pass)) p ⟶
      letterObj (openedLetters (d.strandLetters R hV hp pass)) p :=
  readerProj R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p (d.strandReader p) i

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
