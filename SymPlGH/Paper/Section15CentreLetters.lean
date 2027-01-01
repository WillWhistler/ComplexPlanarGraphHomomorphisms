module

public import SymPlGH.Paper.Section15CentreCorner

/-!
# The opened strand letters at the corner of the numbered centre-refined reference (Lemma 15.17(b))

At a corner `V'` of the centre-refined reference in numbered coordinates that the numbered strand letters pass,
each fine strand letter of the tower, read in numbered coordinates, is an opened letter at `V'`
(`FineCentreWire.centreLetters`), with the coordinates of the fine strand (`centreLetters_Y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

namespace FineCentreWire

/-- The strand letter `p` of the tower, read in the numbered coordinates of the centre-refined reference. -/
def numberedStrand (p : Bool) : ReferenceLetter W.refMul W.refUnit :=
  (W.centreRef.letter (some p)).numbered finNumbering_iso finNumbering_iso'

theorem numberedStrand_c (p : Bool) :
    (W.numberedStrand p).c = numberedPass W.refNumbering (W.centreRef.c (some p)) := rfl

variable {r' : ℕ} {V' : Matrix (Fin W.refDim) (Fin r') ℂ} (hV' : CornerData (regularAlg W.refMul W.centreChain.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg W.refMul W.centreChain.laws)

/-- **The opened strand letters at a corner of the numbered centre-refined reference** that the numbered strand
letters pass. -/
def centreLetters (hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
    (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ)) :
    Bool → OpenedLetterData W.centreChain.laws W.centreChain.std hV' hp' :=
  fun p => (W.numberedStrand p).toOpenedLetterData (hpass p)

theorem centreLetters_c (hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
    (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ)) (p : Bool) :
    (W.centreLetters hV' hp' hpass p).c = numberedPass W.refNumbering (W.centreRef.c (some p)) := rfl

/-- The opened strand letters have the coordinates of the fine strands. -/
theorem centreLetters_Y (hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
    (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ)) (p : Bool) :
    Fintype.card (W.centreLetters hV' hp' hpass p).Y = Fintype.card (d.strandLetters c.R c.hV c.hp c.pass p).Y := rfl

end FineCentreWire

end SymPlGH.Paper.Section15
