module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPiecePositionsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block of each piece (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`),
Lemma 15.17.

When a map is fixed by one member of a family of maps whose members multiply orthogonally after it, the family acts on
it as the identity at that member and as zero at the others (`comp_eq_ite_of_absorb_orth`). At chosen vacua: every
slot piece cut at an atom fixed by the cut unit of one block through the left fused pair action and by one through
the right one (`RNatCell.PieceOwnBlock`), and the cut units of distinct blocks multiplying to zero through the fused
pair actions (`RNatCell.PieceBlockOrth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC

set_option hygiene false in
local notation "TL" v:max k:max => ((λ_ (⟨[fusedX (Rb) dW s, fusedY (Rb) dW s]⟩ : WordCat (lawsb))).inv ≫
  ((Cw.vacua.rU v ≫ Cw.vacua.rQ v k) ▷ (⟨[fusedX (Rb) dW s, fusedY (Rb) dW s]⟩ : WordCat (lawsb))) ≫
    RecordDatum.wordRd (lawsb) (Cw.vacua.fusedLact dW rfl ξ v k hH s))

set_option hygiene false in
local notation "TR" v:max k:max => ((ρ_ (⟨[fusedX (Rb) dW s, fusedY (Rb) dW s]⟩ : WordCat (lawsb))).inv ≫
  ((⟨[fusedX (Rb) dW s, fusedY (Rb) dW s]⟩ : WordCat (lawsb)) ◁ (Cw.vacua.rU v ≫ Cw.vacua.rQ v k)) ≫
    RecordDatum.wordRd (lawsb) (Cw.vacua.fusedRact dW rfl ξ v k hH s))

end RNatCell

end Pieces

end SymPlGH.Evaluation.Odd.Record
