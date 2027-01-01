module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSupportMasks
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders

public import SymPlGH.Evaluation.Odd.Codes.TraceColumnGram
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The absorption premise of the frame counts at the Gram scalar of the comparison codes (Lemma 15.17)

See Lemma 15.17.

One scale serves the joint traces and the coarse traces: the Gram scalar `c_J` of the slices of the comparison codes,
at which the trace columns of cuts in their image are idempotent (`ResolvedChargedData.centreHost_habsL_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}

open scoped Notation.ZA Notation.EX

set_option hygiene false in
local notation "PWm" a:max => Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period a))
  (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period a)) ℂ

open scoped Notation.WX

end SymPlGH.Evaluation.Odd.Record
