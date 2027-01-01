module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeLetterPasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The inclusion of the vacuum letters carries the passages of the host to the passages of the probes (Lemma 15.17)

Lemma 15.17 (the inclusion from the whole centre code into the vacuum is natural by the checking rule; the
copies of the centre carried to the host), Lemma 15.16 (the copies pass the letters of the wire;
the host of the cell passes a wire letter by the cable of the passages of the two
vacuum lifts).

At the cell of a support pair, for the code `Z` of the centre on the host word of the vacuum lifts and the inclusion
`ι` of the vacuum letters into the probes:

* `centreIncl_pass_cell`: **the centre projection followed by `ι` carries the cut passage of the host through a wire
  letter to the passage of the word of the two probes**,
  `((e_Z ι) ⊗ 1) p_probe = (e_Z ⊗ 1) p_host (1 ⊗ e_Z ι)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.ιP Notation.CHPY Notation.LiftsY_2

set_option hygiene false in
local notation "VLLY" c:max => (((LiftsY) true).letterPassage c).tensorLeft (((LiftsY) false).letterPassage c)

set_option hygiene false in
local notation "eZ" => (zWordCode Y).eOf.hom

end RNatCell

end SymPlGH.Evaluation.Odd.Record
