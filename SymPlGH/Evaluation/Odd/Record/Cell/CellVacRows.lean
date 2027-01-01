module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreChartIncl
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copied-pin rows of the vacuum centre (Lemma 15.17)

See Lemma 15.17.

At the copied pin `o` of the cell: `vacRowIncl`, the reading of the inclusion of the vacuum letters into the probes
followed by the realization of the probes in the wire twins; `centreRowE`, the row block of the isometry of the range of
the centre code `zWordCode`; and `cellPzW`, the vacuum-cut grade-zero loop `E_v Λ` of the probes written on the wire
twins, `Pᴴ (E_v Λ) P` for the realization `P` of the probes.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.ιP Notation.HostY Notation.LamY Notation.EvY

/-- **The inclusion of the vacuum letters into the wire twins**: into the probes, then the realization of the probes. -/
abbrev vacInclW : (HostY).obj ⟶ XW := (ιP) ≫ (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))

/-- **The copied-pin row of the inclusion of the vacuum letters into the wire twins** (`I_o`). -/
def vacRowIncl : Matrix (Fine.wordTy (YB) ((CBaseY) (XW))) (Fine.wordTy (YB) ((CBaseY) (HostY).obj)) ℂ :=
  fun a v => pairReadAll Y (vacInclW Y) (cellPairPt S, a) (cellPairPt S, v)

/-- **The copied-pin row block of the isometry of the range of the centre code** (`E_(Z,o)`). -/
def centreRowE : Matrix (Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (zWordCode Y).codeR.H ℂ :=
  fun v g => (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) g

/-- **The vacuum-cut grade-zero loop on the wire twins** (`Π = E_v Λ`): the loop of the probes
conjugated by the realization of the probes in the wire twins. -/
abbrev cellPzW : XW ⟶ XW :=
  (AWY).adjoint (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) ≫
    (InducedCategory.homMk ((EvY) ≫ (LamY)) : (probeLetters) ⟶ (probeLetters)) ≫
    (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
