module

public import SymPlGH.Evaluation.Odd.Record.StateActContract
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLegRead
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableEntry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# CellHostContracted

The combined physical equality (Lemma 15.17): the pinned value of the single-wire pair action contracted
with the copy column, with its scales, is the scaled sum of the probe legs against the included column of the
centre, pulled back to word coordinates (`single_host_contracted`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

set_option maxHeartbeats 3000000 in
/-- The contraction of the host through a single letter. -/
theorem single_host_contracted (hcup : cupWire Y ∈ (EActY).actual)
    {L : ExactFieldPresentation} {R : RecordDatum L} {H W : List (Fin R.letters)}
    (e : WordIdx R.letterDim H ≃ Fine.wordTy (YB) ((CBaseY) (HostY).obj))
    (u : WordIdx R.letterDim W → Fin q × Unit)
    (P₀ : Matrix (WordIdx R.letterDim W) (WordIdx R.letterDim (H ++ W)) ℂ)
    (C₀ : Matrix (WordIdx R.letterDim H) (WordIdx R.letterDim []) ℂ)
    (k : (zWordCode Y).codeR.H) (r ξ : ℂ)
    (hs : ξ * r * (cSY) ^ 2 = (zWordCode Y).a)
    (hp : ∀ i a j, P₀ i ((appendEquiv R.letterDim H W).symm (a, j)) =
      pairReadAll Y (hostCable Y (hostLetterPassesWhole Y) [false] ≫ cellSideLU Y)
        (cellPairPt S, (cellWEquiv Y).symm (u i))
        (cellPairPt S, (cellAppendEquiv Y (HostY).obj (wireListWord Y [false])).symm
          (e a, (cellWEquiv Y).symm (u j))))
    (hc : ∀ a, C₀ a () = (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm (e a)) k) :
    (r * ξ) • (P₀ * colExt W C₀) =
      (((zWordCode Y).a / (cSY)) •
        ∑ b, (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b)
          (cellPairPt S, cellKeptEquiv Y (HostY).obj w) * (zWordCode Y).embR (cellPairPt S, w) k) •
        cellMidL Y (cellLegL Y Y.jHostChartW) b).submatrix u u := by
  have ha := RecordDatum.contract_scale r ξ (cSY) (zWordCode Y).a (hostChartScale_ne_zero Y) hs
  have ht := RecordDatum.single_pin_contract (R := R) (H := H) (W := W) P₀ C₀ e u
    (fun v => (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) k)
    (cellMidL Y (cellLegL Y (hostChartU Y))) r ξ (cSY) ((zWordCode Y).a / (cSY))
    (fun i a j => (hp i a j).trans (Y.single_host_cable_entry hcup (e a) (u i) (u j))) hc ha
  kernel_exact ht.trans (congrArg (fun A : Matrix (Fin q × Unit) (Fin q × Unit) ℂ =>
    (((zWordCode Y).a / (cSY)) • A).submatrix u u) (Y.unitFirst_host_column k).symm)
end RNatCell
end SymPlGH.Evaluation.Odd.Record
