module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceSupportsCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPiecePosLawsCell
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The positions of the points at the selected pieces at the cell's own codes (Lemma 15.17)

See Lemma 15.17. In the setting of `RNatBentFrameRest`, the supports of the
pieces (`RNatBentPieceSupports`) and the per-piece position law at the vacua of the pieces (`RNatBentPiecePosLaws`)
give the positions of the points at the selected pieces (`rnatBentPiecePositions_of_parts`), by
`RNatCell.CellBentData.piecePositions_of_parts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix


open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC


open Lean Elab Tactic Meta in
/-- `kernel_parts h₁ h₂`: close a goal `I.PiecePositions` by
`RNatCell.CellBentData.piecePositions_of_parts I (h₁ I.vsel)
h₂`, with `I` read off from the goal; the agreement of the types of `h₁ I.vsel` and `h₂` with the supports and the
per-piece position law of `I` is checked by the kernel. -/
local elab "kernel_parts " h₁:term:max h₂:term:max : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let I := tgt.getAppArgs.back!
    let f ← mkAppM ``RNatCell.CellBentData.piecePositions_of_parts #[I]
    let v ← mkAppM ``RNatCell.CellBentData.vsel #[I]
    let a ← instantiateMVars (← Term.elabTermAndSynthesize h₁ none)
    let b ← instantiateMVars (← Term.elabTermAndSynthesize h₂ none)
    if a.hasExprMVar || b.hasExprMVar then throwError "kernel_parts: the terms have unassigned metavariables"
    g.assign (mkApp2 f (mkApp a v) b)
    replaceMainGoal []

/-- **The positions of the points at the selected pieces at the cell's own codes from their parts** (Lemma 15.17). -/
theorem rnatBentPiecePositions_of_parts (hS : RNatBentPieceSupports) (hP : RNatBentPiecePosLaws) :
    RNatBentPiecePositions := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr
  have h1 := kapp% (@hS) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc hper Hz hLz Cd k' R' X
    hmem H HL LR hHA hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr
  have h2 := kapp% (@hP) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc hper Hz hLz Cd k' R' X
    hmem H HL LR hHA hcnt hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr
  kernel_parts h1 h2

end SymPlGH.Evaluation.Odd.Record
