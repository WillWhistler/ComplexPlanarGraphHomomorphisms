module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedModLawsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality facts of a landing at the cell's own codes

Lemma 15.17.

At the cell's own codes, the identities of the lifted strands, the passages of the strands through the block words and
the identities of the block words are natural (`RNatCell.cellLandNaturals_own`), at any extended readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.NC Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.EActY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.HostY Notation.StrandY_4

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2600000 in
/-- Naturality of the two identities and the crossing used for a landing, at the cell's own codes. -/
theorem cellLandNaturals_own {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc)
    (L : CrossLaws (cellCodes Y Lc)) {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) :
    (∀ b, CellNatural Y (NC) R' X E (𝟙 (StrandY b).obj)) ∧
    (∀ x b, CellNatural Y (NC) R' X E ((StrandY x).pass (blockWord Y b))) ∧
    (∀ b, CellNatural Y (NC) R' X E (𝟙 (blockWord Y b))) := by
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, rfl⟩ := hLc
  have hbr := realizedBridge_cellSorts Y hper' Hg Hz' comp hB
  exact ⟨Y.cellNatural_strandId_diag hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X E hbr,
    Y.cellNatural_strandPass_block_diag hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X E hbr,
    fun b => Y.cellNatural_id_diag hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X E hbr (blockWord Y b)⟩

end RNatCell

/-- The word of the centre code at the cell's own codes is the kept word of the host. -/
theorem ownCodes_centre_word {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} {cell : RNatCell S C finite}
    {Lc : RNatSort → LeftOpenedCode S} (hLc : cell.OwnCodes Lc) :
    ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell
      (cellLastHostN cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
        (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
        (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
        (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep
        cell.roots cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.vacLaw
        cell.symm).obj := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hLc
  rfl

end SymPlGH.Evaluation.Odd.Record
