module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsMergedCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeOwnPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRelPass
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutConsNt
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell-level cut at every list of codes at the codes of the cell at the sorts, from the comparison at independent
positions (Section 15)

See Section 15.

* `RNatCell.sortsHostAt`, `RNatCell.sortsCodeAt`: the `α`-conjugates at a position pair `d` of the transported host
  cable and of the transported code projection beside the lift;
* `RNatCell.sorts_mergedRel_at_E0`: `sorts_mergedRel_at` on the coordinates of the inclusion of the code;
* `RNatCell.cutCell_sorts_of_cross`: **the cell-level cut at every list of codes and every list of pairs at the codes
  of the cell at the sorts** from the comparison inputs (`cutCell_all_of_cross` with its premises from
  `sorts_mergedRel_at`, `sorts_mergedCode_at` and the code-part inputs `sortsLeft_codePart_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))

open scoped Notation.BXY Notation.IS

set_option hygiene false in
local notation "QT[" t "]" => (show Matrix (BXY × IS[t]) (IS[t] × BXY) ℂ from cellOwnPass Y (fun t => (sc t).K)
  (fun t => (sc t).Pw) hper (fun t => (sc t).Hd) L (cellLiftLetter Y x) t)

open scoped Notation.QS_EmS_etc Notation.WuS Notation.ΨS Notation.LtS Notation.AD Notation.NY

/-- The `α`-conjugate at a position pair `d` of a host cable `G` on the coordinates of a strand beside a word. -/
abbrev strandSortsHostAt {Xa Wu : Type} [Fintype Xa] [DecidableEq Xa] [Fintype Wu] [DecidableEq Wu]
    (G : Matrix (Fin Y.O.k × (Xa × Wu)) (Fin Y.O.k × (Wu × Xa)) ℂ) (d : PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × (Xa × Wu)) (Fin Y.O.k × (Wu × Xa)) ℂ :=
  (AD[d] ⊗ₖ (1 : Matrix (Xa × Wu) (Xa × Wu) ℂ)) * G * ((AD[d])ᴴ ⊗ₖ (1 : Matrix (Wu × Xa) (Wu × Xa) ℂ))

/-- The `α`-conjugate at a position pair `d` of the transported projection of a code at the sorts beside a strand
`A`. -/
abbrev strandSortsCodeAt {A : Detectors.Alpha.AWords (LObjY)} (t : RNatSort) (d : PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × (WuS[t] × Fine.wordTy (YB) ((CBaseY) A)))
      (Fin Y.O.k × (WuS[t] × Fine.wordTy (YB) ((CBaseY) A))) ℂ :=
  (AD[d] ⊗ₖ (1 : Matrix (WuS[t] × Fine.wordTy (YB) ((CBaseY) A)) (WuS[t] × Fine.wordTy (YB) ((CBaseY) A)) ℂ)) *
    openWhiskerRight (Fine.wordTy (YB) ((CBaseY) A)) ((CTY) (sc t).e) *
    ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × Fine.wordTy (YB) ((CBaseY) A)) (WuS[t] × Fine.wordTy (YB) ((CBaseY) A)) ℂ))

/-- The `α`-conjugate at a position pair `d` of the transported host cable of a code at the sorts. -/
abbrev sortsHostAt (x : Bool) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × (BXY × WuS[t])) (Fin Y.O.k × (WuS[t] × BXY)) ℂ :=
  (AD[d] ⊗ₖ (1 : Matrix (BXY × WuS[t]) (BXY × WuS[t]) ℂ)) * LtS[t] *
    ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ))

/-- The `α`-conjugate at a position pair `d` of the transported projection of a code at the sorts beside the lift. -/
abbrev sortsCodeAt (x : Bool) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × (WuS[t] × BXY)) (Fin Y.O.k × (WuS[t] × BXY)) ℂ :=
  (AD[d] ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) * openWhiskerRight (BXY) ((CTY) (sc t).e) *
    ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ))

open scoped Notation.ONEX_3

set_option hygiene false in
local notation "SwS" => fun t : (NY).τ => (sc t).U

set_option hygiene false in
local notation "eIS" => Y.sortsCoords hper sc

set_option hygiene false in
local notation "embS" => fun t => EmS[t]

section Record

open SymPlGH.Even.Record (pointReaders)

variable {Cd : (NY).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NY).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NY).charged) (NY).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

end Record

end RNatCell

end SymPlGH.Evaluation.Odd.Record
