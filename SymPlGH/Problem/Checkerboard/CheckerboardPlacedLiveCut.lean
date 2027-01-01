module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCutInvariant
public import SymPlGH.Problem.Degree.DegreeTwoMacroCommit
public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf
public import SymPlGH.Problem.Native.NativeCornerExteriorTransport
public import SymPlGH.Problem.NativeSeam.NativeSeamPiecePartitionValue
public import SymPlGH.Problem.Projected.ProjectedHostPlacedCycle
public import SymPlGH.Problem.Placed.PlacedRootVisitDirectory
public import SymPlGH.Problem.Native.NativeOldOwnerMacroSockets

/-!
# A placed checkerboard cut and its retained geometry
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted
open scoped Classical

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)

local notation "Read" => CheckerboardLiveCutRead (G := G) (k := k) kindBits kinds ports stencil route column
local notation "Factors" => occupiedProjectedHostFactors ∘ projectedHostFactors

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The word interpretation and the physical drawing refer to the
same numbered cut. Each live host row has its complete placed cycle. -/
structure CheckerboardPlacedLiveCut (old : CheckerboardPaidWordState G k Kind a w cols) {source : MapCode}
    {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (cut : FieldedCheckerboardCutRead source well step) (layout : CheckerboardMacroPlacement) where
  Site : Type
  Wire : Type
  Port : Site → Type
  sites : Fintype Site
  wires : Fintype Wire
  placement : NativeSeamPlacement R Port Wire
  regionsClosed : ∀ s, IsClosed (placement.placement.region s)
  read : Read old cut
  validLayout : layout.ValidSocketRows
  corners : LiveNativeHostCorners placement cut
  hosts : ∀ i : Fin old.1.liveProjected.length,
    PlacedHostFactorCycle placement (Factors (read.live i.val))

/-- The live COPYs and the old owners read the same placement and
printed cut. Each directory can transport its surviving entries
through a physical replacement while keeping these indices. -/
structure CheckerboardPlacedCutDirectories {q : ℕ} {Q : Presentation q q} (palette : ResiduePalette Q)
    {old : CheckerboardPaidWordState G k Kind a w cols}
    {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    {cut : FieldedCheckerboardCutRead source well step} {layout : CheckerboardMacroPlacement}
    (placed : CheckerboardPlacedLiveCut kindBits kinds ports stencil route column palette old cut layout)
    (owners : Set placed.Site) (lanes : Set placed.Wire) where
  roots : let _ : Finite placed.Wire := @Finite.of_fintype _ placed.wires
    PlacedRootVisitDirectory placed.placement old.1.roots (step.1.2.map Prod.fst)
  ownerSockets : placed.placement.OldOwnerMacroSockets layout owners lanes

namespace CheckerboardPlacedLiveCut

section Contraction

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {cut : FieldedCheckerboardCutRead source well step} {old : CheckerboardPaidWordState G k Kind a w cols}
      {layout : CheckerboardMacroPlacement}

/-- The contracted cut. -/
def contract (entered : CheckerboardPlacedLiveCut (G := G) (k := k)
    kindBits kinds ports stencil route column R old cut layout) : P.field.K := by
  letI : Fintype entered.Site := entered.sites
  letI : Fintype entered.Wire := entered.wires
  exact entered.placement.tensorContraction

end Contraction

abbrev Input_checkerboardPlacedLiveCut := FieldedEvenEdgefulInput R
abbrev CheckerboardCheckerboardPlacedLiveCut.board (x : Input_checkerboardPlacedLiveCut R) := publicBlockFaceMap x.val.val.graph
open CheckerboardCheckerboardPlacedLiveCut
abbrev trace_checkerboardPlacedLiveCut (x : Input_checkerboardPlacedLiveCut R) := (fieldedEvenCheckerboardTraceProgram R).run x

variable (x : Input_checkerboardPlacedLiveCut R) (plane : (board R x).IsPlane) {clock : ℕ}
  (live : clock+1 < (trace_checkerboardPlacedLiveCut R x).length)
  {C : FieldedCheckerboardCutRead (board R x) plane.1 ((trace_checkerboardPlacedLiveCut R x).get ⟨clock,Nat.lt_of_succ_lt live⟩)}
  {N : FieldedCheckerboardCutRead (board R x) plane.1 ((trace_checkerboardPlacedLiveCut R x).get ⟨clock+1,live⟩)}
  {old next : CheckerboardPaidWordState G k Kind a w cols} {layout freshLayout : CheckerboardMacroPlacement}
  (entered : CheckerboardPlacedLiveCut (G := G) (k := k) kindBits kinds ports stencil route column R old C layout)
  (after : CheckerboardLiveCutRead (G := G) (k := k) kindBits kinds ports stencil route column next N)
  {Y E : Type} [Fintype Y] [Fintype E] {NewPort : Y → Type}
  {selected : Set entered.Site} {clip : Option (entered.placement.ExteriorClip selected)}
  (patch : entered.placement.RegionReplacement selected NewPort E clip)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

section Write

open Set

local notation "Word" => CheckerboardPaidWordState G k Kind a w cols
local notation "WordBits" => checkerboardPaidWordStateBits G k a w cols kindBits
local notation "Paired" => (Word × CheckerboardMacroPlacement)
local notation "PairedBits" => prodBitEncoding WordBits checkerboardMacroPlacementBits
local notation "Reply" => optionBitEncoding PairedBits
local notation "Step" => fieldedCheckerboardStepBits
local notation "Preparation" => Program (Paired × FieldedCheckerboardStep)
  (Option (Word × CheckerboardMacroReplayEdit)) (prodBitEncoding PairedBits Step)
  (optionBitEncoding (prodBitEncoding WordBits checkerboardMacroReplayEditBits))

variable {chosen : Finset entered.Site} {trim : Option (entered.placement.ExteriorClip (chosen : Set entered.Site))}
  (replacement : entered.placement.RegionReplacement (chosen : Set entered.Site) NewPort E trim)

end Write

end CheckerboardPlacedLiveCut
end SymPlGH.Record
