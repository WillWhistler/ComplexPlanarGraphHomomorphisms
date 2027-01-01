module

public import SymPlGH.Problem.Placed.PlacedInitialSquareOldLeads
public import SymPlGH.Problem.CertifiedPairSuffixSeam

/-!
# Read the printed original square from the two incoming socket words

The fixed square takes the two signed carry numerals at the original
edge. Its output contour is the reversal of the two incoming words,
in their original left-then-right order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.PlacedInitialSignedSquare

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (e : PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.success)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "enc[" key "]" => (roster).encoding key
local notation "squareVertex" => Sum.inr (Sum.inl e)
local notation "site" => Sum.inl (squareVertex)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)
local notation "Old" => EntranceSitePort (G) (Width) (site)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

variable {ML MR DL DR M C divides twoPower x e measured A}

variable (S : PlacedInitialSignedSquare ML MR DL DR M C divides twoPower x e measured A)

local notation "state" => initialSharedSignedSquareState ML MR DL DR M C divides S.left S.right S.leftPower S.rightPower
local notation "leftWord" => enc[.inl S.left]
local notation "rightWord" => enc[.inr S.right]

local notation "before[" b "]" => (roster).encoding ((slot) (e,b))
local notation "leftSize" => (leftWord).arity
local notation "rightSize" => (rightWord).arity

local notation "port[" b "," i "]" => incomingPort (ML := ML) (MR := MR) (DL := DL) (DR := DR)
  (M := M) (C := C) (divides := divides) (twoPower := twoPower) (x := x) (e := e) b i
local notation "leftArity" => congrArg (fun y => ((roster).encoding y).arity) S.leftSlot
local notation "rightArity" => congrArg (fun y => ((roster).encoding y).arity) S.rightSlot

end SymPlGH.Record.PlacedInitialSignedSquare
