module

public import SymPlGH.Problem.Initial.InitialSharedSignedSquareWidths
public import SymPlGH.Problem.Initial.InitialSquareReceipt
public import SymPlGH.Problem.Entrance.EntrancePlacedVacuumConnectors

/-!
# Place the completed original signed square at its original vertex

Both old half-ribbon words keep their measured names. Each of the two
selected vacuum sources has its own two fixed bank marks on this disc.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization Set unitInterval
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
local notation "Port" => EntranceSitePort (G) (Width) (site)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "disc" => (A.vertex (site)).rayAligned.disk
local notation "chart" => (A.vertex (site)).rayAligned.chart
local notation "outside" => fineRibbonDrawing A.strip A.strips (Width)
local notation "caps" => initialSignedSquareCaps D x e
local notation "state[" l "," r "," p "," q "]" =>
  initialSharedSignedSquareState ML MR DL DR M C divides l r p q
local notation "cap[" l "," r "," p "," q "]" =>
  initialSharedSignedSquare ML MR DL DR M C divides l r p q
local notation "widthRead[" l "," r "," h "," k "]" =>
  initialSharedSignedSquare_capWidth ML MR DL DR M C divides twoPower x e l r h k

local notation "done[" l "," r "," p "," q "]" =>
  initialSignedSquareCompletion ML MR DL DR M C divides l r p q

/-- The two banks are attached to the same square that reads the
actual old left and right slot selections. -/
structure PlacedInitialSignedSquare where
  left : RightCarryLabel period phasePeriod
  right : RightCarryLabel period phasePeriod
  leftSlot : (slot) (e,true) = .inl left
  rightSlot : (slot) (e,false) = .inr right
  leftPower : left.power.val = 1
  rightPower : right.power.val = 1
  row : NumberedRimCapMeasure (chart) (outgoingRibbonCap A.strip (site))
  inherited : row.reverseCap = (A.row (site)).reverseCap
  names : Fin (state[left,right,leftPower,rightPower]).arity ≃ Port
  hi : unitInterval
  gap : (0 : unitInterval) < hi
  drawing : PlaneDrawing (done[left,right,leftPower,rightPower]).completedGraph
  oldLeft : ∀ i : Fin (enc[.inl left]).arity,
    (names (Fin.castAdd (enc[.inr right]).arity i).rev).val =
      ⟨((caps) 1).val.1,Fin.cast ((widthRead[left,right,leftSlot,rightSlot] 1).symm) i⟩
  oldRight : ∀ i : Fin (enc[.inr right]).arity,
    (names (Fin.natAdd (enc[.inl left]).arity i).rev).val =
      ⟨((caps) 0).val.1,Fin.cast ((widthRead[left,right,leftSlot,rightSlot] 0).symm) i⟩
  outAt : ∀ i, drawing.point ((done[left,right,leftPower,rightPower]).completedOutputPort i) =
    (outside).point ((names i).val,!(names i).val.1.2)
  rightAt : ∀ i, drawing.point ((done[left,right,leftPower,rightPower]).completedRightPort i) =
    roundRimTraversal (chart) row.base (completedInputTime gap (completedVacuumSlot true i))
  leftAt : ∀ i, drawing.point ((done[left,right,leftPower,rightPower]).completedLeftPort i) =
    roundRimTraversal (chart) row.base (completedInputTime gap (completedVacuumSlot false i))
  supportInside : drawing.support ⊆ (disc)
  shared : drawing.support ∩ (outside).support = range (fun p : Port => (outside).point (p.val,!p.val.1.2))
  clearGap : ∀ t < hi, roundRimTraversal (chart) row.base t ∉ (outside).support

namespace PlacedInitialSignedSquare

variable (S : PlacedInitialSignedSquare ML MR DL DR M C divides twoPower x e measured A)

/-- Read the physically placed owner's fixed table and both bank labels. -/
abbrev completed := done[S.left,S.right,S.leftPower,S.rightPower]

/-- The same new connector curves end at both actual marked bank
inputs of the retained completed owner. -/
theorem vacuumConnectors_ownerInputs (radius : ℝ) (i : Fin 2) :
    completedVacuumConnector (chart) S.row.base S.gap radius true i 1 =
      S.drawing.point (S.completed.completedRightPort i) ∧
    completedVacuumConnector (chart) S.row.base S.gap radius false i 1 =
      S.drawing.point (S.completed.completedLeftPort i) :=
  ⟨(completedVacuumConnector_one (chart) S.row.base S.gap radius true i).trans (S.rightAt i).symm,
    (completedVacuumConnector_one (chart) S.row.base S.gap radius false i).trans (S.leftAt i).symm⟩

end PlacedInitialSignedSquare

end SymPlGH.Record
