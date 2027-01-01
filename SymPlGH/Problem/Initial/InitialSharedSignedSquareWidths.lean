module

public import SymPlGH.Problem.Initial.InitialSharedSignedSquare
public import SymPlGH.Problem.Initial.InitialSignedSquareCaps
public import SymPlGH.Problem.Initial.InitialSignedSquareMeasuredAtlas
public import SymPlGH.Problem.Initial.InitialMixedSquareLabels
public import SymPlGH.Problem.Mixed.MixedEntranceSourceWord

/-!
# The common fine widths at the actual original square

The same two source-one slots are used at the site and the central
square. The measured cap reads their actual right-then-left widths.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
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
  (left right : RightCarryLabel period phasePeriod)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "W" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2)
  (mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl))

/-- Both paid cap widths are the same executed common widths on
these two exact incoming original signed half-ribbons. -/
theorem initialSharedSignedSquare_capWidth
    (leftSlot : (slot) (e,true) = .inl left) (rightSlot : (slot) (e,false) = .inr right) (i : Fin 2) :
    (W) (initialSignedSquareCaps D x e i).val.1 =
      ![((roster).encoding (.inr right)).arity,((roster).encoding (.inl left)).arity] i := by
  rw [initialSignedSquareCaps_name]
  change ((roster).encoding ((slot) (e,finTwoEquiv i))).arity = _
  fin_cases i
  · exact congrArg (fun t => ((roster).encoding t).arity) rightSlot
  · exact congrArg (fun t => ((roster).encoding t).arity) leftSlot

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

end SymPlGH.Record
