module

public import SymPlGH.Problem.Initial.InitialOriginalSourceColumns
public import SymPlGH.Problem.Initial.InitialNativeWireSources
public import SymPlGH.Problem.Initial.InitialRightOriginalWeights

/-!
# Read the original marked columns on the literal signed and host wires
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical Matrix BigOperators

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

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)

local notation
    "Raw" => EntranceWithHosts (fun e => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) e)).Index) (Fin q)
local notation "Site" => PublicExteriorSite graph
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Host" => (PublicBlackDart graph × Fin 2)

variable (σ : PublicExteriorSite x.val.val.val.val.graph → Fin q)
local notation "column" => initialOriginalWireColumn ML MR DL DR M C divides twoPower x σ

section Left

variable (v : Fin x.val.val.val.val.graph.val.leftVertices)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length
local notation "atWire" => initialLeftSiteOutgoingOrder D x v
local notation "signed[" j "]" => initialLeftSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialLeftSitePhysicalHost D x v j k
local notation "leftRead[" j "]" => initialMixedLeftCutRead ML MR DL DR M C divides twoPower x v j
local notation
    "leftClass" => fieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2)

end Left

section Right

open SymPlGH.Record.OriginalRightSiteDecoder

variable (v : Fin x.val.val.val.val.graph.val.rightVertices)
local notation "m" => initialRightSiteArmCount D x v
local notation "atWire" => initialRightSiteOutgoingOrder D x v
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialRightSitePhysicalHost D x v j k
local notation "rightRead" => initialMixedRightCutRead ML MR DL DR M C divides twoPower x v
local notation "rightClass" => fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

end Right

local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding

/-- Match the original physical host column, including its
directed dual and the original q⁻¹ factor. -/
def initialOriginalHostColumn (v : Site) (k : Fin 2) (a : Fin q) : K :=
  match v with
  | .inl v => if a = σ (.inl v) then 1 else 0
  | .inr v => if k = 0 then D.presentation.block a (σ (.inr v))
      else (q : K)⁻¹ * (D.presentation.block a (σ (.inr v)))⁻¹

end SymPlGH.Record
