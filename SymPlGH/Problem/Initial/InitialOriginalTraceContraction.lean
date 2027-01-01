module

public import SymPlGH.Problem.ErasedOriginalHostMateCap
public import SymPlGH.Problem.Initial.InitialOriginalWireColumns
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedTrace
public import Mathlib.Logic.Equiv.Fin.Basic
public import SymPlGH.Problem.Initial.InitialTraceMixedTransport

/-!
# Contract the original host columns at each black contour
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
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
local notation
    "Raw" => EntranceWithHosts (fun e => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) e)).Index) (Fin q)
local notation "Face" => CheckerboardNativeFace graph (run).seed
local notation "Width" => checkerboardNativeFaceWidth graph (run).seed
local notation "Input" => x.val.val.val.val
local notation "Site" => PublicExteriorSite graph
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Trace[" f "]" => {e : Wire // (G).dst e = .inr (.inr f)}
local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding

variable (σ : PublicExteriorSite x.val.val.val.val.graph → Fin q)

local notation "column" => initialOriginalWireColumn ML MR DL DR M C divides twoPower x σ
local notation "draw" => checkerboardNativeTraceCorners graph (run).success (run).seed

private def originalBipAssignment : PublicBlockAssignment graph q q :=
  (fun v => σ (.inl v),fun v => σ (.inr v))

local notation "dual" => fun a b => (q : K)⁻¹ * (D.presentation.block a b)⁻¹
local notation "overlap" => checkerboardDartOverlap (Input) D.presentation.block (dual) (originalBipAssignment x σ)

variable (f : CheckerboardNativeFace x.val.val.val.val.graph
  ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.seed)

local notation "order" => initialTraceIncomingOrder graph (run).success (run).seed f
local notation "Port" => Fin ((Width) f) × Fin 2
local notation "Host" => PublicBlackDart graph × Fin 2

private def contourHost (p : Port) : Host :=
  (publicCheckerboardContourSlots graph (run).success (run).seed
    (checkerboardNativeFaceSlot graph (run).seed f p.1),p.2)

local notation "host[" p "]" => contourHost x f p

omit [Nonempty (Fin q)] in
private theorem contour_wire (p : Port) : ((order) p).val = .inr host[p] :=
  initialTraceIncomingOrder_wire graph (run).success (run).seed f p

private def traceColour (p : Port) : (Raw) ((order) p).val ≃ Fin q :=
  Equiv.cast (congrArg (Raw) (contour_wire x f p))

local notation "readColour" => traceColour ML MR DL DR M C divides twoPower x f

local notation "valueAt" => fun p : Port => fun a : Fin q =>
  embed (initialOriginalHostColumn x σ (publicBlockFaceHost graph host[p].1.val) p.2 a)

end SymPlGH.Record
