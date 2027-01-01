module

public import SymPlGH.Problem.Initial.InitialLeftMixedLegColumns
public import SymPlGH.Problem.Initial.InitialLeftOutgoingRibbons
public import SymPlGH.Problem.Initial.InitialMixedSourceCutRead
public import SymPlGH.Problem.Mixed.MixedEntranceOriginalValue

/-!
# The source-one table of the original left vertex

Ordinary host pins and encoded signed pins are read in the original
numbered triple at each outgoing occurrence.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle FramedProductData RightEntranceCarriers NativeSourceOneRoster
open SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph Kasteleyn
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
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "site" => (Sum.inl (.inl v : PublicExteriorSite graph))
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Out" => {e : Wire // (G).src e = site}
local notation "atWire" => initialLeftSiteOutgoingOrder D x v
local notation "signed[" j "]" => initialLeftSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialLeftSitePhysicalHost D x v j k
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "cut[" e "]" => (roster).encoding ((slot) e)
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (leftMirrorBase M.large divides) m j
local notation "enc[" j "]" => (roster).encoding (.inl tag[j])
local notation "read[" j "]" => initialMixedLeftCutRead ML MR DL DR M C divides twoPower x v j
local notation "Raw[" e "]" => EntranceWithHosts
  (fun s => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) s)).Index) (Fin q) e
local notation "Fine[" e "]" => EntranceWithHosts (fun s => Fin cut[s].arity → Colour) (Fin 1 → Colour) e
local notation "gate" => mixedEntranceChart (H := PublicBlackDart graph × Fin 2) (l := q) (r := q)
  (fun e => cut[e].ambientInclusion)
local notation "gauges" => mixedEntranceUnits (H := PublicBlackDart graph × Fin 2) (fun e => cut[e].encoded.cut.gauge)
local notation
    "classOf" => fieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2)
local notation "coeff" => originalLeftSiteCoefficient MR M divides twoPower x v

attribute [local irreducible] initialMixedSourceSlot initialLeftMixedOrderedPiece

set_option maxHeartbeats 800000 in
def leftColumnAt (j : Fin m) (k : Fin 3) : Fin q → Raw[((atWire) (j,k)).val] → ℂ :=
  Fin.cases (motive := fun k => Fin q → Raw[((atWire) (j,k)).val] → ℂ)
    (fun i => (initialLeftSiteOutgoingOrder_signed D x v j).symm ▸
      (Pi.single ((classOf) i) 1 ∘ (read[j]).coordinates : Raw[(.inl signed[j])] → ℂ))
    (fun k i => (initialLeftSiteOutgoingOrder_physical D x v j k).symm ▸
      (Pi.single i 1 : Raw[(.inr host[j,k])] → ℂ)) k

set_option maxHeartbeats 800000 in
/-- The original raw left columns on the named outgoing wires. -/
def originalLeftMixedColumn (e : Out) : Fin q → Raw[e.val] → ℂ :=
  Equiv.piCongrLeft (fun e : Out => Fin q → Raw[e.val] → ℂ) (atWire)
    (fun p => leftColumnAt ML MR DL DR M C divides twoPower x v p.1 p.2) e

local notation "column" => originalLeftMixedColumn ML MR DL DR M C divides twoPower x v

/-- The source-one value of the left table at a pin. -/
def originalLeftMixedSourceValue (pin : (e : Out) → Raw[e.val]) : ℂ :=
  ∑ i : Fin q, (coeff) i * ∏ e : Out, (column) e i (pin e)

/-- Read the fine signed word at its original outgoing occurrence. -/
def originalLeftMixedArmPins (out : (e : Out) → Fine[e.val]) (j : Fin m) :
    Fin cut[signed[j]].arity → Colour :=
  Eq.rec (motive := fun e _ => Fine[e]) (out ((atWire) (j,0))) (initialLeftSiteOutgoingOrder_signed D x v j)

/-- Read the unchanged singleton host word at its original occurrence. -/
def originalLeftMixedHostPins (out : (e : Out) → Fine[e.val]) (j : Fin m) (k : Fin 2) : Fin 1 → Colour :=
  Eq.rec (motive := fun e _ => Fine[e]) (out ((atWire) (j,k.succ))) (initialLeftSiteOutgoingOrder_physical D x v j k)

local notation "armPins" => originalLeftMixedArmPins ML MR DL DR M C divides twoPower x v
local notation "hostPins" => originalLeftMixedHostPins ML MR DL DR M C divides twoPower x v

variable (F : OriginalLeftRootDecoder ML MR M divides twoPower x v)

end SymPlGH.Record
