module

public import SymPlGH.Problem.Initial.InitialRightRailRoles
public import SymPlGH.Problem.Entrance.EntranceSourceCutRead
public import SymPlGH.Problem.Initial.InitialRightNamedLegColumns
public import SymPlGH.Problem.Mixed.MixedEntranceOriginalValue

/-!
# Original right columns on the mixed signed and physical rail names

The raw outgoing coordinates retain the original signed fine class or
physical left colour, as determined by the same original marked arm.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.Source SymPlGH.CopyPartition
open SymPlGH.Envelope SymPlGH.TwoSorted NativeSourceOneRoster FieldReaderCycle MarkedRectangularOperator
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open PlanarHom MultiGraph Kasteleyn
open scoped Classical Matrix BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}

abbrev InitialRightMixedSourceColumns.nativeEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool
open InitialRightMixedSourceColumns

local notation "input" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton input (run).success (run).seed
local notation "Wire" => CheckerboardNativeWire input (run).success
local notation "site" => (Sum.inl (Sum.inr v))
local notation "plate" => (Sum.inl site)
local notation "m" => initialRightSiteArmCount D x v
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialRightSitePhysicalHost D x v j k
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "positive" => initialRightSiteArmCount_pos D x v
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) tag[j]
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m

variable {U Kind Slot : Type} [Fintype Kind] [Fintype Slot] {unit : U}
  {source : U → PlacedCheckerboardSource D.residuePalette false true
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  {roster : NativeSourceOneRoster DL DR unit original kind} {first : nativeEdges D x → Slot}

local notation "before[" e "]" => roster.encoding (first e)
local notation "Raw[" e "]" => EntranceWithHosts (H := PublicBlackDart input × Fin 2)
  (fun n => NativeOriginalSegment.Index (original (kind (first n)))) (Fin q) e
local notation "Out" => {e : Wire // (G).src e = site}
local notation "atWire" => initialRightSiteOutgoingOrder D x v
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2

variable (armRead : ∀ j : Fin (initialRightSiteArmCount D x v),
  EntranceSourceCutRead (roster.encoding (first (initialRightSiteSignedRail D x v j))).word
    ((C.sourceOneRoster DL DR).encoding
      (rightTailArmLabel divides twoPower (nativeSourceOne C.large) (initialRightSiteArmCount D x v) j)).word
    (roster.encoding (first (initialRightSiteSignedRail D x v j))).ambientInclusion
    ((C.sourceOneRoster DL DR).encoding
      (rightTailArmLabel divides twoPower (nativeSourceOne C.large) (initialRightSiteArmCount D x v)
          j)).ambientInclusion
    (roster.encoding (first (initialRightSiteSignedRail D x v j))).encoded.cut.gauge
    ((C.sourceOneRoster DL DR).encoding
      (rightTailArmLabel divides twoPower (nativeSourceOne C.large) (initialRightSiteArmCount D x v)
          j)).encoded.cut.gauge)

def rightSourceAt (j : Fin m) (k : Fin 3) : Fin q → Raw[((atWire) (j,k)).val] → ℂ :=
  Fin.cases (motive := fun k => Fin q → Raw[((atWire) (j,k)).val] → ℂ)
    (fun i => (initialRightSiteOutgoingOrder_signed D x v j).symm ▸
      (Pi.single (fieldReaderClass rows i) 1 ∘ (armRead j).coordinates : Raw[(.inl signed[j])] → ℂ))
    (fun k i => (initialRightSiteOutgoingOrder_physical D x v j k).symm ▸
      (rightHostRailColumn (D := D) (period := period) k i : Raw[(.inr host[j,k])] → ℂ)) k

/-- The signed fine-class and singleton physical host columns
placed on the original outgoing occurrence equivalence. -/
def originalRightMixedColumn (e : Out) : Fin q → Raw[e.val] → ℂ :=
  Equiv.piCongrLeft (fun e : Out => Fin q → Raw[e.val] → ℂ) (atWire)
    (fun p => rightSourceAt armRead p.1 p.2) e

/-- The original unencoded right coupon in its original directed
incidence words, before the exact physical chart correction. -/
def originalRightMixedSourceValue (pin : (e : Out) → Raw[e.val]) : ℂ :=
  ∑ i : Fin q, originalRightSiteCoefficient (DR := DR) (C := C) (divides := divides)
    (twoPower := twoPower) (x := x) (v := v) i *
      ∏ e : Out, originalRightMixedColumn armRead e i (pin e)

local notation "Colour" => Fin q ⊕ Fin q
local notation "Before[" e "]" => EntranceWithHosts (fun n => Fin (before[n]).arity → Colour) (Fin 1 → Colour) e
local notation "gate" => mixedEntranceChart (l := q) (r := q) (fun e => (before[e]).ambientInclusion)
local notation "gauges" => mixedEntranceUnits (fun e => (before[e]).encoded.cut.gauge)
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K

variable (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

end SymPlGH.Record.OriginalRightSiteDecoder
