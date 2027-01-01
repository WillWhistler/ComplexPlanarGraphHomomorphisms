module

public import SymPlGH.Problem.Initial.InitialMixedSourceRoster
public import SymPlGH.Problem.Entrance.EntranceSourceCutRead

/-!
# The actual common signed atlas lanes on both original sites

The fixed common packet is read at the same original signed
occurrence on the left and right. Its word, occupied chart length
and original current are transported by the same slot selection.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical

section EqualSlots

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (codes : NativeSourceOneRoster DL DR one original kind) {a b : Slot} (same : a = b)

def sameCut : EntranceSourceCutRead (codes.encoding a).word (codes.encoding b).word
    (codes.encoding a).ambientInclusion (codes.encoding b).ambientInclusion
    (codes.encoding a).encoded.cut.gauge (codes.encoding b).encoded.cut.gauge := by
  subst b
  exact ⟨rfl,Equiv.refl _,fun _ => rfl,rfl,fun _ _ => rfl⟩

end EqualSlots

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
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "base" => leftMirrorBase M.large divides
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "common[" e "]" => (roster).encoding ((slot) e)

section Left

variable (v : Fin x.val.val.val.val.graph.val.leftVertices)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length
local notation "left[" j "]" => .inl (rightTailArmLabel divides twoPower (base) m j)
local notation "e[" j "]" => initialLeftSiteSignedRail D x v j
local notation "localCut[" j "]" => (roster).encoding left[j]

/-- The actual signed common strip reads the same original left
cut, including the field chart and its original lane numbers. -/
def initialMixedLeftCutRead (j : Fin m) :
    EntranceSourceCutRead (common[e[j]]).word (localCut[j]).word
      (common[e[j]]).ambientInclusion (localCut[j]).ambientInclusion
      (common[e[j]]).encoded.cut.gauge (localCut[j]).encoded.cut.gauge :=
  sameCut (roster) (initialMixedSourceSlot_left MR DR M C divides twoPower x v j)

end Left

section Right

variable (v : Fin x.val.val.val.val.graph.val.rightVertices)
local notation "m" => initialRightSiteArmCount D x v
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "e[" j "]" => initialRightSiteSignedRail D x v j
local notation "localCut[" j "]" => (C.sourceOneRoster DL DR).encoding tag[j]

set_option maxHeartbeats 600000 in
/-- The actual signed common strip reads the original right
field circuit's own canonical chart on the same original lane. -/
def initialMixedRightCutRead (j : Fin m) :
    EntranceSourceCutRead (common[e[j]]).word (localCut[j]).word
      (common[e[j]]).ambientInclusion (localCut[j]).ambientInclusion
      (common[e[j]]).encoded.cut.gauge (localCut[j]).encoded.cut.gauge :=
  sameCut (roster) (initialMixedSourceSlot_right MR DR M C divides twoPower x v j)

end Right

end SymPlGH.Record
