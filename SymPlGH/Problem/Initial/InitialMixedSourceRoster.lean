module

public import SymPlGH.Problem.Native.NativeLeftGlobalSegment
public import SymPlGH.Problem.Initial.InitialMixedSignedLabels
public import SymPlGH.Problem.NativeRight.NativeRightEntranceEncodedWords

/-!
# The shared source-one roster of the actual initial signed wires

Both shores use the same physical source family. A wire uses
exactly its numbered original kind at both of its comparison cuts.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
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
  (divides : phasePeriod ∣ period)

local notation "Tag" => RightCarryLabel period phasePeriod
local notation "Kind" => Tag ⊕ Tag
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "base" => leftMirrorBase M.large divides

/-- The fixed type of each directed original slot, including the
actual restored original left packet. -/
def initialMixedOriginalSegment : Kind → NativeOriginalSegment (C.source DL.control)
  | .inl t => originalLeftGlobalSegment ML MR DL DR M C divides t
  | .inr t => C.original DL.control t

/-- The single paid source-one alphabet for both original shores. -/
def initialMixedSourceRoster :
    NativeSourceOneRoster DL DR (one) (initialMixedOriginalSegment ML MR DL DR M C divides) (id : Kind → Kind) :=
  placedSourceOneRoster DL DR (one) (initialMixedOriginalSegment ML MR DL DR M C divides) id

variable (twoPower : ∃ a : ℕ, phasePeriod = 2^a) (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val

/-- The same original segment is selected at both comparison
cuts of this actual signed wire. -/
def initialMixedSourceSlot (e : PublicNegativeEdge graph (run).success × Bool) : Kind :=
  initialMixedSignedKind D x divides twoPower (base) (one) e

omit [Nonempty (Fin q)] in
/-- The source slot of the signed rail `j` at the left site `v` is the left slot with the `j`-th
    right tail arm label for the base. -/
theorem initialMixedSourceSlot_left (v : Fin (graph).val.leftVertices)
    (j : Fin (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length) :
    initialMixedSourceSlot MR DR M C divides twoPower x (initialLeftSiteSignedRail D x v j) =
      .inl (rightTailArmLabel divides twoPower (base) _ j) :=
  initialMixedSignedKind_left D x divides twoPower (base) (one) v j

omit [Nonempty (Fin q)] in
/-- The source slot of the signed rail `j` at the right site `v` is the right slot with the `j`-th
    right tail arm label for `one`. -/
theorem initialMixedSourceSlot_right (v : Fin (graph).val.rightVertices) (j : Fin (initialRightSiteArmCount D x v)) :
    initialMixedSourceSlot MR DR M C divides twoPower x (initialRightSiteSignedRail D x v j) =
      .inr (rightTailArmLabel divides twoPower (one) _ j) :=
  initialMixedSignedKind_right D x divides twoPower (base) (one) v j

end SymPlGH.Record
