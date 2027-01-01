module

public import SymPlGH.Paper.Section14CompositeKitLawsRoute
public import SymPlGH.Paper.Section14CompositeRotationNodeValue

/-!
# The laws of the kit for the discs of the rotated forms, at the route (Section 14.10, Lemma 14.43)

At the kit of the route the map `β` passes the crossings of the colour (`recordKit_betaLaw`), the crossings of the
colour with a concatenation of old strings are those with the parts (`route_crossAppend`), and the colour wires are
the undualled colour letters; so the laws `RotLaws` of the discs of the rotated forms hold (`route_rotLaws`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14Composite
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)

variable (r : ℕ)

/-- **The laws of the discs of the rotated forms hold at the kit of the route.** -/
theorem route_rotLaws : RotLaws 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) :=
  ⟨recordKit_betaLaw X r, fun s Y₁ Y₂ h₁ h₂ => route_crossAppend X s Y₁ Y₂ h₁ h₂, fun _ => rfl⟩

end Route

end SymPlGH.Paper.Section14RecordKit
