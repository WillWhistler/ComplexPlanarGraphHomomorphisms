module

public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.IslandLabels

/-!
# The decoders of the node tables of the route

Lemma 14.13 (the decoders of the two shores), Lemmas 14.34 and 14.37.

The decoders of the node tables of the route are the decoders of the table (`routeNT_decoder`): no old label is one
(`routeDecoder_old`), no island label (`routeDecoder_islandLabel`) and not the transport label
(`routeDecoder_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The decoders of the node tables of the route are the decoders of the table** of both shores. -/
theorem routeNT_decoder (l : ℕ) : (routeTableSide X).NT.decoder l =
    decide (l ∈ (routeTable X (routeTyping X)).decoders false ++ (routeTable X (routeTyping X)).decoders true) :=
  rfl

/-- A label that is a decoder of neither shore is no decoder of the node tables of the route. -/
theorem routeDecoder_of_not {l : ℕ} (h : ∀ s, l ∉ (routeTable X (routeTyping X)).decoders s) :
    (routeTableSide X).NT.decoder l = false := by
  rw [routeNT_decoder, decide_eq_false_iff_not]
  intro hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h false hl
  · exact h true hl

/-- **No old label is a decoder at the route** (Lemma 14.13). -/
theorem routeDecoder_old : ∀ l ∈ (routeTable X (routeTyping X)).oldLabels, (routeTableSide X).NT.decoder l = false :=
  fun l hl => routeDecoder_of_not X fun s hs => ((routeTable X (routeTyping X)).decodersApart s l hs).1 hl

/-- **No island label is a decoder at the route** (Lemma 14.37). -/
theorem routeDecoder_islandLabel (sh : IslandShape) :
    (routeTableSide X).NT.decoder ((routeTable X (routeTyping X)).islandLabel sh) = false :=
  routeDecoder_of_not X fun s => (((routeTable X (routeTyping X)).islandLabel_apart sh).2.2.2.2.2.2 s).2.1

/-- **The transport label is no decoder at the route** (Section 14). -/
theorem routeDecoder_transport :
    (routeTableSide X).NT.decoder (routeTable X (routeTyping X)).transportLabel = false :=
  routeDecoder_of_not X fun s => ((routeTable X (routeTyping X)).transportApart.2.2.2.2 s).2

end Route

end SymPlGH.Record.Direct
