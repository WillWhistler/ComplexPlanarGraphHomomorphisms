module

public import SymPlGH.Even.Direct.Route.RouteStartsRead

/-!
# The reader letters of the node tables of the route

Section 14 (every strand has a start with a variable of the text, read at a datum letter).

The node tables of the route read the letters of the expansion of the route: the readers of the fresh outputs, of the
read inputs and of the cuts read the datum letter of their letter (`routeTableSide_readLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The node tables of the route read the letters of its expansion** (Lemma 14.34): the reader letter of the node
tables of the route is the letter map of the expansion of its compile. -/
theorem routeTableSide_readLetter : (routeTableSide X).NT.readLetter = (routeCompileX X).letterOf :=
  rfl

end Route

end SymPlGH.Record.Direct
