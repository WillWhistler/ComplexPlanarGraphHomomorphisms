module

public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The strings of the wire types at the matrix of the datum are bounded (Section 14.10, Lemma 14.43, 'A port is bounded')

At the matrix of the datum a wire type spells one of finitely many strings: a class wire `1 ≤ j ≤ N` of a side, the
string of a readout of a weight of a side, the dual of the current of a vacuum, or the empty string (`routeWl`). So the
strings of all wire types have at most `routeWlBound X` letters (`routeWl_length_le`, Section14RecordKit), and so have the displacement
wires of the kit and the wires of the listed readouts in the catalogue (`concreteCat_wire_length_le`,
`concreteCat_readout_length_le`). The bound depends on the datum only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Record SymPlGH.Source

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The displacement wires of the kit spell at most `routeWlBound X` letters** in the catalogue. -/
theorem concreteCat_wire_length_le (r w : ℕ) :
    ((concreteCat X).wl ((recordKit X r).wire w)).length ≤ routeWlBound X := by
  show (flatLetter (routeBlocks X).wl (w, false)).length ≤ _
  simp only [flatLetter, Bool.false_eq_true, ↓reduceIte]
  exact routeWl_length_le X w

/-- **The wires of the listed readouts spell at most `routeWlBound X` letters** in the catalogue. -/
theorem concreteCat_readout_length_le (s : Bool) (j : ℕ) :
    ((concreteCat X).wl ((concreteCat X).readoutWire s j)).length ≤ routeWlBound X := by
  show (flatLetter (routeBlocks X).wl ((routeBlocks X).block s j, false)).length ≤ _
  simp only [flatLetter, Bool.false_eq_true, ↓reduceIte]
  exact routeWl_length_le X _

end Route

end SymPlGH.Paper.Section14Record
