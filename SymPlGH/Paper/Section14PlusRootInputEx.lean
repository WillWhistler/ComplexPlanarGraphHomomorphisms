module

public import SymPlGH.Paper.Section14PlusKeyDiscOn
public import SymPlGH.Paper.Section14PlusRootSuppColourOn

/-!
# The data of the disc of the key of the root at the closed text of the disc of the root (proof of Lemma 14.36)

The closed text of a disc is the expansion of the term of the disc, and the term of the key of the disc at the empty
position is that term; so the key of the disc with the empty position and any station has the data of a disc at its
position (`plusDiscAtDataOn_exists`).

* `plusDiscAtDataOn_root`: **the key of the disc of a closed text at the empty position has the data of a disc**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 4000000 in
/-- **The key of the disc of a closed text at the empty position has the data of a disc**, at every station, with the
names of the runs of the closed text of the disc. -/
theorem plusDiscAtDataOn_root {r : Record} (tD : PlusDiscText X Cp r)
    (ω : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks) :
    ∃ d : PlusDiscAtDataOn X r tD.toOn, d.Valid (plusHidOn X r tD.toOn) (tD.Δ, [], ω) :=
  plusDiscAtDataOn_exists X r tD.toOn (tD.Δ, [], ω) (plusHidOn X r tD.toOn)
    (tD.Δ.term (plusKinds (concreteCat X) r.program)) tD.hE (by simp [Term.sub]) rfl

end SymPlGH.Paper.Section14Record
