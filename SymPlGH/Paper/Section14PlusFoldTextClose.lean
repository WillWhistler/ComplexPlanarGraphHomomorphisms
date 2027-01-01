module

public import SymPlGH.Paper.Section14PlusSupportFold
public import SymPlGH.Paper.Section14MovingNamesRun
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# Lemma 14.36: the closed text at every outcome of the run

At every outcome `(r, root)` of the run of Lemma 14.23 the text of the expansion of `r` closes (Lemma 14.54), so the
closed text of the input is that of `r` (`plusFoldText_close`, and `plusFoldText_close_parts` at the construction of
Lemma 14.23 from its clauses).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The closed text of an input at every outcome of the run** (Lemma 14.36, by Lemma 14.54): when the run ends with
the record `r`, the closed text of the input is a closed text of `r`. -/
theorem plusFoldText_close (S : Section14Concrete X Cp) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∃ tT : PlusClosedText X Cp r, plusFoldText X S x = some ⟨r, tT⟩ := by
  intro x r root hout
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X S hout
  exact ⟨⟨E, ps, hE⟩, plusFoldText_eq X S hout hE⟩

/-- **The closed text of an input at every outcome of the run**, at the construction of Lemma 14.23 from its
clauses. -/
theorem plusFoldText_close_parts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∃ tT : PlusClosedText X Cp r, plusFoldText X H.concrete x = some ⟨r, tT⟩ :=
  plusFoldText_close X H.concrete

end SymPlGH.Paper.Section14Record
