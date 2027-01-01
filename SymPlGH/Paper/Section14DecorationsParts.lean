module

public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# Lemma 14.47 from the clauses of the construction at the matrix of the datum (Section 14.10)

As `lemma14_17_of_parts` for Lemma 14.23: from the clauses `Section14ConcreteParts` and a wire system, the
construction of Lemma 14.23 at the matrix of the datum (`Section14ConcreteParts.concrete`) runs to
closed records, and at
every one of them Lemma 14.47 holds for its expansion `D⁺` (`lemma_14_47_of_parts`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Lemma 14.47 from the clauses of the construction** at the matrix of the datum: at every closed record of the
run, for every text tuple. -/
theorem lemma_14_47_of_parts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) :
    Lemma1447At X Cp r y :=
  lemma_14_47_concrete X H.concrete h y

end SymPlGH.Paper.Decorations
