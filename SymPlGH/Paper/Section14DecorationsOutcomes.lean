module

public import SymPlGH.Paper.Section14DecorationsFull

/-! # Lemma 14.47 with the two outcomes of Lemma 14.23 explicit -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Complexity SymPlGH.Complexity.Structured RibbonDiagram

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

open SymPlGH.Decision.Even.Open

/-- The same run either returns the value zero or produces a closed record
with the decorations of Lemma 14.47. Every nonzero instance is in the latter case. -/
theorem lemma_14_47_outcomes_at {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    type_of% (lemma_14_47_full_at H) ∧
    ∀ x : Input D,
      ((H.concrete.pieces.run x).outcome = none ∧ value D x = 0) ∨
      ∃ (r : Record) (root : ℕ) (hr : (H.concrete.pieces.run x).outcome = some (r, root)),
        r.IsClosed root ∧ value D x = (q : ℂ) ^ r.q * r.closedValue H.concrete.pieces.K root ∧
        type_of% ((lemma_14_47_full_at H).2.2 x r root hr) := by
  have run := H.concrete.pieces.run_spec
  refine ⟨lemma_14_47_full_at H, fun x => ?_⟩
  cases hr : (H.concrete.pieces.run x).outcome with
  | none => exact Or.inl ⟨rfl, run.2.1 x hr⟩
  | some o =>
    obtain ⟨r, root⟩ := o
    obtain ⟨-, hc, -, he, -⟩ := run.2.2.1 x r root hr
    exact Or.inr ⟨r, root, rfl, hc, he, (lemma_14_47_full_at H).2.2 x r root hr⟩

end Route

/-- All instances of the replica, with the zero alternative of Lemma 14.23. -/
theorem lemma_14_47_outcomes {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1), letI := E.nonempty;
      Nonempty (RouteWireSystem E.X) ∧ ∀ W : RouteWireSystem E.X,
      ∃ H : Section14ConcreteParts E.X (Cy.replicaAtRoots 1) W,
        type_of% (lemma_14_47_outcomes_at H) := by
  obtain ⟨E, hW, hE⟩ := lemma_14_47_full Cy even raw
  let _ := E.nonempty
  refine ⟨E, hW, fun W => ?_⟩
  obtain ⟨H, -⟩ := hE W
  exact ⟨H, lemma_14_47_outcomes_at H⟩

/-- **Lemma 14.47 (Step 9: decorations).** The printed statement: `lemma_14_47_outcomes`. -/
alias lemma_14_47 := lemma_14_47_outcomes

end SymPlGH.Paper.Decorations
