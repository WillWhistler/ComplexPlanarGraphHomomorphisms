module

public import SymPlGH.Paper.Section14CompositeLemmaConcrete
public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordPlusValueScalars

/-!
# Lemma 14.43 at the labelled diagram `D⁺` of every even datum

The labelled diagram `D⁺` is the closed record at the outcome of the run of Lemma 14.23. Its root is the content of
its one face, a box on the empty string, and every fixed scalar is taken out once there (`scalarsOnce_of`, from the
invariants of the run and the bound on the scalars). So the disc of the root exists and has the properties of
Lemma 14.43 (`Section14ConcreteParts.compositeLemma`), at the clauses of every even datum (`partsEvery`).

* `Section14ConcreteParts.compositeLemma_full`: **Lemma 14.43** at the closed record of every outcome of the run;
* `lemma_14_43_full`: **Lemma 14.43** at every even datum of finite raw type, every entrance and wire system.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

/-- **Lemma 14.43 at the labelled diagram `D⁺`** (Section 14.10, Step 5): there are bounds `D`, `B`, which depend on
the datum only, such that at every input whose run has an outcome, the closed record `r` of the outcome (the labelled
diagram `D⁺`, its root the content of its one face) is a record of the run, and the content of its root has a disc of
the family with the properties of Lemma 14.43, its constructions (C1) bounded by `D` and `B`, every fixed scalar being
taken out once; the legs are read by the readers of their letters. -/
theorem Section14ConcreteParts.compositeLemma_full {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    ∃ Dn Bn, ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records ∧
      r.faces = [([], [], root)] ∧
      ∃ Δ, Record.discAt (concreteCat X)
            (fun _ _ _ a => CExpr.read ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a))
            (recordKit X Cp.tagPeriod) r root = some Δ ∧
          Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) H.concrete.pieces.scalars r root Dn Bn Δ := by
  obtain ⟨Dn, Bn, hCL⟩ := Section14ConcreteParts.compositeLemma_core H H.concrete.pieces.scalars
  refine ⟨Dn, Bn, fun x r root h => ?_⟩
  obtain ⟨hcl, -, -, -, hinv, -, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hf : (([] : List ℕ), ([] : List (List RItem)), root) ∈ r.faces := by rw [hcl.2.2.2]; simp
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  exact ⟨hmem, hcl.2.2.2, hCL x r hmem _ hf ht' (scalarsOnce_of hinv.exprBackward hcl hroot' hsc)⟩

end Route

/-- **Lemma 14.43** (`lemm:14.s.composite`) at every even datum of finite raw type with a conjugation at the roots of
its copy scales, every entrance of the route and every wire system, at the clauses of the datum (`partsEvery`): there
are bounds `D`, `B`, which depend on the datum only, such that at every input whose run has an outcome the closed
record of the outcome (the labelled diagram `D⁺`) is a record of the run with the one face of its root, and the
content of its root has a disc of the family with the properties of Lemma 14.43, every fixed scalar being taken out
once: every part lies in a disc of the family, the discs are nested or disjoint and polynomially many, the term of the
root is `D⁺`, and the edges are led as in (a) and (b). -/
theorem lemma_14_43_full {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
    (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots) (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      ∃ Dn Bn, ∀ x r root, ((partsEvery Cy hev hraw hroots E W).concrete.pieces.run x).outcome = some (r, root) →
        r ∈ (recordRun D (concreteEntrance E.X Cy) selectMove (partsEvery Cy hev hraw hroots E W).concrete.ops
          x).records ∧
        r.faces = [([], [], root)] ∧
        ∃ Δ, Record.discAt (concreteCat E.X)
              (fun _ _ _ a => CExpr.read ((plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).X.letterOf a))
              (recordKit E.X Cy.tagPeriod) r root = some Δ ∧
            Record.CompositeLemma (concreteCat E.X) (recordKit E.X Cy.tagPeriod)
              (partsEvery Cy hev hraw hroots E W).concrete.pieces.scalars r root Dn Bn Δ := by
  let _ := E.nonempty
  intro W
  exact Section14ConcreteParts.compositeLemma_full (partsEvery Cy hev hraw hroots E W)

end SymPlGH.Paper.Section14Composite
