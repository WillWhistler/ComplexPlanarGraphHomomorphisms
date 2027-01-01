module

public import SymPlGH.Paper.Section14PlusSupportFull
public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14RecordPlusDatumMembers
public import SymPlGH.Paper.WireSystemRouteReplica

/-!
# Lemma 14.36 (Support) at the table of `D⁺`, from the support witness at every entrance

* `PlusSupportAt`: at an entrance and the clauses of Section 14 at a wire system, a polynomial-time program computes,
  for every input whose run ends with a closed record, and every closing of its expansion, a witness set of the
  support of the table `F` of the expansion `D⁺` of the record (`plusLiftedTable`).
* `PlusSupportEvery`: `PlusSupportAt` at every entrance of every datum, every wire system and the clauses of Section 14
  there, given a cyclic presentation of finite raw type at the period of the entrance, the coupons of the expansion and
  a block of the lines.
* `lemma_14_36_plus_of_every`: Lemma 14.36 at every even datum of finite raw type, along the run of Lemma 14.17, for
  every entrance and wire system of the replica of order one at roots, read on the instances of the datum: the
  statement of `lemma_14_36_plus_full` with no further input.
* `lemma_14_36_plus_of_every_entrances`: the same, with the entrance and a wire system of the replica, at which the
  statement is read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section At

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **Lemma 14.36 at the table of `D⁺` at one wire system**: a polynomial-time program computing, at every input whose
run ends with a closed record, and every closing of its expansion, a witness set of the support of the table `F`. -/
def PlusSupportAt (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)] {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
    {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) : Prop :=
  ∃ witness : Program (Input D)
      (List Unit × List (List (Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))) (InputBits D)
      (physicalTypeSearchSourceEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
          some (⟨[], [], E⟩, ps)),
        IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x)

end At

/-- **Lemma 14.36 at the table of `D⁺` at every entrance**: `PlusSupportAt` at every entrance of every datum, every
wire system and the clauses of Section 14 there, given a cyclic presentation of finite raw type at the period of the
entrance, the coupons of the expansion and a block of the lines. -/
def PlusSupportEvery : Prop :=
  ∀ {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀}
    {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
    {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
      (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
    {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
    (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
    {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (Cp₀ : FramedCyclicPresentation D period), Cp₀.HasFiniteRawType →
    PlusTDCouponsMemT X (routeTyping X) (concExtra X) →
    Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks) → PlusSupportAt X H

section Printed

open SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
  (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
  (hraw : Cy.HasFiniteRawType)
  (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1))

/-- **Lemma 14.36 (Support)** (`lemm:14.Support`) at every even datum of finite raw type, along the run of Lemma
14.17, for every entrance and wire system of the replica of order one at roots, from the support witness at every
entrance: a polynomial-time program computes, for every instance `x` whose run ends at a closed record, a witness set
of the support of the table `F` of the expansion `D⁺` of the record. -/
theorem lemma_14_36_plus_of_every (every : PlusSupportEvery) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      ∃ witness : Program (Input D)
          (List Unit × List (List (Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth)))
          (InputBits D) (physicalTypeSearchSourceEncoding (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth),
        ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
          ∀ {E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []} {ps : List ℕ}
            (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X))
              (runWs E.X (Cy.replicaAtRoots 1) r) (runText E.X (Cy.replicaAtRoots 1) r) =
                some (⟨[], [], E'⟩, ps)),
            IsSupportWitness (routeLetters E.X).K (plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE)
              (witness.run x) := by
  let _ := E.nonempty
  intro W
  obtain ⟨w, hw⟩ := every E.X (partsEvery (Cy.replicaAtRoots 1)
      (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
      (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
      (Cy.replicaAtRoots_conjugationRoots 1) E W)
    (Cy.replicaAtRoots 1).atTagPeriod
    ((Cy.replicaAtRoots 1).hasFiniteRawType_atTagPeriod
      (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw))
    (plusTD_couponsMem E.X (routeBlocks E.X) (routeBanks E.X))
    ⟨(plusML E.X (routeTyping E.X) (concExtra E.X)).readingBlock⟩
  exact ⟨w.comp (D.replicaOneConnectedProgram (Cy.rootCoefficients 1)),
    fun x r' root hout E' ps hE => hw _ r' root hout hE⟩

include hev hraw in
/-- **Lemma 14.36 (Support)** (`lemm:14.Support`) at every even datum of finite raw type, from the support witness at
every entrance: the replica of order one at roots has an entrance with a wire system, and at every entrance and wire
system a polynomial-time program computes, for every instance `x` whose run ends at a closed record, a witness set of
the support of the table `F` of the expansion `D⁺` of the record. -/
theorem lemma_14_36_plus_of_every_entrances (every : PlusSupportEvery) :
    (∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1),
      letI := E.nonempty
      Nonempty (RouteWireSystem E.X)) ∧
    ∀ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1),
      letI := E.nonempty
      ∀ W : RouteWireSystem E.X,
        let S := (partsEvery (Cy.replicaAtRoots 1)
          (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
          (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
          (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
        let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
        ∃ witness : Program (Input D)
            (List Unit × List (List (Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth)))
            (InputBits D) (physicalTypeSearchSourceEncoding (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth),
          ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
            ∀ {E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []} {ps : List ℕ}
              (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X))
                (runWs E.X (Cy.replicaAtRoots 1) r) (runText E.X (Cy.replicaAtRoots 1) r) =
                  some (⟨[], [], E'⟩, ps)),
              IsSupportWitness (routeLetters E.X).K (plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE)
                (witness.run x) := by
  refine ⟨?_, fun E => lemma_14_36_plus_of_every Cy hev hraw E every⟩
  obtain ⟨E, hW, -⟩ := WireSystemRoute.exists_routeWireSystem_of_finiteRawType Cy hev hraw
  exact ⟨E, hW⟩

end Printed

end SymPlGH.Paper.Section14Record
