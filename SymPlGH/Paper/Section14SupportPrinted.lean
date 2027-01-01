module

public import SymPlGH.Paper.Section14SupportPrintedPlus
public import SymPlGH.Paper.Section14PlusTableRootSupport

/-!
# Lemma 14.36 (Support) as printed

* `plusSupportEvery`: the support witness of the table `F` of the expansion `D⁺` at every entrance, every wire system
  and the clauses of Section 14 there (`plusTable_14_36_rootData`).
* `lemma_14_36_printed`: **Lemma 14.36 (Support)**: at every even datum of finite raw type, read at its replica of
  order one at roots, the replica has an entrance with a wire system, and at every entrance and wire system a witness
  set of the support of the table `F` of Lemma 14.34 (the table of the expansion `D⁺` of the closed record) of every
  instance is computed in polynomial time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **The support witness of the table of `D⁺` at every entrance.** -/
theorem plusSupportEvery : PlusSupportEvery := by
  intro q _ period phasePeriod P₀ R₀ D L T DL DR C X _ _ period' Cp W H Cp₀ finite hcoupon hb
  have := hb
  exact plusTable_14_36_rootData (X := X) (H := H) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon)

open SymPlGH.Decision.ReplicaDatum in
/-- **Lemma 14.36 (Support)** (`lemm:14.Support`), as printed, with no condition on the field. At every even datum
of finite raw type, read at its replica of order one at roots (whose instances are those of the datum by a
polynomial-time program, with the same values), along the run of Lemma 14.17: the replica has an entrance with a wire
system, and at every entrance and wire system a polynomial-time program computes, for every instance `x` whose run
ends at a closed record, a witness set of the support of the table `F` of Lemma 14.34, the table of the expansion `D⁺`
of the record. -/
theorem lemma_14_36_printed {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
    (hraw : Cy.HasFiniteRawType) :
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
                (witness.run x) :=
  lemma_14_36_plus_of_every_entrances Cy hev hraw plusSupportEvery

end SymPlGH.Paper.Section14Record
