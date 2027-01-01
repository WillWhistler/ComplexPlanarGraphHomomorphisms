module

public import SymPlGH.Paper.Section14ClosedDiagramEveryField
public import SymPlGH.Paper.Section14RibbonEndsLegs

/-!
# Lemma 14.40 (runs are arcs, and a node is one ribbon) with no condition on the field

The run of Lemma 14.23 at a datum with no condition on its field is the run at the replica of order one at roots
(`lemma14_17_everyField`), read on the instances of the datum. There the clauses (RB1)–(RB3) of Lemma 14.40 hold at
the closed diagram `D⁺` of every outcome (`lemma14_40_concrete`, `lemma14_40_RB2_concrete`).

* `lemma14_40_everyField`: **Lemma 14.40** along the run of `lemma14_17_everyField`, at every even datum of finite raw
  type, for every entrance and wire system of the replica.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.ReplicaDatum

/-- **Lemma 14.40 at every even datum of finite raw type, with no condition on the field**, along the run of Lemma
14.23 (the run at the replica of order one at roots, read on the instances `x` of the datum): every record of the run
keeps the runs of its diagram; at the closed diagram `D⁺` of every outcome, (RB1) every run is an arc with its two
ends at legs of local tensors, and the runs and the local tensors are polynomially many in `|G|`; (RB3) the ribbon of
every node of the program is one chain of adjacent occurrences (the two sides of a crossing, the two legs of a bend
or the two ends of a band) through every occurrence; and (RB2) wherever the wires of a node leave its ribbon they end
at legs of local tensors, all at a leaf of the program, while at a concatenation or a dual the parts of the ends
that belong to the children lie on the ribbons of the children. -/
theorem lemma14_40_everyField {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
    (hraw : Cy.HasFiniteRawType)
    (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1)) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      (∀ x : Input D, ∀ r ∈ (S.pieces.run (lift x)).records, PlusRunInvW S.pieces.cat S.pieces.K r) ∧
      (∃ c, ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
        S.pieces.plusData.runs (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2 +
          S.pieces.plusData.leaves (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2 *
            S.pieces.plusData.numbers ≤ c * (gsize D x + 1) ^ 5) ∧
      ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
        (Record.RunsArcs S.pieces.cat S.pieces.K r ∧ Record.RibbonsChain S.pieces.cat S.pieces.K r ∧
          Record.Ribbons S.pieces.cat S.pieces.K r ∧ Record.LeafWires S.pieces.cat S.pieces.K r ∧
          Record.LegWiresC S.pieces.cat S.pieces.K r) ∧
        (∀ q < r.program.length, 0 < Record.flen (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
            (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) →
          ((∃ B, OccAt (Record.tws (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r)
              (Record.plusTagged (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r).2
              (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) B) ↔
            (Record.chainEnds (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r q).isSome) ∧
          ∀ Ch, Record.chainOfF (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
              (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) = some Ch →
            Record.ChainSpec (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r
              (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) Ch) ∧
        Record.RibbonRB2 (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r := by
  let _ := E.nonempty
  intro W
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (Cy.rootCoefficients 1) hev
  have hraw' := Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw
  have hroots' := Cy.replicaAtRoots_conjugationRoots 1
  obtain ⟨h1, ⟨c, hc⟩, h3⟩ := lemma14_40_concrete (Cy.replicaAtRoots 1) hev' hraw' hroots' E W
  have hRB2 := lemma14_40_RB2_concrete (Cy.replicaAtRoots 1) hev' hraw' hroots' E W
  let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
  exact ⟨fun x => h1 (lift x), ⟨c, fun x r root h => hc (lift x) r root h⟩,
    fun x r root h => ⟨(h3 (lift x) r root h).1, (h3 (lift x) r root h).2, hRB2 (lift x) r root h⟩⟩

end SymPlGH.Paper.Section14Record
