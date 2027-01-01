module

public import SymPlGH.Paper.Section14CompositeFull
public import SymPlGH.Paper.Section14RunsArcsEveryField

/-!
# Lemma 14.43 (the composite) with no condition on the field

As for Lemmas 14.39 and 14.40 (`lemma14_39_everyField`, `lemma14_40_everyField`), the run of Lemma 14.23 at a datum
with no condition on its field is the run at the replica of order one at roots (`lemma14_17_everyField`), read on the
instances of the datum; the replica has a conjugation compatible with the complex embedding and the square roots.
There Lemma 14.43 holds at the labelled diagram `D⁺` of every outcome (`lemma_14_43_full`).

* `lemma_14_43_everyField`: **Lemma 14.43** along the run of `lemma14_17_everyField`, at every even datum of finite raw
  type, for every entrance and wire system of the replica.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.ReplicaDatum

/-- **Lemma 14.43 (Step 5: the composite) at every even datum of finite raw type, with no condition on the field**,
along the run of Lemma 14.23 (the run at the replica of order one at roots, read on the instances `x` of the datum):
there are bounds `D`, `B`, which depend on the datum only, such that at every instance whose run has an outcome the
closed record of the outcome (the labelled diagram `D⁺`) is a record of the run with the one face of its root, and the
content of its root has a disc `Δ` of the family with the properties of Lemma 14.43, every fixed scalar being taken out
once: every part of `D⁺` lies in a disc of the family; the discs are nested or disjoint, and polynomially many; the
term of the root is `D⁺`, written as a composite of its local tensors, bends and crossings; in the renumbering tree of
this composite the term of every disc has one edge, and where an edge is led through an auxiliary wire, the wire is
(a) a wire of the port of a disc, or a leg of `Λ` in the front, in a construction (C1), and the edge is that of a disc
that stands after it, or (b) the factor `X` of a construction (C2), and the edge is that of the disc it wraps; the
edge of the term of a disc reaches the disc through its port. -/
theorem lemma_14_43_everyField {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType)
    (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1)) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let H := partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      ∃ Dn Bn, ∀ (x : Input D) r root, (H.concrete.pieces.run (lift x)).outcome = some (r, root) →
        r ∈ (recordRun (D.replica 1 (Cy.rootCoefficients 1)) (concreteEntrance E.X (Cy.replicaAtRoots 1))
          selectMove H.concrete.ops (lift x)).records ∧
        r.faces = [([], [], root)] ∧
        ∃ Δ, Record.discAt (concreteCat E.X)
              (fun _ _ _ a => CExpr.read ((plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).X.letterOf a))
              (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) r root = some Δ ∧
            Record.CompositeLemma (concreteCat E.X) (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod)
              H.concrete.pieces.scalars r root Dn Bn Δ := by
  let _ := E.nonempty
  intro W
  obtain ⟨Dn, Bn, h⟩ := lemma_14_43_full (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
    (Cy.replicaAtRoots_conjugationRoots 1) E W
  exact ⟨Dn, Bn, fun x r root hx => h _ r root hx⟩

/-- **Lemma 14.43 (Step 5: the composite).** The printed statement: `lemma_14_43_everyField`. -/
alias Section14ConcreteParts.compositeLemma := lemma_14_43_everyField

end SymPlGH.Paper.Section14Composite
