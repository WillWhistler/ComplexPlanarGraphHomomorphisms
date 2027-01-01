module

public import SymPlGH.Paper.Section14Table
public import SymPlGH.Paper.Section14RecordAssemblyPartsLedgerEvery
public import SymPlGH.Paper.Section14ClosedDiagramEveryField

/-!
# Lemmas 14.34 and 14.37 at the table of the data of the expansion, with no condition on the field

`lemma14_34` and `lemma14_20And23` are stated at an even datum of finite raw type whose field has a
conjugation and the square roots (`ConjugationRoots`). The print fixes no field: every even datum of
finite raw type is read at its replica of order one at roots, which is even, has finite raw type and
has the conjugation and the roots, and whose instances, obtained from those of the datum by a
polynomial-time program, have the same values.

The table of the two statements is the table of the data of the expansion (`PlusData.F`), which reads the number at
a start on the typed letter at the lift `1`: it is the table `F` of `D⁺` at the tuple with the number at every start
moved by a fixed permutation (`plusF_eq_liftedTable`). The two lemmas at `F` itself are `lemma_14_34_plus_full` and
`lemma_14_37_plus_full`.

* `lemma_14_34_printed_core`: Lemma 14.34 (the table) at the table of the data of the expansion.
* `lemma_14_37_printed_core`: Lemma 14.37 (the entries) at the table of the data of the expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open SymPlGH.Decision.ReplicaDatum

/-- The replica of order one at roots of an even datum of finite raw type is the setting of
Section 14: its instances are those of the datum, by a polynomial-time program, with the same
values. -/
theorem replicaAtRoots_instances {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period) :
    (∀ x, (D.replicaOneConnectedProgram (Cy.rootCoefficients 1)).run x =
      D.replicaOneConnected (Cy.rootCoefficients 1) x) ∧
    ∀ x, value (D.replica 1 (Cy.rootCoefficients 1)) (D.replicaOneConnected (Cy.rootCoefficients 1) x) =
      value D x :=
  ⟨fun _ => rfl, value_replicaOneConnected Cy⟩

/-- **Lemma 14.34 (Table) at the table of the data of the expansion** (`PlusData.F`), with no condition on the
field. At every even datum
of finite raw type, read at its replica of order one at roots (whose instances are those of the
datum by a polynomial-time program, with the same values): with the positions of the run, whose
number is polynomial in the size of the input, the closed diagram has `Z(D) = c₊ ∑_z F(z)` with
`c₊ ≠ 0` the product of the scalars taken out, and the entry `F(z)` vanishes where a label is not
in the wire of its position, where the labels at a leaf are not the values of a bijection, and
where the list of the root is not the identity (`Lemma14_34`, `TableAt`). -/
theorem lemma_14_34_printed_core {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType) :
    type_of% (replicaAtRoots_instances Cy) ∧
    type_of% (lemma14_34 (Cy.replicaAtRoots 1) (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
      (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw) (Cy.replicaAtRoots_conjugationRoots 1)) :=
  ⟨replicaAtRoots_instances Cy, lemma14_34 (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw) (Cy.replicaAtRoots_conjugationRoots 1)⟩

/-- **Lemma 14.37 (Entries) at the table of the data of the expansion** (`PlusData.F`), with no condition on the
field. At every even datum
of finite raw type, read at its replica of order one at roots (whose instances are those of the
datum by a polynomial-time program, with the same values): a polynomial-time program returns, for
every instance and every tuple `z` of labels, "zero" or the exponents of `F(z)` over a fixed finite
set of scalars (`Lemma14_20And23`). -/
theorem lemma_14_37_printed_core {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType) :
    type_of% (replicaAtRoots_instances Cy) ∧
    type_of% (lemma14_20And23 (Cy.replicaAtRoots 1) (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
      (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw) (Cy.replicaAtRoots_conjugationRoots 1)) :=
  ⟨replicaAtRoots_instances Cy, lemma14_20And23 (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw) (Cy.replicaAtRoots_conjugationRoots 1)⟩

end SymPlGH.Paper.PrintedFirstB
