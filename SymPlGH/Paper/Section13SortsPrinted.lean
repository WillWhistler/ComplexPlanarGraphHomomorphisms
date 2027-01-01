module

public import SymPlGH.Paper.Section13SortedFamily

/-!
# Lemma 13.31 (several sorts of labels), as printed

Let `F` be a family of label wires as in Lemma 13.29 (`CodeFamily σ`), the list wire having the
slots `sort`, as many numbers of each wire as it has labels (`full`), with the algebra of numberings
of the family, its diagrams whose legs are label legs (`FamilyDiagrams F`) and a base point (`W`,
`b`). The label set is the disjoint union `Σ s, Fin |L_s|` of the sets of the numbers of the wires.
The sorted diagrams are those of the abstract step "Several sorts of labels" for the diagrams of the
family (`SortedFamily.sortedLegDiagrams`), with the table of a diagram read at the base point.

`lemma_13_sorts_printed`, the three parts of the lemma for the label wires of the family:
(a) the tables of the sorted diagrams form a closed family on the label set;
(b) if the diagrams at each boundary of the list wire and at most `m` label legs of wires of the
family lie on finitely many lines, the members with `m` positions lie on finitely many lines, and for
`m = |L|²` the family has finite type;
(c) if the diagrams at all these boundaries lie on finitely many lines, the sorted diagrams, with
these tables, form a scheme of label tables on the label set, and the family of (a) is its family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.SortsPrinted

open SymPlGH.Evaluation.Frames SymPlGH.Problem.CaiChen SymPlGH.Paper.LabelTables
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
  SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.SortedFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (D : FamilyDiagrams F)
  (W : Wedderburn (famAlg R)) (b : W.B)

/-- **Lemma 13.31 (several sorts of labels), as printed**, for a family of label wires as in
Lemma 13.29 and the disjoint union of the sets of their numbers as label set:
(a) the tables of the sorted diagrams of the family form a closed family on the label set: the
members with `m` positions of the closed family `(sortedLegDiagrams R full D W b).family P κ` are the
tables of the sorted diagrams with `m` positions;
(b) for every `m`, if the diagrams at each boundary of the list wire and at most `m` label legs of
wires of the family lie on finitely many lines, the members with `m` positions lie on finitely many
lines; for `m = |L|²` the family then has finite type;
(c) if the diagrams at all these boundaries lie on finitely many lines, the sorted diagrams, with
these tables, form a scheme of label tables on the label set (`familyScheme`, whose diagrams with `m`
legs are the sorted diagrams with `m` positions and whose tables are theirs), and the family of (a)
is its family. -/
theorem lemma_13_sorts_printed
    (P : SymPlGH.Statement.Presentation (Fintype.card (SortedLabels.LabelSet (F.slotCount sort))))
    (κ : P.K →+* ℂ) :
    (∀ (m : ℕ) (f : (Fin m → Fin (Fintype.card (SortedLabels.LabelSet (F.slotCount sort)))) → P.K),
      f ∈ ((sortedLegDiagrams R full D W b).family P κ).functions m ↔
        ∃ d : (sortedLegDiagrams R full D W b).SortedDiagram m, ∀ a, κ (f a) = d.tableFin a) ∧
    (∀ m : ℕ, (∀ m' ≤ m, ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay P.K '' ((sortedLegDiagrams R full D W b).family P κ).functions m).Finite) ∧
    ((∀ m' ≤ Fintype.card (SortedLabels.LabelSet (F.slotCount sort)) *
        Fintype.card (SortedLabels.LabelSet (F.slotCount sort)),
        ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay P.K '' ((sortedLegDiagrams R full D W b).family P κ).functions
        (Fintype.card (SortedLabels.LabelSet (F.slotCount sort)) *
          Fintype.card (SortedLabels.LabelSet (F.slotCount sort)))).Finite) ∧
    (∀ hfin : ∀ (m : ℕ) (w : Fin m → σ), (projectiveRay ℂ '' D.real (sortWord w)).Finite,
      (∀ m (d : (sortedLegDiagrams R full D W b).SortedDiagram m),
        (familyScheme R full D W b hfin).tableC m d = d.tableFin) ∧
      (familyScheme R full D W b hfin).family P κ = (sortedLegDiagrams R full D W b).family P κ) := by
  obtain ⟨ha, hb, hft, hc⟩ := sorted_family R full D W b P κ
  exact ⟨ha, hb, hft, fun hfin =>
    ⟨fun m d => (sortedLegDiagrams R full D W b).schemeRead_value m d, hc hfin⟩⟩

end SymPlGH.Paper.SortsPrinted
