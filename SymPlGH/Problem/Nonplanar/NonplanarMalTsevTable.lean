module

public import SymPlGH.Problem.CaiChen.CaiChenEqualityFreeSupportRealization
public import SymPlGH.Core.MalTsevTableCoordinates

/-!
# The primitive-positive table of polymorphisms for a finite language

For a finite selection of actual support relations, each obligation
to preserve one relation on three tuples is a reindexed atomic
constraint on the entries of a ternary operation table. Their finite
conjunction is therefore primitive-positive. Its satisfying tables
are exactly the polymorphisms of the selected relations.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d : ℕ}

/-- One triple of tuples from an actual support relation. -/
abbrev ActualTripleObligation
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) :=
  Σ entry : ActualSupportIndex P L,
    (Fin entry.arity → Fin d) ×
      (Fin entry.arity → Fin d) ×
        (Fin entry.arity → Fin d)

/-- All triples of tuples in each selected support relation. -/
noncomputable def selectedActualTripleObligations
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (selected : Finset (ActualSupportIndex P L)) :
    Finset (ActualTripleObligation P L) :=
  selected.biUnion (fun entry =>
    (Finset.univ.filter
      (fun triple :
        (Fin entry.arity → Fin d) ×
          (Fin entry.arity → Fin d) ×
            (Fin entry.arity → Fin d) =>
        entry.relation triple.1 ∧
        entry.relation triple.2.1 ∧
        entry.relation triple.2.2)).image
      (fun triple => ⟨entry, triple⟩))

/-- A table satisfies one obligation if its coordinatewise output
tuple belongs to the selected relation. -/
def ActualTripleObligationConstraint
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (obligation : ActualTripleObligation P L)
    (table : Fin (operationTableArity d) → Fin d) : Prop :=
  obligation.1.relation
    (fun i => table
      (operationTripleEquiv d
        (obligation.2.1 i,
          obligation.2.2.1 i,
          obligation.2.2.2 i)))

/-- A table of an operation preserving every selected actual support
relation. -/
def SelectedOperationTableRelation
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (selected : Finset (ActualSupportIndex P L))
    (table : Fin (operationTableArity d) → Fin d) : Prop :=
  ∀ obligation ∈
      selectedActualTripleObligations P L selected,
    ActualTripleObligationConstraint P L obligation table

/-- Every single preservation obligation is a reindexed actual
support relation on the operation-table variables. -/
theorem actualTripleObligationConstraint_pp
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (obligation : ActualTripleObligation P L) :
    NonplanarPPRelation P L (operationTableArity d)
      (ActualTripleObligationConstraint P L obligation) := by
  let index : Fin obligation.1.arity →
      Fin (operationTableArity d) :=
    fun i => operationTripleEquiv d
      (obligation.2.1 i,
        obligation.2.2.1 i,
        obligation.2.2.2 i)
  have hbase : NonplanarPPRelation P L obligation.1.arity
      obligation.1.relation :=
    NonplanarPPRelation.support obligation.1.actual
  exact hbase.reindex index

/-- The entire preservation-table relation is primitive-positive. -/
theorem selectedOperationTableRelation_pp
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (selected : Finset (ActualSupportIndex P L)) :
    NonplanarPPRelation P L (operationTableArity d)
      (SelectedOperationTableRelation P L selected) := by
  exact NonplanarPPRelation.finite_conjunction
    P L (selectedActualTripleObligations P L selected)
      (ActualTripleObligationConstraint P L)
      (fun obligation _ =>
        actualTripleObligationConstraint_pp P L obligation)

/-- The finite table relation expresses exactly the polymorphism
condition for every selected actual support relation. -/
theorem selectedOperationTableRelation_iff_preserves
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (selected : Finset (ActualSupportIndex P L))
    (operation : Fin d → Fin d → Fin d → Fin d) :
    SelectedOperationTableRelation P L selected
        (operationTable d operation) ↔
      ∀ entry ∈ selected,
        PreservesRelation operation entry.relation := by
  classical
  constructor
  · intro htable entry hentry first second third
      hfirst hsecond hthird
    let triple := (first, second, third)
    let obligation : ActualTripleObligation P L :=
      ⟨entry, triple⟩
    have hmember : obligation ∈
        selectedActualTripleObligations P L selected := by
      apply Finset.mem_biUnion.mpr
      refine ⟨entry, hentry, ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨triple, ?_, rfl⟩
      simp [triple, hfirst, hsecond, hthird]
    have h := htable obligation hmember
    simpa [ActualTripleObligationConstraint,
      obligation, triple, operationTable] using h
  · intro hpres obligation hmember
    obtain ⟨entry, hentry, himage⟩ :=
      Finset.mem_biUnion.mp hmember
    obtain ⟨triple, hvalid, heq⟩ :=
      Finset.mem_image.mp himage
    have hmembers :
        entry.relation triple.1 ∧
        entry.relation triple.2.1 ∧
        entry.relation triple.2.2 :=
      (Finset.mem_filter.mp hvalid).2
    subst obligation
    have h := hpres entry hentry
      triple.1 triple.2.1 triple.2.2
      hmembers.1 hmembers.2.1 hmembers.2.2
    simpa [ActualTripleObligationConstraint,
      operationTable] using h

/-- Every finite selection of actual support relations has one common
Mal'tsev polymorphism when all actual generated supports are strongly
rectangular. The table of preservation obligations is
primitive-positive; rectangularity of its two Mal'tsev coordinate
blocks supplies the fourth corner. -/
theorem finiteActualSupports_commonMalTsev_of_actualStrong
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hstrong : ∀ (n : ℕ)
        (f : (Fin n → Fin d) → P.K),
      NonplanarRealizable L n f →
        IsStronglyRectangular
          (fun assignment => f assignment ≠ 0))
    (selected : Finset (ActualSupportIndex P L)) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ entry ∈ selected,
        PreservesRelation operation entry.relation := by
  classical
  let tableRelation :=
    SelectedOperationTableRelation P L selected
  let partition := malTsevTablePartition d
  let preservesTable (operation : Fin d → Fin d → Fin d → Fin d) :
      Prop := tableRelation (operationTable d operation)
  have htablePP : NonplanarPPRelation P L
      (operationTableArity d) tableRelation :=
    selectedOperationTableRelation_pp P L selected
  have hrectTable :=
    htablePP.rectangular_blockRestrictions_of_actualStrong
      P L hstrong partition
  have hrectOperation : IsRectangularBinary
      (fun left right =>
        ∃ operation, preservesTable operation ∧
          malTsevLeftBlock d operation = left ∧
          malTsevRightBlock d operation = right) := by
    have toTable {left right} :
        (∃ operation, preservesTable operation ∧
          malTsevLeftBlock d operation = left ∧
          malTsevRightBlock d operation = right) →
        (∃ table, tableRelation table ∧
          partition.leftValues table = left ∧
          partition.rightValues table = right) := by
      rintro ⟨operation, htable, hleft, hright⟩
      exact ⟨operationTable d operation, htable,
        hleft, hright⟩
    have fromTable {left right} :
        (∃ table, tableRelation table ∧
          partition.leftValues table = left ∧
          partition.rightValues table = right) →
        (∃ operation, preservesTable operation ∧
          malTsevLeftBlock d operation = left ∧
          malTsevRightBlock d operation = right) := by
      rintro ⟨table, htable, hleft, hright⟩
      refine ⟨operationFromTable d table, ?_, ?_, ?_⟩
      · simpa [preservesTable, tableRelation] using htable
      · simpa [malTsevLeftBlock, partition] using hleft
      · simpa [malTsevRightBlock, partition] using hright
    intro a b c e hac hbc hbe
    exact fromTable (hrectTable a b c e
      (toTable hac) (toTable hbc) (toTable hbe))
  have hfirst : preservesTable
      (firstProjection (D := Fin d)) := by
    apply (selectedOperationTableRelation_iff_preserves
      P L selected _).2
    intro entry _ first second third hfirst _ _
    exact hfirst
  have hsecond : preservesTable
      (secondProjection (D := Fin d)) := by
    apply (selectedOperationTableRelation_iff_preserves
      P L selected _).2
    intro entry _ first second third _ hsecond _
    exact hsecond
  have hthird : preservesTable
      (thirdProjection (D := Fin d)) := by
    apply (selectedOperationTableRelation_iff_preserves
      P L selected _).2
    intro entry _ first second third _ _ hthird
    exact hthird
  obtain ⟨operation, htable, hmal⟩ :=
    exists_malTsev_in_of_rectangular_blocks
      preservesTable (malTsevLeftBlock d)
      (malTsevRightBlock d)
      (malTsevLeftBlock_first_eq_second d)
      (malTsevRightBlock_second_eq_third d)
      (malTsevLeftBlock_detect d)
      (malTsevRightBlock_detect d)
      hfirst hsecond hthird hrectOperation
  refine ⟨operation, hmal, ?_⟩
  exact (selectedOperationTableRelation_iff_preserves
    P L selected operation).1 htable

/-- One fixed Mal'tsev operation preserves the supports of all
actual functions and their primitive-positive closure whenever all
actual generated supports are strongly rectangular. -/
theorem NonplanarRealizable.commonMalTsev_for_pp_of_actualStrong
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hstrong : ∀ (n : ℕ)
        (f : (Fin n → Fin d) → P.K),
      NonplanarRealizable L n f →
        IsStronglyRectangular
          (fun assignment => f assignment ≠ 0)) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
        NonplanarPPRelation P L n relation →
          PreservesRelation operation relation := by
  apply commonMalTsev_for_nonplanarPP P L
  intro selected
  exact finiteActualSupports_commonMalTsev_of_actualStrong
    P L hstrong selected

/-- One fixed Mal'tsev operation preserves the supports of all actual
functions and every relation in their primitive-positive closure.
The operation depends on the fixed nonplanar language, not on an
instance or a finite sublanguage. -/
theorem NonplanarRealizable.commonMalTsev_for_pp
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d)) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
        NonplanarPPRelation P L n relation →
          PreservesRelation operation relation := by
  exact NonplanarRealizable.commonMalTsev_for_pp_of_actualStrong
    P L (fun n f hf =>
      hf.support_stronglyRectangular P L hfinite)

end SymPlGH.Problem
