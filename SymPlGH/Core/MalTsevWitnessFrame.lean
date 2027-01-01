module

public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Witness tables supply common-prefix frames

A Dyer–Richerby witness table has one optional tuple for each
coordinate and domain value. When two values admit a common prefix
in the relation, their stored tuples share a prefix. One separate
base witness handles the nullary relation and witnesses nonemptiness.

This module connects that finite-table specification to the semantic
frame theorem. The table constructor and its TM2 encoding remain
separate.
-/

@[expose] public section

namespace SymPlGH.Core

variable {D : Type*} {n : ℕ}

/-- The exact correctness properties required of a witness table.
`base` is needed when `n=0`, where there is no coordinate query. -/
structure MalTsevWitnessTable
    (relation : (Fin n → D) → Prop) where
  query : Fin n → D → Option (Fin n → D)
  sound : ∀ i value tuple,
    query i value = some tuple →
      relation tuple ∧ tuple i = value
  complete : ∀ i tuple,
    relation tuple →
      ∃ witness, query i (tuple i) = some witness
  commonPrefix : ∀ i a b witnessA witnessB,
    query i a = some witnessA →
    query i b = some witnessB →
    (∃ first second,
      relation first ∧ relation second ∧
      first i = a ∧ second i = b ∧
      ∀ j : Fin n, j.val < i.val → first j = second j) →
    ∀ j : Fin n, j.val < i.val →
      witnessA j = witnessB j
  base : Option (Fin n → D)
  base_sound : ∀ tuple, base = some tuple → relation tuple
  base_complete : ∀ tuple, relation tuple →
    ∃ witness, base = some witness

/-- The image of the finite witness table, plus its base witness. -/
def MalTsevWitnessTable.frame
    {relation : (Fin n → D) → Prop}
    (table : MalTsevWitnessTable relation)
    (tuple : Fin n → D) : Prop :=
  table.base = some tuple ∨
    ∃ i value, table.query i value = some tuple

/-- Every correct witness table supplies exactly the common-prefix
frame interface used by the Mal'tsev generation theorem. -/
theorem MalTsevWitnessTable.is_frame
    {relation : (Fin n → D) → Prop}
    (table : MalTsevWitnessTable relation) :
    MalTsevFrame relation table.frame := by
  refine ⟨?_, ?_, ?_⟩
  · intro tuple hframe
    rcases hframe with hbase | ⟨i, value, hquery⟩
    · exact table.base_sound tuple hbase
    · exact (table.sound i value tuple hquery).1
  · intro tuple htuple
    obtain ⟨witness, hwitness⟩ :=
      table.base_complete tuple htuple
    exact ⟨witness, Or.inl hwitness⟩
  · intro i first second hfirst hsecond hprefix
    obtain ⟨witnessFirst, hqueryFirst⟩ :=
      table.complete i first hfirst
    obtain ⟨witnessSecond, hquerySecond⟩ :=
      table.complete i second hsecond
    refine ⟨witnessFirst, witnessSecond,
      Or.inr ⟨i, first i, hqueryFirst⟩,
      Or.inr ⟨i, second i, hquerySecond⟩,
      (table.sound i (first i) witnessFirst hqueryFirst).2,
      (table.sound i (second i) witnessSecond hquerySecond).2, ?_⟩
    exact table.commonPrefix i (first i) (second i)
      witnessFirst witnessSecond hqueryFirst hquerySecond
      ⟨first, second, hfirst, hsecond, rfl, rfl, hprefix⟩

end SymPlGH.Core
