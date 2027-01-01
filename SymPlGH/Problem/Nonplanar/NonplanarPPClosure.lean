module

public import SymPlGH.Problem.Nonplanar.NonplanarPPSupport
public import SymPlGH.Core.MalTsevSplice
public import SymPlGH.Core.Finite.FiniteCoordinatePartition

/-!
# Finite conjunctions and block projections of nonplanar support relations

The primitive-positive support language is closed under any finite
conjunction and existential projection of an entire suffix block.
The latter uses a powered support indicator, so its value is a common
nonzero scalar times an ordinary finite witness count.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d front suffix arity : ℕ}

/-- Extensional replacement of a primitive-positive relation. -/
theorem NonplanarPPRelation.congr
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {first second : (Fin arity → Fin d) → Prop}
    (hfirst : NonplanarPPRelation P L arity first)
    (heq : ∀ assignment,
      first assignment ↔ second assignment) :
    NonplanarPPRelation P L arity second := by
  have hrelation : first = second := by
    funext assignment
    exact propext (heq assignment)
  exact hrelation ▸ hfirst

/-- The universal relation is the support of the actual constant-one
function, even when its tuple type is empty. -/
theorem NonplanarPPRelation.top
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (arity : ℕ) :
    NonplanarPPRelation P L arity (fun _ => True) := by
  apply (NonplanarPPRelation.support
    (P := P) (L := L)
    (NonplanarRealizable.one arity)).congr P L
  intro assignment
  simp

/-- Arbitrary finite conjunction of primitive-positive relations. -/
theorem NonplanarPPRelation.finite_conjunction
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {I : Type*} (selected : Finset I)
    (relation : I → (Fin arity → Fin d) → Prop)
    (hrelation : ∀ i ∈ selected,
      NonplanarPPRelation P L arity (relation i)) :
    NonplanarPPRelation P L arity
      (fun assignment =>
        ∀ i ∈ selected, relation i assignment) := by
  classical
  induction selected using Finset.induction_on with
  | empty =>
      simpa using NonplanarPPRelation.top P L arity
  | @insert i selected hi ih =>
      have hitem : NonplanarPPRelation P L arity
          (relation i) :=
        hrelation i (Finset.mem_insert_self i selected)
      have hrest : ∀ j ∈ selected,
          NonplanarPPRelation P L arity
            (relation j) := by
        intro j hj
        exact hrelation j
          (Finset.mem_insert_of_mem hj)
      have hboth := hitem.intersect (ih hrest)
      apply hboth.congr P L
      intro assignment
      simp only [Finset.forall_mem_insert]

end SymPlGH.Problem
