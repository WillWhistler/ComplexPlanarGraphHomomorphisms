module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSP
public import SymPlGH.Problem.CSP

/-!
# Substitution of an open CSP witness into a fixed-table instance

Each source constraint receives its own copy of the witness's internal
variables. All copies share the source variables only through their
ordered boundary scopes. This construction is independent of a numeric
encoding or a running-time claim.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators

/-- A finite CSP instance in which every constraint has one fixed arity
and one fixed value table. -/
structure FixedTableCSP (d arity : ℕ) where
  Variable : Type
  Constraint : Type
  [variableFintype : Fintype Variable]
  [variableDecidableEq : DecidableEq Variable]
  [constraintFintype : Fintype Constraint]
  variableAt : Constraint → Fin arity → Variable

attribute [instance] FixedTableCSP.variableFintype
  FixedTableCSP.variableDecidableEq
  FixedTableCSP.constraintFintype

/-- The partition function of a fixed-table CSP instance. -/
noncomputable def FixedTableCSP.value
    {F : Type*} [Field F] {d arity : ℕ}
    (I : FixedTableCSP d arity)
    (table : (Fin arity → Fin d) → F) : F :=
  ∑ assignment : I.Variable → Fin d,
    ∏ c : I.Constraint,
      table (assignment ∘ I.variableAt c)

/-- Replace every occurrence of the fixed source table by one disjoint
copy of its original-language open CSP witness. -/
noncomputable def FixedTableCSP.substitute
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : FixedTableCSP d arity)
    (W : OpenCSPWitness L arity) :
    CSP.WeightedInstance F d where
  Variable := I.Variable ⊕ (I.Constraint × W.Internal)
  Constraint := I.Constraint × W.Constraint
  arity c := L.arity (W.label c.2)
  signature c := L.signature (W.label c.2)
  variableAt c port :=
    match W.variableAt c.2 port with
    | .inl boundary => Sum.inl (I.variableAt c.1 boundary)
    | .inr internal => Sum.inr (c.1, internal)

/-- Split an assignment to substituted variables into the original
assignment and one internal assignment for each source constraint. -/
def FixedTableCSP.substitutionAssignmentEquiv
    {d arity : ℕ} (I : FixedTableCSP d arity)
    {F : Type*} [Field F] {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity) :
    ((I.substitute W).Variable → Fin d) ≃
      (I.Variable → Fin d) ×
        (I.Constraint → W.Internal → Fin d) where
  toFun assignment :=
    (assignment ∘ Sum.inl,
      fun c internal => assignment (Sum.inr (c, internal)))
  invFun pair :=
    Sum.elim pair.1 (fun ci => pair.2 ci.1 ci.2)
  left_inv assignment := by
    funext i
    cases i with
    | inl i => rfl
    | inr ci => cases ci; rfl
  right_inv pair := by
    cases pair
    rfl

/-- The substituted assignment product is the product of the open
witness weights at the source constraint scopes. -/
theorem FixedTableCSP.assignmentWeight_substitute
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : FixedTableCSP d arity)
    (W : OpenCSPWitness L arity)
    (assignment : I.Variable ⊕ (I.Constraint × W.Internal) → Fin d) :
    (I.substitute W).assignmentWeight assignment =
      ∏ c : I.Constraint,
        W.weight (fun port =>
            assignment (Sum.inl (I.variableAt c port)))
          (fun internal => assignment (Sum.inr (c, internal))) := by
  classical
  unfold CSP.WeightedInstance.assignmentWeight
    CSP.WeightedInstance.localAssignment
  dsimp only [FixedTableCSP.substitute]
  let term : I.Constraint × W.Constraint → F := fun c =>
    L.signature (W.label c.2) (fun port =>
      assignment (match W.variableAt c.2 port with
        | .inl boundary => Sum.inl (I.variableAt c.1 boundary)
        | .inr internal => Sum.inr (c.1, internal)))
  have hnormalize :
      (∏ c : (I.substitute W).Constraint, term c) =
        ∏ c : I.Constraint × W.Constraint, term c := by
    refine Finset.prod_equiv (Equiv.refl _) ?_ ?_
    · intro c
      simp
    · intro c _
      rfl
  refine hnormalize.trans ?_
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro c _
  unfold OpenCSPWitness.weight
  apply Finset.prod_congr rfl
  intro wc _
  dsimp only [term]
  congr 1
  funext port
  cases h : W.variableAt wc port <;>
    simp

/-- Substitution preserves the exact partition function, including
repeated source variables and isolated source variables. -/
theorem FixedTableCSP.partitionFunction_substitute
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : FixedTableCSP d arity)
    (W : OpenCSPWitness L arity) :
    (I.substitute W).partitionFunction = I.value W.value := by
  classical
  calc
    (I.substitute W).partitionFunction =
        ∑ pair : (I.Variable → Fin d) ×
            (I.Constraint → W.Internal → Fin d),
          ∏ c : I.Constraint,
            W.weight (fun port => pair.1 (I.variableAt c port))
              (pair.2 c) := by
      unfold CSP.WeightedInstance.partitionFunction
      refine Finset.sum_equiv (I.substitutionAssignmentEquiv W)
        (by intro; simp) ?_
      intro assignment _
      rw [I.assignmentWeight_substitute W assignment]
      rfl
    _ = ∑ outer : I.Variable → Fin d,
          ∑ internals : I.Constraint → W.Internal → Fin d,
            ∏ c : I.Constraint,
              W.weight (fun port => outer (I.variableAt c port))
                (internals c) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ outer : I.Variable → Fin d,
          ∏ c : I.Constraint,
            W.value (fun port => outer (I.variableAt c port)) := by
      apply Finset.sum_congr rfl
      intro outer _
      simp only [OpenCSPWitness.value]
      rw [Fintype.prod_sum]
    _ = I.value W.value := by
      rfl

/-- Expanded product formula for the native substituted CSP. -/
theorem FixedTableCSP.substitute_partitionFunction_formula
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : FixedTableCSP d arity)
    (W : OpenCSPWitness L arity) :
    (I.substitute W).partitionFunction =
      ∑ assignment : I.Variable ⊕
          (I.Constraint × W.Internal) → Fin d,
        ∏ pair : I.Constraint × W.Constraint,
          L.signature (W.label pair.2)
            (fun port => assignment
              (Sum.elim
                (fun boundary =>
                  Sum.inl (I.variableAt pair.1 boundary))
                (fun internal => Sum.inr (pair.1, internal))
                (W.variableAt pair.2 port))) := by
  classical
  unfold CSP.WeightedInstance.partitionFunction
    CSP.WeightedInstance.assignmentWeight
    CSP.WeightedInstance.localAssignment
  dsimp only [FixedTableCSP.substitute]
  refine Finset.sum_equiv (Equiv.refl _)
    (by intro i; constructor <;> intro _ <;> exact Finset.mem_univ _) ?_
  intro assignment _
  refine Finset.prod_equiv (Equiv.refl _)
    (by intro i; constructor <;> intro _ <;> exact Finset.mem_univ _) ?_
  intro pair _
  simp only [Equiv.refl_apply]
  congr 1
  funext port
  cases W.variableAt pair.2 port <;> rfl

end SymPlGH.Problem
