module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPSubstitution

/-!
# Selected open-CSP substitution in a mixed fixed language

Ordinary source constraints retain their named original-language
tables and ordered scopes. Each exceptional constraint receives one
disjoint copy of a fixed open witness. This semantic identity is the
mixed-language analogue of `FixedTableCSP.partitionFunction_substitute`.
It includes repeated variables and isolated source variables.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators

/-- A finite CSP with original-language rows and one distinguished
table of fixed arity. -/
structure MixedTableCSP {F : Type*} {d : ℕ}
    (L : WeightedLanguage F d) (arity : ℕ) where
  Variable : Type
  Ordinary : Type
  Exceptional : Type
  [variableFintype : Fintype Variable]
  [variableDecidableEq : DecidableEq Variable]
  [ordinaryFintype : Fintype Ordinary]
  [exceptionalFintype : Fintype Exceptional]
  ordinaryLabel : Ordinary → Fin L.signatureCount
  ordinaryVariableAt : (c : Ordinary) →
    Fin (L.arity (ordinaryLabel c)) → Variable
  exceptionalVariableAt : Exceptional → Fin arity → Variable

attribute [instance] MixedTableCSP.variableFintype
  MixedTableCSP.variableDecidableEq
  MixedTableCSP.ordinaryFintype
  MixedTableCSP.exceptionalFintype

/-- The original mixed partition function for a chosen exceptional
ordered table. -/
noncomputable def MixedTableCSP.value
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : MixedTableCSP L arity)
    (table : (Fin arity → Fin d) → F) : F :=
  ∑ assignment : I.Variable → Fin d,
    (∏ c : I.Ordinary,
      L.signature (I.ordinaryLabel c)
        (assignment ∘ I.ordinaryVariableAt c)) *
    (∏ c : I.Exceptional,
      table (assignment ∘ I.exceptionalVariableAt c))

/-- Replace just the exceptional rows by disjoint copies of a fixed
open witness, retaining the ordinary original-language rows. -/
noncomputable def MixedTableCSP.substitute
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : MixedTableCSP L arity)
    (W : OpenCSPWitness L arity) :
    CSP.WeightedInstance F d where
  Variable := I.Variable ⊕ (I.Exceptional × W.Internal)
  Constraint := I.Ordinary ⊕ (I.Exceptional × W.Constraint)
  arity
    | .inl c => L.arity (I.ordinaryLabel c)
    | .inr pair => L.arity (W.label pair.2)
  signature
    | .inl c => L.signature (I.ordinaryLabel c)
    | .inr pair => L.signature (W.label pair.2)
  variableAt
    | .inl c => fun port =>
        Sum.inl (I.ordinaryVariableAt c port)
    | .inr pair => fun port =>
        match W.variableAt pair.2 port with
        | .inl boundary =>
            Sum.inl (I.exceptionalVariableAt pair.1 boundary)
        | .inr internal => Sum.inr (pair.1, internal)

/-- Assignments split into source variables and one internal
assignment for every exceptional occurrence. -/
def MixedTableCSP.substitutionAssignmentEquiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : MixedTableCSP L arity)
    (W : OpenCSPWitness L arity) :
    ((I.Variable ⊕ (I.Exceptional × W.Internal)) → Fin d) ≃
      (I.Variable → Fin d) ×
        (I.Exceptional → W.Internal → Fin d) where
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

/-- At a complete substituted colouring, ordinary rows retain their
original weights and each exceptional occurrence contributes one open
witness weight. -/
theorem MixedTableCSP.assignmentWeight_substitute
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : MixedTableCSP L arity)
    (W : OpenCSPWitness L arity)
    (assignment : I.Variable ⊕
      (I.Exceptional × W.Internal) → Fin d) :
    (I.substitute W).assignmentWeight assignment =
      (∏ c : I.Ordinary,
        L.signature (I.ordinaryLabel c)
          (fun port => assignment
            (Sum.inl (I.ordinaryVariableAt c port)))) *
      (∏ c : I.Exceptional,
        W.weight
          (fun port => assignment
            (Sum.inl (I.exceptionalVariableAt c port)))
          (fun internal => assignment
            (Sum.inr (c, internal)))) := by
  classical
  unfold CSP.WeightedInstance.assignmentWeight
    CSP.WeightedInstance.localAssignment
  change (∏ c : I.Ordinary ⊕ (I.Exceptional × W.Constraint),
    (I.substitute W).signature c
      (fun port => assignment ((I.substitute W).variableAt c port))) = _
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  unfold OpenCSPWitness.weight
  apply Finset.prod_congr rfl
  intro wc _
  congr 1
  funext port
  cases h : W.variableAt wc port <;>
    simp [MixedTableCSP.substitute, h]

/-- Selective substitution preserves the mixed partition value with
the exceptional table replaced by the open witness's boundary table. -/
theorem MixedTableCSP.partitionFunction_substitute
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (I : MixedTableCSP L arity)
    (W : OpenCSPWitness L arity) :
    (I.substitute W).partitionFunction = I.value W.value := by
  classical
  calc
    (I.substitute W).partitionFunction =
        ∑ pair : (I.Variable → Fin d) ×
            (I.Exceptional → W.Internal → Fin d),
          (∏ c : I.Ordinary,
            L.signature (I.ordinaryLabel c)
              (pair.1 ∘ I.ordinaryVariableAt c)) *
          (∏ c : I.Exceptional,
            W.weight (pair.1 ∘ I.exceptionalVariableAt c)
              (pair.2 c)) := by
      unfold CSP.WeightedInstance.partitionFunction
      refine Finset.sum_equiv (I.substitutionAssignmentEquiv W)
        (by intro; simp) ?_
      intro assignment _
      rw [I.assignmentWeight_substitute W assignment]
      rfl
    _ = ∑ outer : I.Variable → Fin d,
          (∏ c : I.Ordinary,
            L.signature (I.ordinaryLabel c)
              (outer ∘ I.ordinaryVariableAt c)) *
          (∏ c : I.Exceptional,
            W.value (outer ∘ I.exceptionalVariableAt c)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro outer _
      dsimp only [Prod.fst, Prod.snd]
      rw [← Finset.mul_sum]
      congr 1
      simp only [OpenCSPWitness.value]
      rw [Fintype.prod_sum]
    _ = I.value W.value := rfl

end SymPlGH.Problem
