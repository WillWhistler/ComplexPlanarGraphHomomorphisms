module

public import SymPlGH.Problem.CSPPortwiseUnaryRewrite
public import SymPlGH.Problem.Nonplanar.NonplanarMixedOpenCSPSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76RawCompiler
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawHost

/-!
# Cai–Fu four-probe leaves on a mixed CSP source

Ordinary rows of a mixed `F ∪ {h}` instance keep their original
tables. Each exceptional ternary row is replaced by `f` and receives
three ordered unary leaves. This module gives the exact value law at
the finite weighted-instance level, including repeated variables.
The encoded planar leaf printer is a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped BigOperators

variable {K : Type} [Field K]
  (L : WeightedLanguage K 2)
  (I : MixedTableCSP L 3)

/-- The mixed original-plus-exceptional source as one ordinary
weighted CSP, with exactly the value of `MixedTableCSP.value`. -/
noncomputable def caiFuMixedExceptionalWeightedInstance
    (exceptional : (Fin 3 → Fin 2) → K) :
    WeightedInstance K 2 where
  Variable := I.Variable
  Constraint := I.Ordinary ⊕ I.Exceptional
  variableFintype := I.variableFintype
  variableDecidableEq := I.variableDecidableEq
  constraintFintype := inferInstance
  arity
    | .inl ordinary => L.arity (I.ordinaryLabel ordinary)
    | .inr _ => 3
  signature
    | .inl ordinary => L.signature (I.ordinaryLabel ordinary)
    | .inr _ => exceptional
  variableAt
    | .inl ordinary => I.ordinaryVariableAt ordinary
    | .inr selected => I.exceptionalVariableAt selected

/-- Precisely the exceptional rows receive four-probe unary leaves. -/
def caiFuMixedExceptionalSelected
    (exceptional : (Fin 3 → Fin 2) → K) :
    (caiFuMixedExceptionalWeightedInstance L I exceptional).Constraint →
      Prop
  | .inl _ => False
  | .inr _ => True

/-- The predicate `caiFuMixedExceptionalSelected L I exceptional` is decidable. -/
instance caiFuMixedExceptionalSelected_decidable
    (exceptional : (Fin 3 → Fin 2) → K) :
    DecidablePred (caiFuMixedExceptionalSelected L I exceptional) := by
  intro c
  cases c with
  | inl _ => exact isFalse (by intro h; exact h)
  | inr _ => exact isTrue trivial

end SymPlGH.Bridge
