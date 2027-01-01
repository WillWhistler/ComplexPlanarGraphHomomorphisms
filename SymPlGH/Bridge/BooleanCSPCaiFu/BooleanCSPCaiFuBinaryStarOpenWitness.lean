module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuStarInternalSum
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness

/-!
# An open CSP witness for a binary star contraction

One original constraint has two boundary variables. Each remaining
physical port is an internal variable with one normalized unary
constraint. The resulting value is the direct binary star sum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

/-- The literal one-original-constraint star witness. The first
source port and the selected tail port are its ordered boundary. -/
noncomputable def caiFuBinaryStarOpenWitness
    {K Port : Type} [Field K] [Fintype Port]
    (L : WeightedLanguage K 2)
    (originalLabel : Fin L.signatureCount)
    (n : ℕ) (hOriginalArity : L.arity originalLabel = n)
    (order : Fin n ≃ Option Port)
    (survivor : Port)
    (unaryLabel : {port : Port // port ≠ survivor} →
      Fin L.signatureCount) :
    OpenCSPWitness L 2 where
  Internal := {port : Port // port ≠ survivor}
  Constraint := Unit ⊕
    {port : Port // port ≠ survivor}
  label
    | .inl _ => originalLabel
    | .inr port => unaryLabel port
  variableAt
    | .inl _ => fun port =>
        match order (Fin.cast hOriginalArity port) with
        | none => Sum.inl 0
        | some tail =>
            if h : tail = survivor then Sum.inl 1
            else Sum.inr ⟨tail, h⟩
    | .inr internal => fun _ => Sum.inr internal

/-- Exact fixed-language labels needed by the binary star gadget.
The selected original label has its published ordered table, and each
closed port has a literal unary label with its required normalized
table. -/
structure CaiFuBinaryStarResources
    {K Port : Type} [Field K]
    (L : WeightedLanguage K 2)
    (n : ℕ) (order : Fin n ≃ Option Port)
    (survivor : Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (weight : Port → K) where
  originalLabel : Fin L.signatureCount
  originalArity : L.arity originalLabel = n
  unaryLabel : {port : Port // port ≠ survivor} →
    Fin L.signatureCount
  unaryArity : ∀ port, L.arity (unaryLabel port) = 1
  originalTable : ∀ bits : Fin n → Fin 2,
    L.signature originalLabel
      (fun port => bits (Fin.cast originalArity port)) =
    original (bits (order.symm none))
      (fun tail => bits (order.symm (some tail)))
  unaryTable : ∀ port :
      {port : Port // port ≠ survivor},
    ∀ state : Fin 2,
      L.signature (unaryLabel port) (fun _ => state) =
        if state = 0 then 1 else weight port.val

/-- The actual finite open witness supplied by the fixed-language
binary-star resource. -/
noncomputable def CaiFuBinaryStarResources.witness
    {K Port : Type} [Field K] [Fintype Port]
    {L : WeightedLanguage K 2}
    {n : ℕ} {order : Fin n ≃ Option Port}
    {survivor : Port}
    {original : Fin 2 → (Port → Fin 2) → K}
    {weight : Port → K}
    (resources : CaiFuBinaryStarResources L n order
      survivor original weight) :
    OpenCSPWitness L 2 :=
  caiFuBinaryStarOpenWitness L resources.originalLabel n
    resources.originalArity order survivor resources.unaryLabel

end SymPlGH.Bridge
