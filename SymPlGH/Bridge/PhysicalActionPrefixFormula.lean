module

public import SymPlGH.Bridge.PhysicalActionArbitraryRowSemantics
public import SymPlGH.Bridge.PositiveWordActionMatrixFormula

/-!
# Field-level formula for every physical action prefix

These equalities do not use the conditional threaded-list `Program`.
They describe the exact `foldl` semantics for every physical initial
row, including a malformed row length. A nonempty prefix first
normalizes that row through the certified action, after which the
remaining letters act on a canonical feature vector. This is the
input-specific formula needed to establish the generic prefix-bit
bound required by the threaded-list host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every canonical starting row remains canonical as physical
generator actions are folded in reverse word order. -/
theorem physicalActionFoldl_canonical
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ)
    (seed : BoundedMonomialExponent (X × X) n → P.K)
    (word : List A) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    (word.reverse.foldl
      (fun state a =>
        (physicalPositiveWordActionStepProgram P aEncoding
          generators).run (state, a))
      (n, order.map seed)) =
        (n, order.map (positiveWordVector seed
          (canonicalPrintedActionTable P generators n).action word)) := by
  intro order
  induction word with
  | nil => rfl
  | cons a rest ih =>
      rw [List.reverse_cons, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih]
      exact physicalPositiveWordActionStepProgram_run_semantic
        P aEncoding generators a n
        (positiveWordVector seed
          (canonicalPrintedActionTable P generators n).action rest)

/-- Every nonempty physical prefix has the matrix-word semantics of
the remaining letters acting on the first certified action of the
decoded arbitrary initial row. In particular, it has canonical
feature-row length. -/
theorem physicalActionFoldl_arbitrary_cons
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ)
    [BEq (BoundedMonomialExponent (X × X) n)]
    [LawfulBEq (BoundedMonomialExponent (X × X) n)]
    (raw : List P.K) (a : A) (rest : List A) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    let decoded := decodePhysicalFeatureRow order raw
    ((a :: rest).foldl
      (fun state letter =>
        (physicalPositiveWordActionStepProgram P aEncoding
          generators).run (state, letter))
      (n, raw)) =
        (n, order.map
          (positiveWordVector
            ((canonicalPrintedActionTable P generators n).action a
              decoded)
            (canonicalPrintedActionTable P generators n).action
            rest.reverse)) := by
  intro order decoded
  rw [List.foldl_cons,
    physicalPositiveWordActionStepProgram_run_arbitrary]
  have hrest := physicalActionFoldl_canonical
    P aEncoding generators n
    ((canonicalPrintedActionTable P generators n).action a decoded)
    rest.reverse
  simpa only [List.reverse_reverse] using hrest

private theorem positiveWordVector_append
    {F I A : Type} [Field F]
    (seed : I → F)
    (action : A → (I → F) →ₗ[F] (I → F))
    (first second : List A) :
    positiveWordVector seed action (first ++ second) =
      positiveWordVector
        (positiveWordVector seed action second) action first := by
  induction first with
  | nil => rfl
  | cons a rest ih =>
      change action a
          (positiveWordVector seed action (rest ++ second)) =
        action a
          (positiveWordVector
            (positiveWordVector seed action second) action rest)
      rw [ih]

/-- The whole nonempty physical prefix, starting from any physical
row, is one positive word in the certified action matrices applied
to its decoded initial vector. This exact formula is independent of
the prefix-size certificate of the costed fold. -/
theorem physicalActionFoldl_arbitrary_matrixWord
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ)
    [BEq (BoundedMonomialExponent (X × X) n)]
    [LawfulBEq (BoundedMonomialExponent (X × X) n)]
    [DecidableEq (BoundedMonomialExponent (X × X) n)]
    (raw : List P.K) (a : A) (rest : List A) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    let decoded := decodePhysicalFeatureRow order raw
    let actionMatrices : A → Matrix
        (BoundedMonomialExponent (X × X) n)
        (BoundedMonomialExponent (X × X) n) P.K :=
      fun a => (canonicalPrintedActionTable P generators n).entries a
    ((a :: rest).foldl
      (fun state letter =>
        (physicalPositiveWordActionStepProgram P aEncoding
          generators).run (state, letter))
      (n, raw)) =
        (n, order.map
          (Matrix.mulVec
            (positiveMatrixWord actionMatrices
              (a :: rest).reverse) decoded)) := by
  intro order decoded actionMatrices
  rw [physicalActionFoldl_arbitrary_cons]
  have happend := positiveWordVector_append decoded
    (canonicalPrintedActionTable P generators n).action
    rest.reverse [a]
  simp only [positiveWordVector] at happend
  rw [← happend]
  simp only [List.reverse_cons]
  exact congrArg (fun v => (n, order.map v))
    (canonicalPositiveWordVector_eq_actionMatrixWord
      P generators decoded (rest.reverse ++ [a]))

end SymPlGH.Bridge
