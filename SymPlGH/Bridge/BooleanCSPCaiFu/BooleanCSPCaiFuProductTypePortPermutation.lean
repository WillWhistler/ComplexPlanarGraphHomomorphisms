module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductTensorClosure
/-!
# Product type under Boolean port permutations

Cai–Fu's primitive factor partitions are sets of ports, while the
tensor closure theorem uses consecutive blocks. This module gives the
ordered-port permutation bridge for the exact product-type predicate.
It transports unary, equality and disequality factors without changing
the scalar or adding a hypothesis about nonzero table entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- Reindex an ordered Boolean signature by a port permutation.
The permutation sends each old port to its new location. -/
def caiFuPermutedSignature
    {K : Type} [Field K]
    (sig : Statement.Signature K 2)
    (permutation : Fin sig.arity ≃ Fin sig.arity) :
    Statement.Signature K 2 where
  arity := sig.arity
  table := fun bits =>
    sig.table (fun old => bits (permutation old))

/-- Shift both endpoints of one equality or disequality factor by a
port permutation. -/
def caiFuPortParityPermute {n : ℕ}
    (permutation : Fin n ≃ Fin n)
    (relation : BooleanPortParity n) :
    BooleanPortParity n where
  left := permutation relation.left
  right := permutation relation.right
  unequal := relation.unequal

/-- The permuted parity relation holds exactly when the original holds on the permuted ports. -/
@[simp] theorem caiFuPortParityPermute_holds
    {n : ℕ} (permutation : Fin n ≃ Fin n)
    (relation : BooleanPortParity n)
    (bits : Fin n → Fin 2) :
    (caiFuPortParityPermute permutation relation).Holds bits ↔
      relation.Holds (fun old => bits (permutation old)) := by
  cases relation with
  | mk left right unequal =>
      cases unequal <;> rfl

/-- Product type is preserved by any permutation of the physical
ordered ports. -/
theorem caiFuPermutedSignature_productType
    {K : Type} [Field K]
    (sig : Statement.Signature K 2)
    (permutation : Fin sig.arity ≃ Fin sig.arity)
    (hproduct : IsBinaryProductType sig) :
    IsBinaryProductType (caiFuPermutedSignature sig permutation) := by
  obtain ⟨scalar, unary, relations, htable⟩ := hproduct
  refine ⟨scalar,
    (fun port colour => unary (permutation.symm port) colour),
    relations.map (caiFuPortParityPermute permutation), ?_⟩
  intro bits
  have hproductReindex :
      (∏ old : Fin sig.arity,
        unary old (bits (permutation old))) =
      ∏ port : Fin sig.arity,
        unary (permutation.symm port) (bits port) := by
    apply Fintype.prod_equiv permutation
      (fun old => unary old (bits (permutation old)))
      (fun port => unary (permutation.symm port) (bits port))
    intro old
    simp
  have hrelations :
      (∀ relation ∈ relations.map
        (caiFuPortParityPermute permutation),
        relation.Holds bits) ↔
      (∀ relation ∈ relations,
        relation.Holds (fun old => bits (permutation old))) := by
    constructor
    · intro h relation hmem
      have hshift :
          caiFuPortParityPermute permutation relation ∈
            relations.map (caiFuPortParityPermute permutation) :=
        List.mem_map_of_mem hmem
      exact (caiFuPortParityPermute_holds permutation relation bits).mp
        (h _ hshift)
    · intro h relation hmem
      obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hmem
      exact (caiFuPortParityPermute_holds permutation original bits).mpr
        (h original horiginal)
  change sig.table (fun old => bits (permutation old)) =
    scalar *
      (∏ port : Fin sig.arity,
        unary (permutation.symm port) (bits port)) *
      (if ∀ relation ∈ relations.map
        (caiFuPortParityPermute permutation),
        relation.Holds bits then 1 else 0)
  rw [htable, hproductReindex]
  simp only [hrelations]

/-- Port permutation preserves and reflects product type. -/
theorem caiFuPermutedSignature_productType_iff
    {K : Type} [Field K]
    (sig : Statement.Signature K 2)
    (permutation : Fin sig.arity ≃ Fin sig.arity) :
    IsBinaryProductType (caiFuPermutedSignature sig permutation) ↔
      IsBinaryProductType sig := by
  constructor
  · intro hproduct
    have hback := caiFuPermutedSignature_productType
      (caiFuPermutedSignature sig permutation)
      permutation.symm hproduct
    have htable : ∀ bits,
        (caiFuPermutedSignature
          (caiFuPermutedSignature sig permutation)
          permutation.symm).table bits = sig.table bits := by
      intro bits
      change sig.table (fun old =>
        bits (permutation.symm (permutation old))) = sig.table bits
      congr 1
      funext old
      simp
    obtain ⟨scalar, unary, relations, hfactor⟩ := hback
    exact ⟨scalar, unary, relations,
      fun bits => (htable bits).symm.trans (hfactor bits)⟩
  · exact caiFuPermutedSignature_productType sig permutation

end SymPlGH.Bridge
