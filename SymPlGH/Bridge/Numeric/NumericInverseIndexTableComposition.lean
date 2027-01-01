module

public import SymPlGH.Bridge.Numeric.NumericFixedBlockInverseRowTable

/-!
# Paid composition of inverse row-index tables

The physical left-row printer first moves the separated circle block
into occurrence blocks, then applies the fixed local writer order.
The inverse target-to-source table therefore makes two indexed reads.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev N_numericInverseIndexTableComposition := natBitEncoding
abbrev LN_numericInverseIndexTableComposition := listBitEncoding N_numericInverseIndexTableComposition
abbrev Pair_numericInverseIndexTableComposition := prodBitEncoding LN_numericInverseIndexTableComposition LN_numericInverseIndexTableComposition

/-- Read an outer inverse-index table at every index in an inner
inverse-index table, with the standard zero default for malformed
tables. -/
noncomputable def numericInverseIndexTableComposeProgram :
    Program (List ℕ × List ℕ) (List ℕ) Pair_numericInverseIndexTableComposition LN_numericInverseIndexTableComposition := by
  let outer : Program _ _ Pair_numericInverseIndexTableComposition LN_numericInverseIndexTableComposition := projectFirst LN_numericInverseIndexTableComposition LN_numericInverseIndexTableComposition
  let inner : Program _ _ Pair_numericInverseIndexTableComposition LN_numericInverseIndexTableComposition := projectSecond LN_numericInverseIndexTableComposition LN_numericInverseIndexTableComposition
  let lookup : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding LN_numericInverseIndexTableComposition N_numericInverseIndexTableComposition) N_numericInverseIndexTableComposition :=
    (selectFramedListGetD N_numericInverseIndexTableComposition 0).comp (swapProduct LN_numericInverseIndexTableComposition N_numericInverseIndexTableComposition)
  exact (retainedWordRow lookup).comp (outer.fanout inner)

/-- The composition program reads the outer table at each entry of the inner table. -/
@[simp] theorem numericInverseIndexTableComposeProgram_run
    (outer inner : List ℕ) :
    numericInverseIndexTableComposeProgram.run (outer, inner) =
      inner.map (fun index => outer[index]?.getD 0) := by
  simp [numericInverseIndexTableComposeProgram]

/-- Two valid inverse tables compose to the inverse of the forward
row permutations in the same order. -/
theorem numericInverseIndexTableComposeProgram_typed
    {sourceCount targetCount : ℕ}
    (first : Fin sourceCount ≃ Fin targetCount)
    (second : Equiv.Perm (Fin targetCount)) :
    numericInverseIndexTableComposeProgram.run
      (List.ofFn (fun target : Fin targetCount => (first.symm target).val),
       List.ofFn (fun target : Fin targetCount => (second.symm target).val)) =
      List.ofFn (fun target : Fin targetCount =>
        ((first.trans second).symm target).val) := by
  rw [numericInverseIndexTableComposeProgram_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

/-- Source code often gives the same row count through two different
cardinality identities. The numeric table is invariant under those
casts. -/
theorem numericInverseIndexTableComposeProgram_typed_cast
    {sourceCount targetCount physicalCount : ℕ}
    (first : Fin sourceCount ≃ Fin targetCount)
    (second : Equiv.Perm (Fin targetCount))
    (hsource : physicalCount = sourceCount)
    (htarget : physicalCount = targetCount) :
    numericInverseIndexTableComposeProgram.run
      (List.ofFn (fun target : Fin targetCount => (first.symm target).val),
       List.ofFn (fun target : Fin targetCount => (second.symm target).val)) =
      List.ofFn (fun target : Fin physicalCount =>
        (((Fin.castOrderIso hsource).toEquiv.trans
          ((first.trans second).trans
            (Fin.castOrderIso htarget.symm).toEquiv)).symm target).val) := by
  subst physicalCount
  cases htarget
  simpa using numericInverseIndexTableComposeProgram_typed first second

end SymPlGH.Bridge
