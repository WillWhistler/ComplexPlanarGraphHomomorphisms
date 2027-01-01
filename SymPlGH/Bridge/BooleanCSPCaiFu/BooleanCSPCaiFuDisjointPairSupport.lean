module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDeletedPrimitivePresentation

/-!
# Disjoint primitive supports obstruct compatible type

The same-block branch of Cai–Fu Theorem 3.5 leaves two genuine
two-point primitive factors with disjoint support. A common
two-point envelope cannot contain both factors. This elementary
support contradiction is the final local ingredient before
transporting incompatibility through the restricted quotient.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- With two identical primitive partitions, the pairwise common
quotient is canonically the same quotient. -/
theorem caiFuCommonSelfQuotientMap_injective
    {Port : Type} (partition : Setoid Port) :
    Function.Injective
      (caiFuPartitionQuotientMap partition
        (caiFuCommonTwoPrimitivePartitions
          partition partition
          (caiFuPrimitivePartitionsCompatible_refl
            partition))
        (caiFuCommonTwo_containsFirst
          partition partition
          (caiFuPrimitivePartitionsCompatible_refl
            partition))) := by
  intro first second heq
  induction first using Quotient.inductionOn with
  | _ firstPort =>
    induction second using Quotient.inductionOn with
    | _ secondPort =>
      apply Quotient.sound
      have hcommon :
          (caiFuCommonTwoPrimitivePartitions
            partition partition
            (caiFuPrimitivePartitionsCompatible_refl
              partition)).r firstPort secondPort := by
        apply Quotient.exact
        simpa only [caiFuPartitionQuotientMap_mk]
          using heq
      rcases hcommon with h | h | h
      · exact h
      · exact h
      · exact h

end SymPlGH.Bridge
