module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairwiseToCoarseSupport

/-!
# From Cai–Fu pairwise type to triple common support

The pairwise common partitions for (first, second), (first, third),
and (second, third) all refine the triple common partition. On a
non-singleton triple block, one source primitive block fills it; the
two pairwise comparisons involving that source block transport their
support envelopes to the triple block. This is the remaining
alignment step in Cai–Fu Lemma 2.25.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The first-second pairwise common partition refines the triple
common partition. -/
theorem caiFuCommonTwoFirstSecond_refinesThree
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {left right : Port}
    (h : (caiFuCommonTwoPrimitivePartitions
      first second hfirstSecond).r left right) :
    (caiFuCommonThreePrimitivePartitions
      first second third hfirstSecond hfirstThird
        hsecondThird).r left right := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- The first-third pairwise common partition refines the triple
common partition. -/
theorem caiFuCommonTwoFirstThird_refinesThree
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {left right : Port}
    (h : (caiFuCommonTwoPrimitivePartitions
      first third hfirstThird).r left right) :
    (caiFuCommonThreePrimitivePartitions
      first second third hfirstSecond hfirstThird
        hsecondThird).r left right := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- The second-third pairwise common partition refines the triple
common partition. -/
theorem caiFuCommonTwoSecondThird_refinesThree
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {left right : Port}
    (h : (caiFuCommonTwoPrimitivePartitions
      second third hsecondThird).r left right) :
    (caiFuCommonThreePrimitivePartitions
      first second third hfirstSecond hfirstThird
        hsecondThird).r left right := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)

end SymPlGH.Bridge
