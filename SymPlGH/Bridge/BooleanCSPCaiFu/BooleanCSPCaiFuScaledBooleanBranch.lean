module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightFourthRootOriginalQuery

/-!
# The scaled Boolean versus distinct-value branch after a right pin

Cai–Fu's pin branch first separates signatures that are Boolean
valued up to a nonzero scalar from a signature with two distinct
nonzero values. These are exact alternatives for each finite right
language. The latter pair has a nonzero projective ratio other than
one; producing its unary by planar pinning is a separate physical
gadget obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A table is Boolean valued after dividing by one nonzero scalar.
The zero table is included by choosing scalar one. -/
def CaiFuScaledBooleanTable {F α : Type} [Field F]
    (table : α → F) : Prop :=
  ∃ scalar : F, scalar ≠ 0 ∧
    ∀ input, table input = 0 ∨ table input = scalar

/-- Failure of scaled Boolean value range is exactly a pair of
distinct nonzero table entries. No arity or finite-domain condition
is needed for this value classification. -/
theorem caiFu_not_scaledBooleanTable_iff
    {F α : Type} [Field F] (table : α → F) :
    ¬ CaiFuScaledBooleanTable table ↔
      ∃ first second : α,
        table first ≠ 0 ∧ table second ≠ 0 ∧
          table first ≠ table second := by
  constructor
  · intro hnot
    classical
    by_cases hfirst : ∃ first : α, table first ≠ 0
    · obtain ⟨first, hfirst⟩ := hfirst
      have hfail : ¬ ∀ second : α,
          table second = 0 ∨ table second = table first := by
        intro hrange
        exact hnot ⟨table first, hfirst, hrange⟩
      push Not at hfail
      obtain ⟨second, hsecondZero, hsecondDiff⟩ := hfail
      exact ⟨first, second, hfirst, hsecondZero, Ne.symm hsecondDiff⟩
    · have hzero : ∀ input : α, table input = 0 := by
        simpa using hfirst
      exact False.elim (hnot ⟨1, one_ne_zero, fun input =>
        Or.inl (hzero input)⟩)
  · rintro ⟨first, second, hfirst, hsecond, hdiff⟩
      ⟨scalar, hscalar, hrange⟩
    have hfirstEq : table first = scalar :=
      (hrange first).resolve_left hfirst
    have hsecondEq : table second = scalar :=
      (hrange second).resolve_left hsecond
    exact hdiff (hfirstEq.trans hsecondEq.symm)

end SymPlGH.Bridge
