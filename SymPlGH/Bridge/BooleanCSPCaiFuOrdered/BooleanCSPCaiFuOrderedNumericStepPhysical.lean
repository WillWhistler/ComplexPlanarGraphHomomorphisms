module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedNumericStep
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPaidStep

/-!
# Numeric step agrees with the certified physical path

The current numeric machine uses the original right-row and port
numbers after any number of preceding chords. The original-port
transport proves these addresses still select the intended current
physical edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- One total numeric-code step is precisely the source-certified
planar physical transition, including the same-left-row no-op case.
Its input indices refer to the original indexed right occurrence. -/
theorem caiFuOrderedNumericStepProgram_physical
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    (caiFuOrderedNumericStepProgram binaryLabel.val).run
      (current.val.toNumeric,
        (pair.first.1.val,
          (pair.first.2.val, pair.second.2.val))) =
      (caiFuOrderedAdjacentPhysicalStep right original current
        transport pair.first pair.second pair.consecutive
        scalar binaryLabel htable).1.val.toNumeric := by
  let first' := transport.lift pair.first
  let second' := transport.lift pair.second
  have hrow : first'.1 = second'.1 :=
    transport.lift_consecutive_row right original current
      pair.first pair.second pair.consecutive
  have hnumeric :
      (pair.first.1.val,
        (pair.first.2.val, pair.second.2.val)) =
      (first'.1.val, (first'.2.val, second'.2.val)) := by
    apply Prod.ext
    · exact (transport.rowVal pair.first).symm
    apply Prod.ext
    · exact (transport.portVal pair.first).symm
    · exact (transport.portVal pair.second).symm
  rw [hnumeric]
  cases hfirst : first' with
  | mk selected firstPort =>
  cases hsecond : second' with
  | mk secondRow secondPort =>
  simp only [hfirst, hsecond] at hrow
  subst secondRow
  have hfirstEq : transport.lift pair.first =
      ⟨selected, firstPort⟩ := by
    simpa only [first'] using hfirst
  have hsecondEq : transport.lift pair.second =
      ⟨selected, secondPort⟩ := by
    simpa only [second'] using hsecond
  by_cases hsame :
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.first).1 =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.second).1
  · have hcurrentSame :
        (caiFuLeftSiteOfRight current.val current.property.leftOnce
          (⟨selected, firstPort⟩ : RowPort current.val.right)).1 =
        (caiFuLeftSiteOfRight current.val current.property.leftOnce
          (⟨selected, secondPort⟩ : RowPort current.val.right)).1 := by
      apply Fin.ext
      have hval := congrArg Fin.val hsame
      rw [← transport.leftRow pair.first,
        ← transport.leftRow pair.second] at hval
      simpa only [hfirstEq, hsecondEq] using hval
    rw [caiFuOrderedNumericStepProgram_sameRow binaryLabel.val
      current.val current.property.leftOnce selected firstPort
      secondPort hcurrentSame]
    simp [caiFuOrderedAdjacentPhysicalStep,
      caiFuOrderedAdjacentPhysicalStepCertified, hsame]
  · have hcurrentDifferent :
        (caiFuLeftSiteOfRight current.val current.property.leftOnce
          (⟨selected, firstPort⟩ : RowPort current.val.right)).1 ≠
        (caiFuLeftSiteOfRight current.val current.property.leftOnce
          (⟨selected, secondPort⟩ : RowPort current.val.right)).1 := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [← hfirstEq, ← hsecondEq,
        transport.leftRow pair.first,
        transport.leftRow pair.second] at hval
      exact hsame (Fin.ext hval)
    rw [caiFuOrderedNumericStepProgram_differentRows binaryLabel.val
      current.val current.property.leftOnce selected firstPort
      secondPort hcurrentDifferent]
    let sites := caiFuAdjacentPairChordSites current.val
      current.property.leftOnce
      (⟨selected, firstPort⟩ : RowPort current.val.right)
      (⟨selected, secondPort⟩ : RowPort current.val.right)
      hcurrentDifferent
    have hstep :
        (caiFuOrderedAdjacentPhysicalStep right original current
          transport pair.first pair.second pair.consecutive
          scalar binaryLabel htable).1.val =
        caiFuDoubleOnePairChordCode current.val sites
          binaryLabel.val := by
      simp [caiFuOrderedAdjacentPhysicalStep,
        caiFuOrderedAdjacentPhysicalStepCertified,
        hsame, sites, first', second',
        hfirst, hsecond, hfirstEq, hsecondEq,
        caiFuDoubleOneExistingLabelSource]
    exact congrArg RawCode.toNumeric hstep.symm

end SymPlGH.Bridge
