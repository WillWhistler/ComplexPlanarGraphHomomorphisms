module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentControlsProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairFlipLeftProduct
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairChordSites
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneExistingLabel
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDoubleOneSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPhysicalTrace

/-!
# Paid readout of each selected ordered physical step

The original indexed occurrence has the same numeric row and port
addresses after every earlier pair chord. Hence the automatic site
reader can use those original addresses on the current source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- An ordered adjacent original pair retains one current right-row
index after any number of preceding certified pair chords. -/
theorem CaiFuOriginalRightPortTransport.lift_consecutive_row
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (hconsecutive : rotateRowPorts original.val.right first = second) :
    (transport.lift first).1 = (transport.lift second).1 := by
  have horiginal : first.1 = second.1 := by
    have h := congrArg Sigma.fst hconsecutive
    exact h
  apply Fin.ext
  rw [transport.rowVal, transport.rowVal, horiginal]

/-- When the adjacent pair meets distinct left rows, the exact
automatic TM2 word is the next certified planar physical source.
The input port indices are the original pair's literal numbers. -/
theorem caiFuOrderedAdjacentPhysicalStep_automaticWord
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (hconsecutive : rotateRowPorts original.val.right first = second)
    (hdifferent :
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce first).1 ≠
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce second).1)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let step := caiFuOrderedAdjacentPhysicalStep right original current
      transport first second hconsecutive scalar binaryLabel htable
    (caiFuAdjacentPairChordWordProgram binaryLabel.val).run
      (current.val,
        (first.1.val, (first.2.val, second.2.val))) =
      encodeRawCode step.1.val := by
  let first' := transport.lift first
  let second' := transport.lift second
  have hrow : first'.1 = second'.1 :=
    transport.lift_consecutive_row right original current first second
      hconsecutive
  have hcurrent : rotateRowPorts current.val.right first' = second' := by
    calc
      _ = transport.lift (rotateRowPorts original.val.right first) :=
        (transport.rotate first).symm
      _ = second' := by rw [hconsecutive]
  have hdiff :
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        first').1 ≠
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        second').1 := by
    intro heq
    have hval := congrArg Fin.val heq
    rw [transport.leftRow first, transport.leftRow second] at hval
    exact hdifferent (Fin.ext hval)
  let sites := caiFuAdjacentPairChordSites current.val
    current.property.leftOnce first' second' hdiff
  have hstep :
      (caiFuOrderedAdjacentPhysicalStep right original current
        transport first second hconsecutive scalar binaryLabel
        htable).1.val =
      (caiFuDoubleOnePairChordCode current.val sites
        binaryLabel.val) := by
    simp [caiFuOrderedAdjacentPhysicalStep,
      caiFuOrderedAdjacentPhysicalStepCertified,
      hdifferent, sites, first', second',
      caiFuDoubleOneExistingLabelSource]
  cases hfirst : first' with
  | mk selected firstPort =>
  cases hsecond : second' with
  | mk secondRow secondPort =>
  simp only [hfirst, hsecond] at hrow
  subst secondRow
  have hfirstEq : transport.lift first = ⟨selected, firstPort⟩ := by
    simpa only [first'] using hfirst
  have hsecondEq : transport.lift second = ⟨selected, secondPort⟩ := by
    simpa only [second'] using hsecond
  have hdiff' :
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        (⟨selected, firstPort⟩ : RowPort current.val.right)).1 ≠
      (caiFuLeftSiteOfRight current.val current.property.leftOnce
        (⟨selected, secondPort⟩ : RowPort current.val.right)).1 := by
    simpa only [first', second', hfirst, hsecond] using hdiff
  have hauto := caiFuAdjacentPairChordWordProgram_exact
    current.val current.property.leftOnce selected firstPort
    secondPort hdiff' binaryLabel.val
  have hnumeric :
      (first.1.val, (first.2.val, second.2.val)) =
      (selected.val, (firstPort.val, secondPort.val)) := by
    apply Prod.ext
    · have h := transport.rowVal first
      rw [hfirstEq] at h
      exact h.symm
    apply Prod.ext
    · have h := transport.portVal first
      rw [hfirstEq] at h
      exact h.symm
    · have h := transport.portVal second
      rw [hsecondEq] at h
      exact h.symm
  rw [hnumeric]
  dsimp only at hauto ⊢
  rw [hauto]
  simp only [sites, first', second', hfirst, hsecond] at hstep
  exact congrArg encodeRawCode hstep.symm

/-- Every physical path step either cancels a same-variable pair or
is printed by the automatic site-reader and chord writer. -/
def CaiFuOrderedPaidLink
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (state : CaiFuOrderedPhysicalState right original)
    (pair : CaiFuOriginalAdjacentRightPair original.val) : Prop :=
  let next := caiFuOrderedPhysicalStateStep right original scalar
    binaryLabel htable state pair
  ( (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.first).1 =
    (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.second).1 ∧
    next.1 = state.1 ) ∨
  ( (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.first).1 ≠
    (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.second).1 ∧
    (caiFuAdjacentPairChordWordProgram binaryLabel.val).run
      (state.1.val, (pair.first.1.val,
        (pair.first.2.val, pair.second.2.val))) =
      encodeRawCode next.1.val )

/-- Each physical state step of the ordered path construction at an adjacent right pair is a paid
    link. -/
theorem caiFuOrderedPhysicalStateStep_paid
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (state : CaiFuOrderedPhysicalState right original)
    (pair : CaiFuOriginalAdjacentRightPair original.val) :
    CaiFuOrderedPaidLink right original scalar binaryLabel htable
      state pair := by
  by_cases hsame :
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.first).1 =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.second).1
  · left
    refine ⟨hsame, ?_⟩
    simp [caiFuOrderedPhysicalStateStep,
      caiFuOrderedAdjacentPhysicalStep,
      caiFuOrderedAdjacentPhysicalStepCertified, hsame]
  · right
    refine ⟨hsame, ?_⟩
    simpa only [CaiFuOrderedPaidLink,
      caiFuOrderedPhysicalStateStep] using
      caiFuOrderedAdjacentPhysicalStep_automaticWord
        right original state.1 state.2.1 pair.first pair.second
        pair.consecutive hsame scalar binaryLabel htable

/-- Chronological automatic-word trace for a list of original
adjacent right-row sectors. The trace records the exact paid writer
at every physically inserted chord, including after prior insertions. -/
inductive CaiFuOrderedAutomaticTrace
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    CaiFuOrderedPhysicalState right original →
      List (CaiFuOriginalAdjacentRightPair original.val) →
      CaiFuOrderedPhysicalState right original → Prop where
  | nil (state) :
      CaiFuOrderedAutomaticTrace right original scalar binaryLabel
        htable state [] state
  | cons {state final}
      (pair : CaiFuOriginalAdjacentRightPair original.val)
      (rest : List (CaiFuOriginalAdjacentRightPair original.val))
      (hstep : CaiFuOrderedPaidLink right original scalar binaryLabel
        htable state pair)
      (tail : CaiFuOrderedAutomaticTrace right original scalar
        binaryLabel htable
          (caiFuOrderedPhysicalStateStep right original scalar
            binaryLabel htable state pair) rest final) :
      CaiFuOrderedAutomaticTrace right original scalar binaryLabel
        htable state (pair :: rest) final

end SymPlGH.Bridge
