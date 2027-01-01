module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedMaskTransport

/-!
# One source-paid step of the ordered adjacent path

An adjacent pair on the original right row remains adjacent in the
current physical source. If its two edges meet one left variable,
the pair flip cancels without a new row. Otherwise its same-face
sector gives a certified fixed-label pair chord. The result carries
the transport needed by the next step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A planar adjacent step with its exact standard-TM2 word law.
`none` denotes the same-variable cancellation; `some` names the
physical pair chord printed by the fixed-label writer. -/
structure CaiFuAdjacentPhysicalStepResult
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (scalar : F) (binaryLabel : Fin right.length) where
  next : CaiFuEQcRawSource right
  portTransport : CaiFuOriginalRightPortTransport right original next
  control : Option PairChordRowControls
  word : (control = none ∧ next = current) ∨
    ∃ controls : PairChordRowControls,
      control = some controls ∧
      (caiFuDoubleOnePairChordWordProgram binaryLabel.val).run
        (current.val, controls) = encodeRawCode next.val
  maskLaw : ∀ mask : Fin original.val.left.length → Bool,
    if (caiFuLeftSiteOfRight original.val
        original.property.leftOnce first).1 =
       (caiFuLeftSiteOfRight original.val
        original.property.leftOnce second).1 then
      caiFuMaskedRawValue right next.val
        (portTransport.liftMask mask) =
      caiFuMaskedRawValue right current.val
        (transport.liftMask mask)
    else
      caiFuMaskedRawValue right next.val
        (portTransport.liftMask mask) =
      scalar * caiFuMaskedRawValue right current.val
        (transport.liftMask
          (caiFuToggleTwoRows
            (caiFuLeftSiteOfRight original.val
              original.property.leftOnce first).1
            (caiFuLeftSiteOfRight original.val
              original.property.leftOnce second).1 mask))

/-- The exact physical output and optional four-index machine
control for one original adjacent pair. The selected pair is named
by ordered original right ports, not by a mutable edge ID. -/
noncomputable def caiFuOrderedAdjacentPhysicalStepCertified
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (hconsecutive :
      rotateRowPorts original.val.right first = second)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    CaiFuAdjacentPhysicalStepResult right original current transport
      first second scalar binaryLabel := by
  classical
  let first' := transport.lift first
  let second' := transport.lift second
  have hcurrent : rotateRowPorts current.val.right first' = second' := by
    calc
      _ = transport.lift (rotateRowPorts original.val.right first) :=
        (transport.rotate first).symm
      _ = second' := by rw [hconsecutive]
  by_cases hsame :
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce first).1 =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce second).1
  · refine ⟨current, transport, none, Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro mask
    simp only [ite_eq_left hsame]
  · have hdifferent :
        (caiFuLeftSiteOfRight current.val
          current.property.leftOnce first').1 ≠
        (caiFuLeftSiteOfRight current.val
          current.property.leftOnce second').1 := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [transport.leftRow first, transport.leftRow second] at hval
      exact hsame (Fin.ext hval)
    let sites := caiFuAdjacentPairChordSites current.val
      current.property.leftOnce first' second' hdifferent
    have hface := caiFuAdjacentPairChordSites_sameFace current.val
      current.property.leftOnce current.property.rightOnce
      first' second' hcurrent hdifferent
    have hplane : sites.rawCode.IsPlane :=
      caiFuPairChordRawCode_isPlane current.val
        current.property.leftOnce current.property.rightOnce
        current.property.plane sites (by simpa [sites] using hface)
    let next := caiFuDoubleOneExistingLabelSource
      right current sites hplane scalar binaryLabel htable
    let nextTransport := transport.afterPairChord right original current
      sites hplane scalar binaryLabel htable
    let controls : PairChordRowControls :=
      (sites.firstRow.val,
        (sites.firstPort.val,
          (sites.secondRow.val, sites.secondPort.val)))
    refine ⟨next, nextTransport, some controls, Or.inr ?_, ?_⟩
    · refine ⟨controls, rfl, ?_⟩
      exact caiFuDoubleOneExistingLabel_source_word
        right current sites hplane scalar binaryLabel htable
    · intro mask
      simp only [ite_eq_right hsame]
      have hvalue := caiFuDoubleOneExistingLabel_maskedValue
        right current.val sites current.property.rightValid
        (transport.liftMask mask) scalar binaryLabel htable
      have hmask := transport.afterPairChord_liftMask right original
        current sites hplane scalar binaryLabel htable mask
      have htoggle := transport.toggleMask_commutes right original
        current first second hdifferent mask
      change
        caiFuMaskedRawValue right
          (caiFuDoubleOnePairChordCode current.val sites binaryLabel.val)
          (nextTransport.liftMask mask) =
        scalar * caiFuMaskedRawValue right current.val
          (transport.liftMask
            (caiFuToggleTwoRows
              (caiFuLeftSiteOfRight original.val
                original.property.leftOnce first).1
              (caiFuLeftSiteOfRight original.val
                original.property.leftOnce second).1 mask))
      rw [hmask, hvalue, htoggle]

/-- The certified step projected to its current source, port
transport, and optional machine control. -/
noncomputable def caiFuOrderedAdjacentPhysicalStep
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (first second : RowPort original.val.right)
    (hconsecutive :
      rotateRowPorts original.val.right first = second)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Σ next : CaiFuEQcRawSource right,
      CaiFuOriginalRightPortTransport right original next ×
        Option PairChordRowControls :=
  let result := caiFuOrderedAdjacentPhysicalStepCertified right original
    current transport first second hconsecutive scalar binaryLabel htable
  ⟨result.next, result.portTransport, result.control⟩

/-- One source-level instruction is a pair of consecutive ordered
ports in the original right-row list. -/
structure CaiFuOriginalAdjacentRightPair (base : RawCode) where
  first : RowPort base.right
  second : RowPort base.right
  consecutive : rotateRowPorts base.right first = second

/-- All literal original right-row sectors from port `s` through
port `s+steps`, in increasing cyclic order and without wrapping. -/
def caiFuOriginalAdjacentRightPath
    (base : RawCode) (selected : Fin base.right.length)
    (s steps : ℕ)
    (hbound : s + steps < (base.right.get selected).ports.length) :
    List (CaiFuOriginalAdjacentRightPair base) :=
  List.ofFn fun j : Fin steps =>
    { first := ⟨selected, ⟨s + j.val, by omega⟩⟩
      second := ⟨selected, ⟨s + j.val + 1, by omega⟩⟩
      consecutive := by
        apply Sigma.ext
        · rfl
        · apply (Fin.heq_ext_iff (by rfl)).2
          change (finRotate (base.right.get selected).ports.length
            ⟨s + j.val, by omega⟩).val = s + j.val + 1
          simp only [finRotate_apply, Fin.add_def,
            Fin.val_mk, Fin.val_one']
          have hj := j.isLt
          rw [Nat.mod_eq_of_lt (by omega :
            1 < (base.right.get selected).ports.length)]
          exact Nat.mod_eq_of_lt (by omega) }

/-- The adjacent right path from port `s` with `steps` steps has length `steps`. -/
theorem caiFuOriginalAdjacentRightPath_length
    (base : RawCode) (selected : Fin base.right.length)
    (s steps : ℕ)
    (hbound : s + steps < (base.right.get selected).ports.length) :
    (caiFuOriginalAdjacentRightPath base selected s steps hbound).length =
      steps := by
  simp [caiFuOriginalAdjacentRightPath]

/-- A finite physical path state stores the current certified planar
source, the stable original-port transport, and the exact sequence of
binary-chord controls already emitted. -/
abbrev CaiFuOrderedPhysicalState
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right) :=
  Σ current : CaiFuEQcRawSource right,
    CaiFuOriginalRightPortTransport right original current ×
      List PairChordRowControls

/-- Extend one state at an original adjacent pair, appending a
control exactly when the pair meets two distinct left rows. -/
noncomputable def caiFuOrderedPhysicalStateStep
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (state : CaiFuOrderedPhysicalState right original)
    (pair : CaiFuOriginalAdjacentRightPair original.val) :
    CaiFuOrderedPhysicalState right original :=
  let step := caiFuOrderedAdjacentPhysicalStep right original state.1
    state.2.1 pair.first pair.second pair.consecutive
    scalar binaryLabel htable
  ⟨step.1, step.2.1, state.2.2 ++ step.2.2.toList⟩

/-- The scalar and parity-mask recurrence for an ordered physical
step, stated on the source-path state rather than its local result. -/
theorem caiFuOrderedPhysicalStateStep_maskedValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (state : CaiFuOrderedPhysicalState right original)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (mask : Fin original.val.left.length → Bool) :
    let next := caiFuOrderedPhysicalStateStep right original scalar
      binaryLabel htable state pair
    if (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.first).1 =
       (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.second).1 then
      caiFuMaskedRawValue right next.1.val
        (next.2.1.liftMask mask) =
      caiFuMaskedRawValue right state.1.val
        (state.2.1.liftMask mask)
    else
      caiFuMaskedRawValue right next.1.val
        (next.2.1.liftMask mask) =
      scalar * caiFuMaskedRawValue right state.1.val
        (state.2.1.liftMask
          (caiFuToggleTwoRows
            (caiFuLeftSiteOfRight original.val
              original.property.leftOnce pair.first).1
            (caiFuLeftSiteOfRight original.val
              original.property.leftOnce pair.second).1 mask)) := by
  exact (caiFuOrderedAdjacentPhysicalStepCertified right original
    state.1 state.2.1 pair.first pair.second pair.consecutive scalar
    binaryLabel htable).maskLaw mask

/-- The whole ordered physical path is a fold on one fixed finite
right language. Every intermediate state is certified planar and
retains its named original right ports. -/
noncomputable def caiFuOrderedPhysicalPath
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val)) :
    CaiFuOrderedPhysicalState right original :=
  pairs.foldl
    (caiFuOrderedPhysicalStateStep right original scalar binaryLabel htable)
    ⟨original, CaiFuOriginalRightPortTransport.refl right original, []⟩

end SymPlGH.Bridge
