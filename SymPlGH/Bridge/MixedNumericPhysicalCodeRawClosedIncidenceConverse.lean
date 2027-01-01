module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeRawClosedIncidenceProgram
public import SymPlGH.Bridge.MixedNumericPhysicalCodePairingProgram

/-!
# Recovering typed closed incidence from checked raw tables

This module proves the converse needed by a decoder: on an already typed
closed `ShapeCode`, the costed raw incidence checks recover the port
attachment, local injectivity, and completeness fields. The separate
pairing checker supplies the remaining two fields of `WellFormed`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

private theorem rawClosedOwner_implies_attach_portFlag
    (shape : ShapeCode)
    (howner : RawNumericPhysicalClosedPortOwnersMatch
      (RawShapeCode.ofShapeCode shape)) :
    ∀ vertex port,
      shape.attach (shape.portFlag vertex port) = Sum.inl vertex := by
  intro vertex port
  let raw := RawShapeCode.ofShapeCode shape
  let flag := shape.portFlag vertex port
  have hindex : vertex.val < raw.portFlag.length := by
    simp [raw]
  have hblock :
      (vertex.val, raw.portFlag[vertex.val]) ∈
        raw.portFlag.mapIdx
          (fun index flags => (index, flags)) := by
    exact List.mem_mapIdx.mpr ⟨vertex.val, hindex, rfl⟩
  have hmem : flag.val ∈ raw.portFlag[vertex.val] := by
    simp [raw, RawShapeCode.ofShapeCode, flag,
      List.map_ofFn]
  have hvalid := howner _ hblock flag.val hmem
  obtain ⟨_, heven, hhalf⟩ := hvalid
  have hraw : raw.attach[flag.val]?.getD 0 =
      RawShapeCode.attachmentCode (shape.attach flag) := by
    simp [raw, RawShapeCode.ofShapeCode, flag]
  rw [hraw] at heven hhalf
  cases hattach : shape.attach flag with
  | inl other =>
      have hindexEq : other.val = vertex.val := by
        simp [RawShapeCode.attachmentCode, hattach] at hhalf
        omega
      have heq : other = vertex := Fin.ext hindexEq
      subst other
      rfl
  | inr boundary =>
      simp [RawShapeCode.attachmentCode, hattach] at heven

private theorem rawPortInjective_implies_portFlag_injective
    (shape : ShapeCode)
    (hinj : RawNumericPhysicalPortRowsInjective
      (RawShapeCode.ofShapeCode shape)) :
    ∀ vertex, Function.Injective (shape.portFlag vertex) := by
  intro vertex first second heq
  have hrow :
      ((List.ofFn (shape.portFlag vertex)).map Fin.val).Nodup := by
    have hmem :
        (List.ofFn (shape.portFlag vertex)).map Fin.val ∈
          (RawShapeCode.ofShapeCode shape).portFlag := by
      simp [RawShapeCode.ofShapeCode]
    exact hinj _ hmem
  rw [List.map_ofFn] at hrow
  have hfun := List.nodup_ofFn.mp hrow
  exact hfun (congrArg Fin.val heq)

private theorem rawAttachmentCoverage_implies_portFlag_complete
    (shape : ShapeCode)
    (hcoverage : RawNumericPhysicalAttachmentCoverage
      (RawShapeCode.ofShapeCode shape)) :
    ∀ vertex flag, shape.attach flag = Sum.inl vertex →
      ∃ port, shape.portFlag vertex port = flag := by
  intro vertex flag hattach
  let raw := RawShapeCode.ofShapeCode shape
  have hflag : flag.val < raw.attach.length := by
    simp [raw]
  have hentry :
      (flag.val, raw.attach[flag.val]) ∈
        raw.attach.mapIdx
          (fun index attachment => (index, attachment)) := by
    exact List.mem_mapIdx.mpr ⟨flag.val, hflag, rfl⟩
  have hcovered := hcoverage.2 _ hentry
  have hraw : raw.attach[flag.val] =
      RawShapeCode.attachmentCode (shape.attach flag) := by
    simp [raw, RawShapeCode.ofShapeCode]
  rw [hraw, hattach] at hcovered
  have hv : vertex.val < raw.portFlag.length := by
    simp [raw]
  have hmem : flag.val ∈ raw.portFlag[vertex.val]'hv := by
    simpa [NumericRawAttachmentCovered,
      RawShapeCode.attachmentCode] using hcovered
  have hrow : raw.portFlag[vertex.val]'hv =
      (List.ofFn (shape.portFlag vertex)).map Fin.val := by
    simp [raw, RawShapeCode.ofShapeCode]
  rw [hrow, List.map_ofFn] at hmem
  obtain ⟨port, hport⟩ := List.mem_ofFn.mp hmem
  exact ⟨port, Fin.ext hport⟩

/-- The independent raw pairing validator recovers the two typed pairing
clauses on the exact typed-to-raw encoding. -/
theorem shapePairing_of_rawNumericPhysicalPairingValid
    (shape : ShapeCode)
    (hvalid : RawNumericPhysicalPairingValid
      (RawShapeCode.ofShapeCode shape)) :
    Function.Involutive shape.pairing ∧
      (∀ flag, shape.pairing flag ≠ flag) := by
  let raw := RawShapeCode.ofShapeCode shape
  have hentry (flag : Fin shape.flag_count) :
      NumericPhysicalPairingEntryValid raw.pairing
        flag.val (shape.pairing flag).val := by
    have hf : flag.val < raw.pairing.length := by
      simp [raw]
    have hm :
        (flag.val, raw.pairing[flag.val]) ∈
          raw.pairing.mapIdx
            (fun index partner => (index, partner)) := by
      exact List.mem_mapIdx.mpr ⟨flag.val, hf, rfl⟩
    have h := hvalid.2 _ hm
    simpa [raw, RawShapeCode.ofShapeCode,
      NumericPhysicalPairingEntryValid] using h
  constructor
  · intro flag
    have h := (hentry flag).2.2
    apply Fin.ext
    simpa [raw, RawShapeCode.ofShapeCode] using h
  · intro flag heq
    have h := (hentry flag).2.1
    exact h (congrArg Fin.val heq)

/-- On a typed closed shape, the raw closed-incidence checks recover all
vertex and boundary incidence clauses of `WellFormed`. Pairing is supplied
by the independent pairing checker. The raw checker explicitly validates
local row sizes and attachment index ranges before this converse is used. -/
theorem shapeWellFormed_of_rawClosedIncidenceValid
    (shape : ShapeCode)
    (hvalid : RawNumericPhysicalClosedIncidenceValid
      (RawShapeCode.ofShapeCode shape))
    (hpair : Function.Involutive shape.pairing)
    (hfixed : ∀ flag, shape.pairing flag ≠ flag) :
    shape.WellFormed := by
  rcases hvalid with ⟨⟨hclosed, _⟩, ⟨_, hinj⟩,
    ⟨hcoverage, howner⟩⟩
  refine {
    pairing_involutive := hpair
    pairing_fixedPointFree := hfixed
    attach_portFlag := rawClosedOwner_implies_attach_portFlag
      shape howner
    portFlag_injective := rawPortInjective_implies_portFlag_injective
      shape hinj
    portFlag_complete := rawAttachmentCoverage_implies_portFlag_complete
      shape hcoverage
    attach_boundaryFlag := ?_
    boundaryFlag_complete := ?_ }
  · intro boundary
    exact Fin.elim0 (hclosed ▸ boundary)
  · intro boundary
    exact Fin.elim0 (hclosed ▸ boundary)

/-- Together, the two finite raw validators exactly certify structural
well-formedness of a typed closed shape. The input is already a typed
`ShapeCode`; parsing arbitrary raw tables remains a separate decoder step. -/
theorem shapeWellFormed_of_rawClosedChecks
    (shape : ShapeCode)
    (hinc : RawNumericPhysicalClosedIncidenceValid
      (RawShapeCode.ofShapeCode shape))
    (hpair : RawNumericPhysicalPairingValid
      (RawShapeCode.ofShapeCode shape)) :
    shape.WellFormed := by
  obtain ⟨hinvolutive, hfixed⟩ :=
    shapePairing_of_rawNumericPhysicalPairingValid shape hpair
  exact shapeWellFormed_of_rawClosedIncidenceValid shape hinc
    hinvolutive hfixed

/-- The two finite raw checkers together recognize exactly the structural
well-formedness of an already typed closed shape. This checks the official
raw-backed labelled-code bits; it does not parse arbitrary malformed byte
strings into a typed code. -/
noncomputable def mixedNumericPhysicalCodeClosedWellFormedProgram :
    Program (LabelledCode (fun _ => ℕ)) Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) boolBitEncoding :=
  numericRawBoolAndProgram.comp
    (mixedNumericPhysicalCodeRawClosedIncidenceProgram.fanout
      mixedNumericPhysicalCodePairingProgram)

/-- The closed well-formedness program checks a labelled code. -/
@[simp] theorem mixedNumericPhysicalCodeClosedWellFormedProgram_run
    (code : LabelledCode (fun _ => ℕ)) :
    mixedNumericPhysicalCodeClosedWellFormedProgram.run code =
      decide (code.shape.WellFormed ∧
        code.shape.boundaryCount = 0) := by
  change
    (decide (RawNumericPhysicalClosedIncidenceValid
      (RawShapeCode.ofShapeCode code.shape)) &&
      decide (RawNumericPhysicalPairingValid
        (RawShapeCode.ofShapeCode code.shape))) = _
  have heq :
      RawNumericPhysicalClosedIncidenceValid
          (RawShapeCode.ofShapeCode code.shape) ∧
        RawNumericPhysicalPairingValid
          (RawShapeCode.ofShapeCode code.shape) ↔
      code.shape.WellFormed ∧ code.shape.boundaryCount = 0 := by
    constructor
    · rintro ⟨hinc, hpair⟩
      exact ⟨shapeWellFormed_of_rawClosedChecks code.shape hinc hpair,
        hinc.1.1⟩
    · rintro ⟨hwell, hclosed⟩
      exact ⟨rawNumericPhysicalClosedIncidenceValid_of_shapeWellFormed
        code.shape hwell hclosed,
        rawNumericPhysicalPairingValid_of_shapeWellFormed
          code.shape hwell⟩
  calc
    _ = decide (RawNumericPhysicalClosedIncidenceValid
          (RawShapeCode.ofShapeCode code.shape) ∧
        RawNumericPhysicalPairingValid
          (RawShapeCode.ofShapeCode code.shape)) := by simp
    _ = _ := Bool.decide_congr heq

end SymPlGH.Bridge
