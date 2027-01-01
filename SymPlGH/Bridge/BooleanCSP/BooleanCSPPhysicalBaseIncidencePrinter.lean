module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceBaseCode
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeSerializer
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical Boolean CSP base-incidence printer

The source word contains a numeric CSP instance and one physically framed
cyclic list of occurrence IDs per variable. Constraint-port IDs are printed
from the positions of the actual ordered scope entries. The result has
dummy geometry labels and is only the base incidence code; a fixed-palette
query needs its own physical signature labels and gadget construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPhysicalBaseIncidencePrinter := natBitEncoding
abbrev L_booleanCSPPhysicalBaseIncidencePrinter := listBitEncoding N_booleanCSPPhysicalBaseIncidencePrinter
abbrev BooleanCSPPhysicalBaseIncidencePrinter.LL := listBitEncoding L_booleanCSPPhysicalBaseIncidencePrinter
open BooleanCSPPhysicalBaseIncidencePrinter
private abbrev C := RawConstraint.bitEncoding
abbrev Input_booleanCSPPhysicalBaseIncidencePrinter := prodBitEncoding RawInstance.complexityBitEncoding LL

private theorem splitLengths_range'_rowMajor
    (lengths : List ℕ) (start : ℕ) :
    lengths.splitLengths (List.range' start lengths.sum) =
      lengths.mapIdx (fun index count =>
        List.range' (start + (lengths.take index).sum) count) := by
  induction lengths generalizing start with
  | nil => simp
  | cons count counts ih =>
      simp only [List.sum_cons, List.splitLengths_cons]
      rw [List.take_range'_of_length_ge (by omega : count ≤ count + counts.sum)]
      rw [List.drop_range']
      simp only [Nat.mul_one, Nat.add_comm start count,
        Nat.add_sub_cancel_left]
      simp [List.mapIdx_cons, ih, List.take_succ_cons,
        add_assoc, add_left_comm]

private theorem sum_take_ofFn_fin
    {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    ((List.ofFn f).take i.val).sum =
      ∑ j : Fin i.val, f (Fin.castLE i.isLt.le j) := by
  rw [List.sum_take_ofFn]
  let e : Fin i.val ≃ {j : Fin n // j.val < i.val} := {
    toFun j := ⟨Fin.castLE i.isLt.le j, j.isLt⟩
    invFun j := ⟨j.1.val, j.2⟩
    left_inv j := by ext; rfl
    right_inv j := by ext; rfl }
  have hsum := Fintype.sum_equiv e
    (fun j : Fin i.val => f (Fin.castLE i.isLt.le j))
    (fun j : {j : Fin n // j.val < i.val} => f j.1)
    (fun _ => rfl)
  rw [← Finset.sum_subtype_eq_sum_filter]
  simpa using hsum.symm

private theorem splitLengths_range_finSigma (lengths : List ℕ) :
    lengths.splitLengths (List.range lengths.sum) =
      List.ofFn (fun row : Fin lengths.length =>
        List.ofFn (fun port : Fin (lengths.get row) =>
          (finSigmaFinEquiv ⟨row, port⟩).val)) := by
  rw [List.range_eq_range']
  rw [splitLengths_range'_rowMajor]
  rw [List.mapIdx_eq_ofFn]
  congr 1
  funext row
  rw [List.range'_eq_map_range]
  simp only [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  rw [List.map_map]
  congr 1
  funext port
  simp only [Function.comp_apply, zero_add, finSigmaFinEquiv_apply]
  have hprefix := sum_take_ofFn_fin lengths.get row
  rw [List.ofFn_get] at hprefix
  rw [hprefix]

private theorem finCongr_symm_val {n m : ℕ} (h : n = m) (i : Fin m) :
    ((finCongr h).symm i).val = i.val := by
  simp [finCongr_symm, finCongr_apply]

/-- The physically encoded source includes the complete numeric CSP and
the cyclic occurrence order at every variable, including isolated ones. -/
abbrev PhysicalBooleanCSPBaseIncidence := RawInstance × List (List ℕ)

/-- Public bit encoding of the complete physical base-incidence source. -/
abbrev physicalBooleanCSPBaseIncidenceBitEncoding :
    BitEncoding PhysicalBooleanCSPBaseIncidence := Input_booleanCSPPhysicalBaseIncidencePrinter

/-- Port counts are obtained from the framed scopes, without expanding
an untrusted binary length. -/
noncomputable def rawInstanceScopeLengthsProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding L_booleanCSPPhysicalBaseIncidencePrinter :=
  (mapFramedList (lengthFramedList N_booleanCSPPhysicalBaseIncidencePrinter)).comp
    ((mapFramedList RawConstraint.scopeProgram).comp
      RawInstance.constraintsFrameProgram)

/-- The scope lengths program lists the scope length of each constraint. -/
@[simp] theorem rawInstanceScopeLengthsProgram_run (code : RawInstance) :
    rawInstanceScopeLengthsProgram.run code =
      code.constraints.map (fun item => item.scope.length) := by
  simp [rawInstanceScopeLengthsProgram]

/-- Number every actual scope entry in constraint-port order. -/
noncomputable def rawInstanceOccurrenceIDsProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding L_booleanCSPPhysicalBaseIncidencePrinter :=
  (mapFramedList (projectFirst N_booleanCSPPhysicalBaseIncidencePrinter N_booleanCSPPhysicalBaseIncidencePrinter)).comp
    ((enumerateFramedList N_booleanCSPPhysicalBaseIncidencePrinter).comp
      RawInstance.scopeOccurrenceRowProgram)

/-- The occurrence identifiers program lists the identifiers `0, …, n - 1` of all `n` scope entries
    of the instance. -/
@[simp] theorem rawInstanceOccurrenceIDsProgram_run (code : RawInstance) :
    rawInstanceOccurrenceIDsProgram.run code =
      List.range code.scopeEntryCount := by
  simp [rawInstanceOccurrenceIDsProgram,
    RawInstance.scopeOccurrenceRow, RawInstance.scopeEntryCount,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    Function.comp_def, projectFirst]

/-- Split the physical occurrence IDs at the physical constraint frames. -/
noncomputable def rawInstanceConstraintPortIDsProgram :
    Program RawInstance (List (List ℕ))
      RawInstance.complexityBitEncoding LL :=
  (splitLengthsFramedList N_booleanCSPPhysicalBaseIncidencePrinter).comp
    (rawInstanceScopeLengthsProgram.fanout
      rawInstanceOccurrenceIDsProgram)

/-- The port identifiers program splits `0, 1, …` (one per scope entry) into consecutive blocks,
    one per constraint, of length the constraint's scope length. -/
@[simp] theorem rawInstanceConstraintPortIDsProgram_run (code : RawInstance) :
    rawInstanceConstraintPortIDsProgram.run code =
      (code.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range code.scopeEntryCount) := by
  simp [rawInstanceConstraintPortIDsProgram]

/-- Attach dummy geometry labels to every physically printed port row. -/
noncomputable def zeroLabelPortRowsProgram :
    Program (List (List ℕ)) (List NumericRow)
      LL (listBitEncoding numericRowBitEncoding) :=
  mapFramedList
    ((constant L_booleanCSPPhysicalBaseIncidencePrinter N_booleanCSPPhysicalBaseIncidencePrinter 0).fanout (Program.identity L_booleanCSPPhysicalBaseIncidencePrinter))

/-- The zero label program pairs each port row with the label `0`. -/
@[simp] theorem zeroLabelPortRowsProgram_run (rows : List (List ℕ)) :
    zeroLabelPortRowsProgram.run rows = rows.map (fun row => (0, row)) := by
  simp [zeroLabelPortRowsProgram]

/-- Complete proof-free base incidence code from the paid source. -/
noncomputable def physicalBooleanCSPBaseNumericProgram :
    Program PhysicalBooleanCSPBaseIncidence NumericCode
      Input_booleanCSPPhysicalBaseIncidencePrinter numericCodeBitEncoding := by
  let source : Program PhysicalBooleanCSPBaseIncidence RawInstance
      Input_booleanCSPPhysicalBaseIncidencePrinter RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding LL
  let rotations : Program PhysicalBooleanCSPBaseIncidence (List (List ℕ))
      Input_booleanCSPPhysicalBaseIncidencePrinter LL :=
    projectSecond RawInstance.complexityBitEncoding LL
  let count :=
    (lengthFramedList N_booleanCSPPhysicalBaseIncidencePrinter).comp
      (RawInstance.scopeOccurrenceRowProgram.comp source)
  let left := zeroLabelPortRowsProgram.comp rotations
  let right := zeroLabelPortRowsProgram.comp
    (rawInstanceConstraintPortIDsProgram.comp source)
  exact count.fanout (left.fanout right)

/-- The base incidence program prints the edge count and the numeric left and right rows of the
    base incidence code. -/
@[simp] theorem physicalBooleanCSPBaseNumericProgram_run
    (input : PhysicalBooleanCSPBaseIncidence) :
    physicalBooleanCSPBaseNumericProgram.run input =
      (input.1.scopeEntryCount,
        (input.2.map (fun row => (0, row)),
          ((input.1.constraints.map (fun item => item.scope.length)).splitLengths
            (List.range input.1.scopeEntryCount)).map
              (fun row => (0, row)))) := by
  rcases input with ⟨code, rotations⟩
  simp [physicalBooleanCSPBaseNumericProgram,
    RawInstance.scopeOccurrenceRow, RawInstance.scopeEntryCount]

/-- A standard TM2 prints the exact official raw-code word, provided the
physical source satisfies the semantic incidence-order checks below. -/
noncomputable def physicalBooleanCSPBaseWordProgram :
    Program PhysicalBooleanCSPBaseIncidence (List Alphabet)
      Input_booleanCSPPhysicalBaseIncidencePrinter alphabetWordBitEncoding :=
  numericRawCodeSerializerProgram.comp
    physicalBooleanCSPBaseNumericProgram

/-- Exact physical checks relating the supplied source and variable
rotations to a semantic occurrence numbering. The CSP code must be checked
against its language separately; the planar embedding is a separate
geometric certificate. -/
structure PhysicalBooleanCSPBaseIncidence.Matches
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (input : PhysicalBooleanCSPBaseIncidence) : Prop where
  edgeCount :
    input.1.scopeEntryCount = (numbering.rawCode problem).edgeCount
  variableRows :
    input.2 =
      (numbering.rawCode problem).left.map
        (fun row => row.ports.map Fin.val)
  constraintRows :
    (input.1.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range input.1.scopeEntryCount) =
      (numbering.rawCode problem).right.map
        (fun row => row.ports.map Fin.val)

/-- Under the explicit physical source checks, the finite TM2 prints
exactly the official word of the semantic base incidence code. -/
theorem physicalBooleanCSPBaseWordProgram_exact
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (input : PhysicalBooleanCSPBaseIncidence)
    (hmatch : input.Matches problem numbering) :
    physicalBooleanCSPBaseWordProgram.run input =
      encodeRawCode (numbering.rawCode problem) := by
  have hnumeric :
      physicalBooleanCSPBaseNumericProgram.run input =
        (numbering.rawCode problem).toNumeric := by
    rw [physicalBooleanCSPBaseNumericProgram_run]
    rcases input with ⟨code, rotations⟩
    rcases hmatch with ⟨hedge, hleft, hright⟩
    simp only at hedge hleft hright
    have hleftNumeric :
        rotations.map (fun row => (0, row)) =
          (numbering.rawCode problem).left.map Row.toNumeric := by
      rw [hleft]
      simp only [BooleanCSPIncidenceCodeOrder.rawCode,
        List.map_ofFn]
      congr 1
    have hrightNumeric :
        ((code.constraints.map (fun item => item.scope.length)).splitLengths
          (List.range code.scopeEntryCount)).map (fun row => (0, row)) =
          (numbering.rawCode problem).right.map Row.toNumeric := by
      rw [hright]
      simp only [BooleanCSPIncidenceCodeOrder.rawCode,
        List.map_ofFn]
      congr 1
    change
      (code.scopeEntryCount,
        (rotations.map (fun row => (0, row)),
          ((code.constraints.map (fun item => item.scope.length)).splitLengths
            (List.range code.scopeEntryCount)).map (fun row => (0, row)))) = _
    rw [hleftNumeric, hrightNumeric, hedge]
    rfl
  change numericRawCodeStatementWord
      (physicalBooleanCSPBaseNumericProgram.run input) = _
  rw [hnumeric]
  exact numericRawCodeStatementWord_toNumeric _

/-- For a validated numeric CSP, every base-incidence edge is paid for
by one literal scope entry in the public source word. -/
theorem rawInstance_scopeEntryCount_eq_baseEdgeCount
    {R : Type} [CommSemiring R]
    (language : WeightedLanguage R 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    code.scopeEntryCount =
      (numbering.rawCode
        (code.denoteWeighted language hwell)).edgeCount := by
  rw [numbering.edgeCount]
  change code.scopeEntryCount =
    ∑ index : Fin code.constraints.length,
      language.arity (code.labelAt hwell index)
  unfold RawInstance.scopeEntryCount
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro index _
  exact (code.constraint_at_well_formed hwell index).scopeLength

/-- Replace an abstract incidence numbering by the literal numeric source
order: variables and constraints keep their `Fin` indices, and each
occurrence receives its position in the flattened ordered scopes. The
local cyclic orders remain the physical geometric resource. -/
noncomputable def rawInstanceRowMajorNumbering
    {R : Type} [CommSemiring R]
    (language : WeightedLanguage R 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell) where
  variableIndex := finCongr (by
    change code.variableCount = Fintype.card (Fin code.variableCount)
    exact (Fintype.card_fin _).symm)
  constraintIndex := finCongr (by
    change code.constraints.length = Fintype.card (Fin code.constraints.length)
    exact (Fintype.card_fin _).symm)
  occurrenceIndex := finSigmaFinEquiv |>.trans (finCongr (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rfl))
  localIndex := numbering.localIndex

private theorem rawInstanceRowMajorNumbering_occurrence_val
    {R : Type} [CommSemiring R]
    (language : WeightedLanguage R 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (port : BooleanOccurrencePort
      (code.denoteWeighted language hwell)) :
    ((rawInstanceRowMajorNumbering language code hwell numbering).occurrenceIndex
      port).val = (finSigmaFinEquiv port).val := by
  have hcard :
      (∑ i : (code.denoteWeighted language hwell).Constraint,
        (code.denoteWeighted language hwell).arity i) =
      Fintype.card (BooleanOccurrencePort
        (code.denoteWeighted language hwell)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  change (finCongr hcard (finSigmaFinEquiv port)).val = _
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Constraint rows printed from the source scopes agree with the
canonical row-major occurrence numbering. -/
theorem rawInstanceRowMajorNumbering_constraintRows
    {R : Type} [CommSemiring R]
    (language : WeightedLanguage R 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    (code.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range code.scopeEntryCount) =
      ((rawInstanceRowMajorNumbering language code hwell numbering).rawCode
        (code.denoteWeighted language hwell)).right.map
          (fun row => row.ports.map Fin.val) := by
  let problem := code.denoteWeighted language hwell
  have hlengths :
      code.constraints.map (fun item => item.scope.length) =
        List.ofFn (fun row : Fin code.constraints.length => problem.arity row) := by
    conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
    rw [List.map_ofFn]
    congr 1
    funext row
    exact (code.constraint_at_well_formed hwell row).scopeLength
  have hcount :
      code.scopeEntryCount =
        (List.ofFn (fun row : Fin code.constraints.length => problem.arity row)).sum := by
    rw [← hlengths]
    rfl
  rw [hlengths, hcount]
  rw [splitLengths_range_finSigma]
  simp only [BooleanCSPIncidenceCodeOrder.rawCode, List.map_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    change code.constraints.length = Fintype.card (Fin code.constraints.length)
    exact (Fintype.card_fin _).symm
  · intro row hleft hright
    simp only [List.getElem_ofFn]
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, Function.comp_apply]
      rw [List.get_ofFn]
      unfold BooleanCSPIncidenceCodeOrder.constraintArity
      change problem.arity ⟨row, by simpa using hleft⟩ =
        problem.arity
          ((rawInstanceRowMajorNumbering language code hwell numbering).constraintIndex.symm
            ⟨row, by simpa using hright⟩)
      congr 1
    · intro port hleftPort hrightPort
      simp only [List.getElem_ofFn, List.getElem_map,
        Function.comp_apply]
      rw [rawInstanceRowMajorNumbering_occurrence_val
        language code hwell numbering]
      have hrowBound : row < code.constraints.length := by
        simpa using hleft
      have hrowEq :
          (rawInstanceRowMajorNumbering language code hwell numbering).constraintIndex.symm
            ⟨row, by simpa using hright⟩ =
          ⟨row, hrowBound⟩ := by
        apply Fin.ext
        exact finCongr_symm_val _ _
      dsimp only [problem, RawInstance.denoteWeighted] at ⊢
      simp only [finSigmaFinEquiv_apply, List.get_ofFn]
      simp [rawInstanceRowMajorNumbering]
      rfl

end SymPlGH.Bridge
