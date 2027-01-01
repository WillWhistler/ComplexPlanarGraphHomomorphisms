module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordNumericProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordValue

/-!
# Reusing one fixed binary double-one label

The pair-chord numeric writer accepts a fixed label. Repeated
adjacent flips must use that same label: appending one signature to
the language per flip would change the problem's fixed palette.
This module checks the literal RawCode against a language already
containing the scaled double-one table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

/-- A pair chord can append a right row carrying an *existing* binary
label. The same physical incidence and planarity certificate are used
at every invocation. -/
theorem caiFuDoubleOneExistingLabel_codeValid
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (sites : PairChordSelectedRows input.val)
    (hplane : sites.rawCode.IsPlane)
    (scalar : F)
    (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    CaiFuEQcRawCodeValid right
      (caiFuDoubleOnePairChordCode input.val sites
        binaryLabel.val) := by
  classical
  let base := input.val
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    rw [caiFuDoubleOnePairChordCode_right] at hrow
    rcases List.mem_append.mp hrow with hOld | hNew
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hOld
      change (Row.mapEdges (pairChordOldEdge base) old).Valid right
      rw [Row.valid_mapEdges]
      exact input.property.rightValid old hold
    · have hnew : row =
          { label := binaryLabel.val,
            ports := [pairChordFirstEdge base,
              pairChordSecondEdge base] } := by
        rcases List.mem_cons.mp hNew with heq | hempty
        · exact heq
        · cases hempty
      subst row
      refine ⟨binaryLabel.isLt, ?_⟩
      rw [htable]
      rfl
  · intro edge
    change (sidePorts (sites.rawCode.mapRowLabels
        (fun row => row.label)
        (fun row => if row.ports =
          [pairChordFirstEdge base, pairChordSecondEdge base]
          then binaryLabel.val else row.label)).left).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_left]
    exact sites.leftIncidence input.property.leftOnce edge
  · intro edge
    change (sidePorts (sites.rawCode.mapRowLabels
        (fun row => row.label)
        (fun row => if row.ports =
          [pairChordFirstEdge base, pairChordSecondEdge base]
          then binaryLabel.val else row.label)).right).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_right]
    exact sites.rightIncidence input.property.rightOnce edge
  · exact sites.rawCode.isPlane_mapRowLabels _ _ hplane

/-- The certified output remains in the same finite right language. -/
noncomputable def caiFuDoubleOneExistingLabelSource
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (sites : PairChordSelectedRows input.val)
    (hplane : sites.rawCode.IsPlane)
    (scalar : F)
    (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    CaiFuEQcRawSource right :=
  ⟨caiFuDoubleOnePairChordCode input.val sites binaryLabel.val,
    caiFuDoubleOneExistingLabel_codeValid right input sites hplane
      scalar binaryLabel htable⟩

/-- The lower-level standard-TM2 writer already prints the exact
fixed-label output code; only its typed certificate was missing. -/
theorem caiFuDoubleOneExistingLabel_source_word
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (sites : PairChordSelectedRows input.val)
    (hplane : sites.rawCode.IsPlane)
    (scalar : F)
    (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    (caiFuDoubleOnePairChordWordProgram binaryLabel.val).run
      (input.val, (sites.firstRow.val,
        (sites.firstPort.val,
          (sites.secondRow.val, sites.secondPort.val)))) =
      encodeRawCode
        (caiFuDoubleOneExistingLabelSource right input sites
          hplane scalar binaryLabel htable).val := by
  exact caiFuDoubleOnePairChordWordProgram_exact
    input.val sites binaryLabel.val

/-- The appended binary row evaluates the same with the old named
label as with the fresh label in the auxiliary enlarged language. -/
theorem caiFuDoubleOneExistingLabel_newRow_value
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (base : RawCode) (scalar : F)
    (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (assignment : Fin (base.edgeCount + 2) → Fin 2) :
    rowValue right assignment
      ({ label := binaryLabel.val,
         ports := [pairChordFirstEdge base,
           pairChordSecondEdge base] } : Row (base.edgeCount + 2)) =
      if assignment (pairChordFirstEdge base) = 1 ∧
          assignment (pairChordSecondEdge base) = 1
        then scalar else 0 := by
  let row : Row (base.edgeCount + 2) :=
    { label := binaryLabel.val,
      ports := [pairChordFirstEdge base, pairChordSecondEdge base] }
  let evaluate (s : Statement.Signature F 2) : F :=
    if h : row.ports.length = s.arity then
      s.table (fun port => assignment
        (row.ports.get ⟨port.val, by simp [h, port.isLt]⟩))
    else 0
  have heval : rowValue right assignment row =
      evaluate (caiFuScaledDoubleOneSignature scalar) := by
    rw [rowValue, dite_eq_left binaryLabel.isLt]
    exact congrArg evaluate htable
  rw [heval]
  simp [evaluate, row, caiFuScaledDoubleOneSignature]

/-- All old rows and the one new binary row have identical values
under the fixed label and the auxiliary fresh-label presentation. -/
theorem caiFuDoubleOneExistingLabel_rightProduct_eq_fresh
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (base : RawCode) (sites : PairChordSelectedRows base)
    (hvalid : ∀ row ∈ base.right, row.Valid right)
    (scalar : F)
    (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (assignment : Fin (base.edgeCount + 2) → Fin 2) :
    ((caiFuDoubleOnePairChordCode base sites binaryLabel.val).right.map
      (rowValue right assignment)).prod =
    ((caiFuDoubleOnePairChordCode base sites right.length).right.map
      (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
        assignment)).prod := by
  rw [caiFuDoubleOnePairChordCode_right,
    caiFuDoubleOnePairChordCode_right]
  change
    ((base.right.map (Row.mapEdges (pairChordOldEdge base)) ++
      [({ label := binaryLabel.val,
          ports := [pairChordFirstEdge base,
            pairChordSecondEdge base] } : Row (base.edgeCount + 2))]).map
        (rowValue right assignment)).prod =
    ((base.right.map (Row.mapEdges (pairChordOldEdge base)) ++
      [({ label := right.length,
          ports := [pairChordFirstEdge base,
            pairChordSecondEdge base] } : Row (base.edgeCount + 2))]).map
        (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
          assignment)).prod
  simp only [List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  have hprefix :
      ((base.right.map (Row.mapEdges (pairChordOldEdge base))).map
        (rowValue right assignment)).prod =
      ((base.right.map (Row.mapEdges (pairChordOldEdge base))).map
        (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
          assignment)).prod := by
    congr 1
    apply List.map_congr_left
    intro old hold
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hold
    exact (rowValue_append right
      [caiFuScaledDoubleOneSignature scalar] assignment
      (row.mapEdges (pairChordOldEdge base))
      ((Row.valid_mapEdges right (pairChordOldEdge base) row).2
        (hvalid row hrow))).symm
  rw [hprefix, caiFuDoubleOneExistingLabel_newRow_value
    right base scalar binaryLabel htable assignment,
    caiFuPairChordNewRightRow_value]

end SymPlGH.Bridge
