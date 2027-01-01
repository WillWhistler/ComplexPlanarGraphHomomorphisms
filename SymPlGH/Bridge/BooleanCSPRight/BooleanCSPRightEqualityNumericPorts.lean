module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSpliceCode
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment

/-!
# Numeric port rows for a right equality contraction

The two removed edge IDs form a consecutive block. The writer skips
those IDs, shifts all later edge IDs by two, and preserves the order
of every surviving port. A selected-row cut rotates the full cyclic
word before deleting either edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPRightEqualityNumericPorts := natBitEncoding
abbrev LN_booleanCSPRightEqualityNumericPorts := listBitEncoding N_booleanCSPRightEqualityNumericPorts
abbrev Pair_booleanCSPRightEqualityNumericPorts := prodBitEncoding N_booleanCSPRightEqualityNumericPorts N_booleanCSPRightEqualityNumericPorts
abbrev BooleanCSPRightEqualityNumericPorts.PortInput := prodBitEncoding N_booleanCSPRightEqualityNumericPorts LN_booleanCSPRightEqualityNumericPorts
open BooleanCSPRightEqualityNumericPorts
abbrev BooleanCSPRightEqualityNumericPorts.CutInput := prodBitEncoding N_booleanCSPRightEqualityNumericPorts PortInput

def numericRightEqualitySurvivingPort (start edge : ℕ) : List ℕ :=
  if edge < start then [edge]
  else if start + 1 < edge then [edge - 2]
  else []

noncomputable def numericRightEqualitySurvivingPortProgram :
    Program (ℕ × ℕ) (List ℕ) Pair_booleanCSPRightEqualityNumericPorts LN_booleanCSPRightEqualityNumericPorts := by
  let start := projectFirst N_booleanCSPRightEqualityNumericPorts N_booleanCSPRightEqualityNumericPorts
  let edge := projectSecond N_booleanCSPRightEqualityNumericPorts N_booleanCSPRightEqualityNumericPorts
  let before := lessThan.comp (edge.fanout start)
  let after := lessThan.comp ((successor.comp start).fanout edge)
  let old := (singletonFramedList N_booleanCSPRightEqualityNumericPorts).comp edge
  let shifted := (singletonFramedList N_booleanCSPRightEqualityNumericPorts).comp
    (subtract.comp (edge.fanout (constant Pair_booleanCSPRightEqualityNumericPorts N_booleanCSPRightEqualityNumericPorts 2)))
  let removed := constant Pair_booleanCSPRightEqualityNumericPorts LN_booleanCSPRightEqualityNumericPorts []
  let remaining := (selectByBool LN_booleanCSPRightEqualityNumericPorts).comp (after.fanout (shifted.fanout removed))
  exact (selectByBool LN_booleanCSPRightEqualityNumericPorts).comp (before.fanout (old.fanout remaining))

@[simp] theorem numericRightEqualitySurvivingPortProgram_run (start edge : ℕ) :
    numericRightEqualitySurvivingPortProgram.run (start, edge) =
      numericRightEqualitySurvivingPort start edge := by
  simp [numericRightEqualitySurvivingPortProgram, numericRightEqualitySurvivingPort]

/-- Delete and renumber the literal port list of a row. -/
noncomputable def rightEqualityNumericSurvivingPortsProgram :
    Program (ℕ × List ℕ) (List ℕ) PortInput LN_booleanCSPRightEqualityNumericPorts :=
  (flattenFramedList N_booleanCSPRightEqualityNumericPorts).comp (retainedWordRow numericRightEqualitySurvivingPortProgram)

/-- The surviving ports program renames the surviving ports. -/
@[simp] theorem rightEqualityNumericSurvivingPortsProgram_run (start : ℕ) (ports : List ℕ) :
    rightEqualityNumericSurvivingPortsProgram.run (start, ports) =
      ports.flatMap (numericRightEqualitySurvivingPort start) := by
  simp only [rightEqualityNumericSurvivingPortsProgram, Program.comp_run, flattenFramedList_run,
    retainedWordRow_run, numericRightEqualitySurvivingPortProgram_run]
  induction ports with
  | nil => rfl
  | cons edge tail ih => simp [ih]

/-- On bounded ports the numeric writer exactly erases the same two
physical edges and has the same survivor IDs as the typed code. -/
theorem rightEqualityNumericSurvivingPortsProgram_checked
    {edgeCount : ℕ} (start : ℕ) (binary : start + 1 < edgeCount)
    (ports : List (Fin edgeCount)) :
    rightEqualityNumericSurvivingPortsProgram.run (start, ports.map Fin.val) =
      (rightEqualitySurvivingPorts edgeCount start binary ports).map Fin.val := by
  simp only [rightEqualityNumericSurvivingPortsProgram_run, List.flatMap_map]
  induction ports with
  | nil => rfl
  | cons edge tail ih =>
      rw [List.flatMap_cons, rightEqualitySurvivingPorts, List.filterMap_cons]
      rw [rightEqualitySurvivingPorts] at ih
      rw [ih]
      by_cases before : edge.val < start
      · have live : edge.val ≠ start ∧ edge.val ≠ start + 1 := by omega
        simp [numericRightEqualitySurvivingPort, rightEqualitySurvivingPort, live,
          rightEqualityNewEdge, before]
      · by_cases after : start + 1 < edge.val
        · have live : edge.val ≠ start ∧ edge.val ≠ start + 1 := by omega
          simp [numericRightEqualitySurvivingPort, rightEqualitySurvivingPort, live,
            rightEqualityNewEdge, before, after]
        · have removed : ¬ (edge.val ≠ start ∧ edge.val ≠ start + 1) := by omega
          simp [numericRightEqualitySurvivingPort, rightEqualitySurvivingPort, removed, before, after]

noncomputable def rightEqualityNumericRotateAfterProgram :
    Program (ℕ × List ℕ) (List ℕ) PortInput LN_booleanCSPRightEqualityNumericPorts := by
  let ports := projectSecond N_booleanCSPRightEqualityNumericPorts LN_booleanCSPRightEqualityNumericPorts
  let length := (lengthFramedList N_booleanCSPRightEqualityNumericPorts).comp ports
  let offset := successor.comp (firstIndexFramedList N_booleanCSPRightEqualityNumericPorts)
  let modLength := (projectSecond N_booleanCSPRightEqualityNumericPorts N_booleanCSPRightEqualityNumericPorts).comp (naturalDivMod.comp (offset.fanout length))
  let splitInput := modLength.fanout ports
  let head := (takeFramedList N_booleanCSPRightEqualityNumericPorts).comp splitInput
  let tail := (dropVariableFramedList N_booleanCSPRightEqualityNumericPorts).comp splitInput
  let rotated := (appendFramedList N_booleanCSPRightEqualityNumericPorts).comp (tail.fanout head)
  let short := lessThan.comp (length.fanout (constant PortInput N_booleanCSPRightEqualityNumericPorts 2))
  exact (selectByBool LN_booleanCSPRightEqualityNumericPorts).comp (short.fanout (ports.fanout rotated))

@[simp] theorem rightEqualityNumericRotateAfterProgram_run (selected : ℕ) (ports : List ℕ) :
    rightEqualityNumericRotateAfterProgram.run (selected, ports) =
      ports.rotateLeft (ports.idxOf selected + 1) := by
  simp only [rightEqualityNumericRotateAfterProgram, Program.comp_run, Program.fanout_run,
    projectSecond_run, lengthFramedList_run, successor_run, firstIndexFramedList_run,
    naturalDivMod_run, takeFramedList_run, dropVariableFramedList_run, appendFramedList_run,
    constant_run, lessThan_run, selectByBool_run]
  change (if decide (ports.length < 2) then ports else
      ports.drop ((ports.idxOf selected + 1) % ports.length) ++
        ports.take ((ports.idxOf selected + 1) % ports.length)) =
    (if ports.length ≤ 1 then ports else
      ports.drop ((ports.idxOf selected + 1) % ports.length) ++
        ports.take ((ports.idxOf selected + 1) % ports.length))
  simp [show ports.length < 2 ↔ ports.length ≤ 1 from by omega]

/-- Rotate immediately after the requested old edge, then remove the
entire selected two-edge block. -/
noncomputable def rightEqualityNumericCutAfterProgram :
    Program (ℕ × (ℕ × List ℕ)) (List ℕ) CutInput LN_booleanCSPRightEqualityNumericPorts :=
  rightEqualityNumericSurvivingPortsProgram.comp
    ((projectFirst N_booleanCSPRightEqualityNumericPorts PortInput).fanout
      (rightEqualityNumericRotateAfterProgram.comp (projectSecond N_booleanCSPRightEqualityNumericPorts PortInput)))

/-- The costed cut is exactly the list in the printed fused row. -/
theorem rightEqualityNumericCutAfterProgram_checked
    {edgeCount : ℕ} (start : ℕ) (binary : start + 1 < edgeCount)
    (ports : List (Fin edgeCount)) (selected : Fin edgeCount) :
    rightEqualityNumericCutAfterProgram.run (start, (selected.val, ports.map Fin.val)) =
      (rightEqualityCutAfterPort edgeCount start binary ports selected).map Fin.val := by
  simp only [rightEqualityNumericCutAfterProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, rightEqualityNumericRotateAfterProgram_run]
  rw [SymPlGH.Source.idxOf_map_injective Fin.val Fin.val_injective]
  let offset := ports.idxOf selected + 1
  have rotate : (ports.map Fin.val).rotateLeft offset = (ports.rotateLeft offset).map Fin.val := by
    change (if (ports.map Fin.val).length ≤ 1 then ports.map Fin.val else
      (ports.map Fin.val).drop (offset % (ports.map Fin.val).length) ++
        (ports.map Fin.val).take (offset % (ports.map Fin.val).length)) =
      (if ports.length ≤ 1 then ports else
        ports.drop (offset % ports.length) ++ ports.take (offset % ports.length)).map Fin.val
    simp only [List.length_map]
    split_ifs <;> simp
  rw [rotate]
  exact rightEqualityNumericSurvivingPortsProgram_checked start binary _

end SymPlGH.Bridge
