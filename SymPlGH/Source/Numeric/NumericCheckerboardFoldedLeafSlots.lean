module

public import SymPlGH.Source.Checkerboard.CheckerboardFoldedLeafIncidences
public import SymPlGH.Source.Numeric.NumericCheckerboardPhysicalBranch

/-!
# Costed original addresses of a folded white leaf

At the selected leaf dart, read its mate and its next tip slot.
The successor of the other mate is the base exit. Equality with
the entry slot detects the two-corner terminal host.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

/-- Entry, tip, exit and the terminal bit. All three addresses
name slots in the original input. -/
abbrev NumericFoldedLeafSlots := ℕ × (ℕ × (ℕ × Bool))

abbrev N_numericCheckerboardFoldedLeafSlots := natBitEncoding
abbrev NumericCheckerboardFoldedLeafSlots.B := boolBitEncoding
open NumericCheckerboardFoldedLeafSlots
abbrev NumericCheckerboardFoldedLeafSlots.Row := listBitEncoding N_numericCheckerboardFoldedLeafSlots
abbrev NumericCheckerboardFoldedLeafSlots.Map := numericCheckerboardMapBits
abbrev NumericCheckerboardFoldedLeafSlots.Cut := numericDegreeTwoUpdateBits
abbrev NumericCheckerboardFoldedLeafSlots.Input := prodBitEncoding Cut N_numericCheckerboardFoldedLeafSlots

/-- The bit encoding of the slots of a folded leaf. -/
def numericFoldedLeafSlotsBits : BitEncoding NumericFoldedLeafSlots :=
  prodBitEncoding N_numericCheckerboardFoldedLeafSlots (prodBitEncoding N_numericCheckerboardFoldedLeafSlots (prodBitEncoding N_numericCheckerboardFoldedLeafSlots B))

/-- Scan the live rotation and mate rows and emit the folded
host slots using the current-to-original crosswalk. -/
noncomputable def numericFoldedLeafSlotsProgram :
    Program (NumericDegreeTwoUpdate × ℕ) NumericFoldedLeafSlots Input numericFoldedLeafSlotsBits := by
  let cut := projectFirst Cut N_numericCheckerboardFoldedLeafSlots
  let dart := projectSecond Cut N_numericCheckerboardFoldedLeafSlots
  let names := (projectFirst Row (prodBitEncoding Map N_numericCheckerboardFoldedLeafSlots)).comp cut
  let map := ((projectFirst Map N_numericCheckerboardFoldedLeafSlots).comp (projectSecond Row (prodBitEncoding Map N_numericCheckerboardFoldedLeafSlots))).comp cut
  let rotation := (projectFirst Row Row).comp map
  let mate := (projectSecond Row Row).comp map
  let lookup (row : Program _ (List ℕ) Input Row) (index : Program _ ℕ Input N_numericCheckerboardFoldedLeafSlots) :=
    (selectFramedListGetD N_numericCheckerboardFoldedLeafSlots 0).comp (index.fanout row)
  let base := lookup mate dart
  let tip := lookup rotation dart
  let exit := lookup rotation (lookup mate tip)
  let terminal := equal.comp (exit.fanout base)
  exact (lookup names base).fanout ((lookup names tip).fanout ((lookup names exit).fanout terminal))

/-- The folded leaf slots program reads the original addresses at the leaf. -/
theorem numericFoldedLeafSlotsProgram_run (cut : NumericDegreeTwoUpdate) (dart : ℕ) :
    let lookup (row : List ℕ) (i : ℕ) := row[i]?.getD 0
    let rotation := lookup cut.2.1.1
    let mate := lookup cut.2.1.2
    let name := lookup cut.1
    let base := mate dart
    let tip := rotation dart
    let exit := rotation (mate tip)
    numericFoldedLeafSlotsProgram.run (cut,dart) =
      (name base,name tip,name exit,decide (exit = base)) := by
  simp only [numericFoldedLeafSlotsProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,selectFramedListGetD_run,equal_run]

namespace PermutationSystem.LeafCut

variable {n : ℕ} {S : PermutationSystem (Fin n)} (M : S.LeafCut)

open Equiv Equiv.Perm

/-- The clocked slot lookup finds the actual distinct exit or
the identical terminal entry. The cut's crosswalk, rather than
a new numbering of the host, supplies the output addresses. -/
theorem numericFoldedLeafSlots_correct (names : List ℕ) (old : Fin n → ℕ)
    (exactName : ∀ d : Fin n, names[d.val]?.getD 0 = old d) :
    numericFoldedLeafSlotsProgram.run ((names,(S.numericCheckerboardMap,M.root.val)),M.dart.val) =
      (old M.firstMate,old M.nextDart,old ((S.left * S.right) ((S.left * S.right) M.firstMate)),
        decide (M.afterDisk.left M.attachment = M.attachment)) := by
  rw [numericFoldedLeafSlotsProgram_run]
  simp only [numericCheckerboardMap,numericSuccessorTable_getD,exactName,Fin.val_inj,
    M.foldedLeaf_hostSteps.1,M.foldedLeaf_hostSteps.2]
  have terminal : S.left M.secondMate = M.firstMate ↔ M.afterDisk.left M.attachment = M.attachment := by
    change S.left M.secondMate = M.attachment.val ↔ _
    rw [← M.attachment_next]
    exact Subtype.val_inj
  change (_, _, _, decide (S.left M.secondMate = M.firstMate)) = _
  simp only [terminal]

end PermutationSystem.LeafCut
end SymPlGH.Source
