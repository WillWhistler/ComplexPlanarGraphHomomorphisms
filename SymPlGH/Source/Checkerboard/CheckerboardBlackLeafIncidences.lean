module

public import SymPlGH.Source.Checkerboard.CheckerboardLeafSplice

/-!
# The black incidence rows of a two-edge leaf cut

The two deleted black corners are the tip and base incidences
with the same host. Every surviving black corner keeps its old
address, old endpoint and old host successor.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.LeafCut

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D] {S : PermutationSystem D} (M : S.LeafCut)

omit [Fintype D] [DecidableEq D] in
/-- At a black leaf, the next dart and the first mate lie on white faces and the second mate lies
    on a black face. -/
theorem petal_blackFlags (black : M.colouring.faceColour M.dart = true) :
    M.colouring.faceColour M.nextDart = false ∧
      M.colouring.faceColour M.firstMate = false ∧
      M.colouring.faceColour M.secondMate = true := by
  have step : (S.left * S.right) M.dart = M.secondMate := M.eligible.2.2.1
  refine ⟨?_,?_,?_⟩
  · rw [M.colouring.colour_at_next_vertex,black]
    rfl
  · rw [M.colouring.colourAcrossEdge,black]
    rfl
  · rw [← step,M.colouring.colourAtFace,black]

/-- The first mate lies on a two-dart vertex cycle exactly when the attachment is fixed after the
    disk cut. -/
theorem baseTwoDartCycle_iff_attachment_fixed :
    TwoDartCycle S.left M.firstMate ↔ M.afterDisk.left M.attachment = M.attachment := by
  have next : S.left M.firstMate = M.secondMate := M.eligible.2.2.1
  constructor
  · intro two
    apply Subtype.ext
    have back : S.left M.secondMate = M.firstMate := by
      simpa only [next] using two.second_to_first
    exact M.attachment_next.trans back
  · intro fixed
    refine ⟨fun e => M.firstMate_ne_secondMate (e.trans next),rfl,?_⟩
    rw [next]
    exact M.attachment_next.symm.trans (congrArg Subtype.val fixed)

/-- If both endpoints have degree two in a connected core, there
are exactly four original darts and no retained incidence slot. -/
theorem blackLeaf_terminal (plane : S.planarEulerMeasure = 0) (connected : S.componentCount = 1)
    (fixed : M.afterDisk.left M.attachment = M.attachment) :
    IsEmpty M.Survivor ∧ Fintype.card D = 4 := by
  have empty := (M.after_terminal_of_fixed plane connected fixed).2
  let _ : IsEmpty M.Survivor := empty
  refine ⟨empty,?_⟩
  simpa using M.card_survivor_add_four.symm

end SymPlGH.Source.PermutationSystem.LeafCut
