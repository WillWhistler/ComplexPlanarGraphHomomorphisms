module

public import SymPlGH.Source.Checkerboard.CheckerboardBlackLeafIncidences

/-!
# The ordered host slots of a folded white petal

The tip and the base exit are successive slots on the black host.
The exit is retained at a nonterminal cut. When the base is also
bivalent it is the original base slot again, and the entire active
black host has just two corners.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.LeafCut

open Equiv Equiv.Perm Permutation

variable {D : Type*} {S : PermutationSystem D} (M : S.LeafCut)

local notation "face" => (S.left * S.right)

/-- The host walk enters the black tip from the black base and
then exits at the next black slot of the base. -/
theorem foldedLeaf_hostSteps :
    face M.firstMate = M.nextDart ∧ face M.nextDart = S.left M.secondMate :=
  ⟨M.face_firstMate, rfl⟩

/-- The two original petal slots on the black host have the exact
opposite colour from the selected white face. -/
theorem foldedLeaf_colours (white : M.colouring.faceColour M.dart = false) :
    M.colouring.faceColour M.firstMate = true ∧ M.colouring.faceColour M.nextDart = true ∧
      M.colouring.faceColour M.secondMate = false := by
  have base : M.colouring.faceColour M.firstMate = true := by
    rw [M.colouring.colourAcrossEdge, white]
    rfl
  exact ⟨base, (congrArg M.colouring.faceColour M.face_firstMate.symm).trans
    ((M.colouring.colourAtFace M.firstMate).trans base),
    (congrArg M.colouring.faceColour M.eligible.2.2.1.symm).trans
      ((M.colouring.colourAtFace M.dart).trans white)⟩

variable [Fintype D] [DecidableEq D]

/-- After the two adjacent black slots are deleted, the literal
exit flag is still present whenever the base has another edge. -/
theorem foldedLeaf_retainsBaseExit
    (moved : M.afterDisk.left M.attachment ≠ M.attachment)
    (white : M.colouring.faceColour M.dart = false) :
    ∃ z : M.Survivor, M.origin z = face (face M.firstMate) ∧
      M.afterColouring.faceColour z = true ∧
      S.left.SameCycle M.firstMate (M.origin z) := by
  let z : M.Survivor :=
    ⟨M.afterDisk.left M.attachment, moved,
      fun eq => M.attachment_ne_tip (M.afterDisk.left.injective (eq.trans M.tip_fixed.symm))⟩
  have origin : M.origin z = S.left M.secondMate := M.attachment_next
  refine ⟨z, by rw [M.foldedLeaf_hostSteps.1, M.foldedLeaf_hostSteps.2, origin], ?_, ?_⟩
  · change M.colouring.faceColour (M.origin z) = true
    rw [origin, ← M.foldedLeaf_hostSteps.2, M.colouring.colourAtFace]
    exact (M.foldedLeaf_colours white).2.1
  · rw [origin]
    exact M.baseExit_vertex

/-- With the marked exterior black, a terminal leaf is white.
The protected root is its original black base flag. -/
theorem foldedLeaf_terminal_of_blackRoot (plane : S.planarEulerMeasure = 0)
    (connected : S.componentCount = 1) (black : M.colouring.faceColour M.root = true)
    (fixed : M.afterDisk.left M.attachment = M.attachment) :
    M.root = M.firstMate ∧ M.colouring.faceColour M.dart = false := by
  have empty := (M.after_terminal_of_fixed plane connected fixed).2
  have rootErased : M.root ∈ M.erased := by
    by_contra live
    exact empty.false (M.survivorEquiv.symm ⟨M.root,live⟩)
  have root : M.root = M.firstMate := by
    simpa only [LeafCut.erased, List.mem_cons, List.not_mem_nil, or_false,
      M.root_ne_dart, M.root_ne_next, M.root_ne_secondMate, false_or] using rootErased
  have opposite := M.colouring.colourAcrossEdge M.dart
  change M.colouring.faceColour M.firstMate = !(M.colouring.faceColour M.dart) at opposite
  rw [← root, black] at opposite
  refine ⟨root, ?_⟩
  cases shade : M.colouring.faceColour M.dart
  · rfl
  · rw [shade] at opposite
    contradiction

/-- At a terminal cut the black host has the original base and tip
as its sole two corners. The exit is the same base incidence. -/
theorem foldedLeaf_terminalHost (plane : S.planarEulerMeasure = 0) (connected : S.componentCount = 1)
    (white : M.colouring.faceColour M.dart = false)
    (fixed : M.afterDisk.left M.attachment = M.attachment) :
    IsEmpty M.Survivor ∧ TwoDartCycle face M.firstMate ∧
      ¬S.left.SameCycle M.firstMate M.nextDart ∧
      (∀ a, M.colouring.faceColour a = true ↔ a = M.firstMate ∨ a = M.nextDart) := by
  have empty := (M.after_terminal_of_fixed plane connected fixed).2
  have closes : S.left M.secondMate = M.firstMate :=
    M.attachment_next.symm.trans (congrArg Subtype.val fixed)
  refine ⟨empty, ⟨?_, rfl, ?_⟩, ?_, ?_⟩
  · rw [M.foldedLeaf_hostSteps.1]
    exact M.firstMate_ne_next
  · rw [M.foldedLeaf_hostSteps.1, M.foldedLeaf_hostSteps.2, closes]
  · intro same
    exact M.colouring.mate_at_differentVertex M.dart (TwoDartCycle.sameCycle_next.trans same.symm)
  · intro a
    have erased : a ∈ M.erased := by
      by_contra live
      exact empty.false (M.survivorEquiv.symm ⟨a,live⟩)
    have colours := M.foldedLeaf_colours white
    constructor
    · intro black
      simp only [LeafCut.erased, List.mem_cons, List.not_mem_nil, or_false] at erased
      rcases erased with rfl | rfl | rfl | rfl
      · rw [white] at black
        contradiction
      · exact Or.inr rfl
      · exact Or.inl rfl
      · rw [colours.2.2] at black
        contradiction
    · rintro (rfl | rfl)
      · exact colours.1
      · exact colours.2.1

end SymPlGH.Source.PermutationSystem.LeafCut
