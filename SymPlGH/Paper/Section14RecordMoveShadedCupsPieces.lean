module

public import SymPlGH.Paper.Section14RecordMoveShadedCupsHyps
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The pieces of the cups of the merged content (proof of Lemma 14.23, `Boxes`)

The cups of the merged content are placed piece by piece of the strings `pL` and `pI` (`Record.sbLeftPieces`,
`Record.sbIPieces`): on every program that extends the program of the move, the piece of each item of the contour of
the trees of the left side, and of the contour of `I`, is a node of the program reading the string of the item
(`Record.sb_pieceHyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The pieces of the two strings read the strings of the items of their contours** on every program that extends
the program of the move. -/
theorem sb_pieceHyps {ws' : WordProgram} (hext : ∃ more, ws' = (r.sb d).program ++ more) :
    List.Forall₂ (fun p x => p < ws'.length ∧ ws'.word p = crossWord ws' x.1 x.2) (r.sbLeftPieces d)
        (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)) ∧
      List.Forall₂ (fun p x => p < ws'.length ∧ ws'.word p = crossWord ws' x.1 x.2) (r.sbIPieces d)
        (stretchContour (r.sbParts d).I) := by
  obtain ⟨more, rfl⟩ := hext
  obtain ⟨mL, hmL⟩ := sb_program_grow_sLL hI d
  obtain ⟨-, -, ⟨mI, hmI⟩, ⟨mL', hmL'⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
  have hbL : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
      x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx
  have hbI : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_append_right _ hf)).1 x hx
  refine ⟨?_, ?_⟩
  · have hbL' : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
        x.1 < (r.sbParts d).sI.2.length := fun x hx => by
      have := hbL x hx; rw [e₁, List.length_append]; omega
    exact leftPieces_forall₂ _ hB₁ hbL' ⟨mL' ++ mL ++ more, by
      rw [hmL, hmL']; show _ = (r.sbParts d).sL.2 ++ _; simp [List.append_assoc]⟩
  · exact pushAllPieces_forall₂ hI.backward _ hbI ⟨mI ++ mL ++ more, by
      rw [hmL, hmI]; show _ = (r.sbParts d).sI.2 ++ _; simp [List.append_assoc]⟩

/-- **What the cups of the merged content need of the record**, piece by piece: the pieces of the two strings are
nodes of the program of the move, and the node of each string reads the string of its pieces. -/
theorem sb_pieceWords :
    (∀ p, (r.sbParts d).sLL.1 = some p →
      (r.sb d).program.word p = (r.sbLeftPieces d).flatMap (r.sb d).program.word) ∧
    (∀ q ∈ r.sbLeftPieces d, q < (r.sb d).program.length) ∧
    (∀ p, (r.sbParts d).sI.1 = some p →
      (r.sb d).program.word p = (r.sbIPieces d).flatMap (r.sb d).program.word) ∧
    (∀ q ∈ r.sbIPieces d, q < (r.sb d).program.length) := by
  obtain ⟨hwL, -, hwI, -⟩ := Record.sb_cupsHyps hI d
  obtain ⟨hL, hI'⟩ := sb_pieceHyps hI d (ws' := (r.sb d).program) ⟨[], by simp⟩
  obtain ⟨eL, bL⟩ := flatMap_word_of_forall₂ hL
  obtain ⟨eI, bI⟩ := flatMap_word_of_forall₂ hI'
  exact ⟨fun p hp => by rw [hwL p hp, eL], bL, fun p hp => by rw [hwI p hp, eI], bI⟩

end Record

end SymPlGH.Paper.Section14Record
