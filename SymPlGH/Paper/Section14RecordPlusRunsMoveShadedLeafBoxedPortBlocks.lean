module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFaceWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPortBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCupBlocks

/-!
# A tracked face whose content carries the occurrences of its ports at its target is covered (proof of Lemma 14.23)

A tracked face (`Record.FaceTrack`) has as many letters in its reading as in the ports of the target items of its
content, and the expansion of its content as many at its target; so when every occurrence in a port stands at the
target (`PortBlocks`), the face is covered (`Record.FaceTrack.faceCoverAt_portBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A tracked face whose content carries the occurrences of its ports at its target is covered.** -/
theorem Record.FaceTrack.faceCoverAt_portBlocks {fi : ℕ} {A : List RItem} {ta : List Item}
    (H : Record.FaceTrack K r fi A ta) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hT : r.WellTyped K) (hcov : r.Covered Cat K)
    (hPB : ∀ q < r.program.length, PortBlocks Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fi))
      (Cat.ports r.program ta) (Cat.flatAddr r.program q)) :
    FaceCoverAt (Cat := Cat) (K := K) r fi := by
  intro t ht
  rw [H.legs] at ht
  have e : ta = t := by simpa using ht
  subst e
  have hw : itemsWord r.program ta = (Record.faceReading (r.faces.getD fi ([], [], 0))).flatMap r.itemWord := by
    rw [H.reading]; exact H.words
  have h1 := Record.pLen_of_words (Cat := Cat) hT H.legs hw
  have h2 : (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fi)) 0).length =
      (Record.readingSlots Cat r fi).length := by
    rw [length_tgtL, (Record.nodeTagged_lengths hl hold hT hcov H.legs 0).2, h1]
  exact Record.slotOcc_of_portBlocks H.fi_lt h1.symm h2 hPB

end SymPlGH.Paper.Section14Record
