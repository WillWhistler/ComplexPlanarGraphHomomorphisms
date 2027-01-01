module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTgtOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# A content rotated in its face keeps the cover of the faces (Lemma 14.39(d))

For a content rotated in its face (`Record.RotContent`), every face but the rotated one reads and expands as before,
so it is covered as before; at the rotated face, the ports of the items of the new content are the old ones rotated,
the occurrences at sides of the reading move with the reading, and an occurrence at the target of the old content is
chained in the rotation to an occurrence at the target of the rotation at the rotated place (`BackRep.rotE`), so the
rotated face is covered (`Record.RotContent.face_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem occPos_qLen (ws : WordProgram) (Q : ℕ) (kd : ℕ × Bool) (p : ℕ) :
    Cat.occPos ws Q kd p = occPos (Cat.qLen ws Q) kd p := rfl

section Rot

variable {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

theorem Record.RotContent.sideOcc {q κ c : ℕ} {sd : ℕ × Bool} :
    Record.SideOcc Cat V q κ c sd ↔ Record.SideOcc Cat s q κ c sd := by
  unfold Record.SideOcc; rw [h.crossings, h.readouts, h.prog, h.sideDual]

/-- **The occurrences at the target of the old content go back to themselves**, as occurrences of the diagram. -/
theorem Record.RotContent.backRep_old (q : ℕ) (hQ0 : 0 < Cat.qLen s.program (Cat.flatAddr s.program q)) :
    BackRep (Cat := Cat) (ws := s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) (Y ++ C)
      (Cat.flatAddr s.program q) (fun _ => True)
      ((tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0).map
        (WPos.content fi))
      (fun g => ∃ f X, Record.WBlockAt Cat K s q (.content f X) ∧ ∀ p, g p = Record.wLetter Cat s q (.content f X) p) := by
  intro L w R kd g hW hk hOld hT
  obtain ⟨f, X, hX, hg⟩ := hOld
  have hQ : ∀ p < Cat.qLen s.program (Cat.flatAddr s.program q),
      (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0)[
        Cat.pLen s.program L + Cat.occPos s.program (Cat.flatAddr s.program q) kd p]? =
        some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) X p) ∧ f = fi := by
    intro p hp
    have e := hT p hp
    rw [List.getElem?_map, hg p] at e
    simp only [Record.wLetter] at e
    cases hx : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0)[
        Cat.pLen s.program L + Cat.occPos s.program (Cat.flatAddr s.program q) kd p]? with
    | none => rw [hx] at e; cases e
    | some u =>
      rw [hx] at e
      simp only [Option.map_some, Option.some.injEq, WPos.content.injEq] at e
      exact ⟨by rw [e.2], e.1.symm⟩
  obtain ⟨-, rfl⟩ := hQ 0 hQ0
  exact ⟨X, ⟨hW, hk, hX.2, fun p hp => (hQ p hp).1⟩, X, trivial, Relation.EqvGen.refl _⟩

/-- **The rotated face is covered.** -/
theorem Record.RotContent.faceCover_rot
    (hlegsW : ∀ t, V.exprLegs K (Record.faceContent V fi) = some ([], t) → Cat.ports V.program t = C ++ Y) :
    ∀ t, V.exprLegs K (Record.faceContent V fi) = some ([], t) →
      Record.SlotOcc Cat K V (Cat.ports V.program t) (Record.readingSlots Cat V fi)
        ((tgtL (Cat.plusProgram V.program) (Record.nodeTagged Cat K V (Record.faceContent V fi)) 0).map
          (WPos.content fi)) := by
  intro t ht
  have hrot := h.cover.rotate
  have eL := h.itemLen
  rw [hlegsW t ht, h.slotsW, h.tagW]
  unfold Record.SlotOcc
  simp only [h.prog]
  refine ⟨hrot.1, ?_, fun q hq hpos L w R hW kd hk => ?_⟩
  · rw [List.length_map, length_tgtL_rotE, List.length_rotate, h.slotLen]; omega
  · rw [eL] at hpos ⊢
    rcases hrot.2.2 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
    · exact .inl ⟨κ, c, sd, h.sideOcc.mpr hs, hS⟩
    · right
      have hQ : 0 < Cat.qLen s.program (Cat.flatAddr s.program q) := by rw [PlusCatalogue.qLen, ← itemLen_eq_qLen hq]; exact hpos
      have hB := BackRep.rotE hQ h.src h.tgtLen (by rw [List.length_map, h.tgtLen]) (h.backRep_old q hQ)
      obtain ⟨TB, ⟨-, -, hocc, hlet⟩, -⟩ := hB L w R kd (fun p => Record.wLetter Cat s q (.content f X) p) hW hk
        ⟨f, X, hX, fun _ => rfl⟩ (fun p hp => by
          rw [occPos_qLen, PlusCatalogue.qLen, ← itemLen_eq_qLen hq]
          exact hT p (by rw [itemLen_eq_qLen hq]; exact hp))
      refine ⟨fi, TB, ⟨by rw [h.len]; exact h.hfi, by rw [h.tagW, h.prog]; exact hocc⟩, fun p hp => ?_⟩
      have e := hlet p (by rw [PlusCatalogue.qLen, ← itemLen_eq_qLen hq]; exact hp)
      rw [occPos_qLen, PlusCatalogue.qLen, ← itemLen_eq_qLen hq] at e
      rw [List.getElem?_map, e]
      simp [Record.wLetter, h.prog]

/-- **A content rotated in its face keeps the cover of the faces.** -/
theorem Record.RotContent.face_cover (hc : FaceCover Cat K s)
    (hlegsO : ∀ f, f ≠ fi → V.exprLegs K (Record.faceContent V f) = s.exprLegs K (Record.faceContent s f))
    (hlegsW : ∀ t, V.exprLegs K (Record.faceContent V fi) = some ([], t) → Cat.ports V.program t = C ++ Y) :
    FaceCover Cat K V := by
  intro f hf t ht
  by_cases hfi : f = fi
  · subst hfi; exact h.faceCover_rot hlegsW t ht
  have eL := h.itemLen
  have hf' : f < s.faces.length := by rw [← h.len]; exact hf
  rw [hlegsO f hfi] at ht
  obtain ⟨h1, h2, h3⟩ := hc f hf' t ht
  rw [h.slotsO f hfi, h.tagO f hfi]
  unfold Record.SlotOcc
  simp only [h.prog]
  refine ⟨h1, h2, fun q hq hpos L w R hW kd hk => ?_⟩
  rw [eL] at hpos ⊢
  rcases h3 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨g, X, hX, hT⟩
  · exact .inl ⟨κ, c, sd, h.sideOcc.mpr hs, hS⟩
  · right
    have hg : g = f := by
      have e := hT 0 hpos
      rw [List.getElem?_map] at e
      simp only [Record.wLetter] at e
      cases hx : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s f)) 0)[
          Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd 0]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, WPos.content.injEq] at e
        exact e.1.symm
    subst hg
    refine ⟨g, X, ⟨hf, ?_⟩, fun p hp => ?_⟩
    · rw [h.tagO g hfi, h.prog]; exact hX.2
    · rw [hT p hp]; simp [Record.wLetter, h.prog]

end Rot

end SymPlGH.Paper.Section14Record
