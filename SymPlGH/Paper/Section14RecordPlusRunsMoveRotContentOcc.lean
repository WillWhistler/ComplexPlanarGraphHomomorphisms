module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshRotE

/-!
# A content rotated in its face: the occurrences (Lemma 14.39(d))

For a content rotated in its face (`Record.RotContent`), every occurrence letter of a node of the program in the
rotated diagram has an old occurrence letter of the same letter of the node on the run of its image
(`Record.RotContent.leafOcc`): an occurrence in the old content, moved into the rotation, is chained there to its
old place; an occurrence at the cup, the cap and the identities of the rotation is chained to the target of the
rotation (`FreshRep.rotE`), where the ports of the items of the old target, read from the first item after `Y`, stand
at a side of the reading or at an old occurrence (`Record.SlotOcc.rotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem occPos_eq_cat {ws : WordProgram} {Q n : ℕ} (hn : n = Cat.qLen ws Q) (kd : ℕ × Bool) (p : ℕ) :
    occPos n kd p = Cat.occPos ws Q kd p := by
  subst hn; rfl

section Rot

variable {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

theorem Record.RotContent.wOcc_side (q p κ c k : ℕ) :
    Record.WOcc Cat K V q p (.side κ c k) ↔ Record.WOcc Cat K s q p (.side κ c k) := by
  simp only [Record.WOcc, h.crossings, h.readouts, h.itemLen, h.sideDual, h.prog]

/-- The letters of an occurrence chained in the rotated content lie on one run of the rotated diagram. -/
theorem Record.RotContent.chain_linked {Q : ℕ} {B B' : OccBlock}
    (hch : ChainO Cat s.program (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C) 0 Q B B') {p : ℕ}
    (hp : p < Cat.qLen s.program Q) :
    Record.WLinked Cat K V (.content fi (blockLetter (Cat.plusProgram s.program) Q B p))
      (.content fi (blockLetter (Cat.plusProgram s.program) Q B' p)) := by
  have hl := runLinked_of_chain (Cat.plusProgram s.program) (ChainO.chainLinked hch) hp
  refine linkedAt_wLinked Cat K (by rw [h.len]; exact h.hfi) ?_
  have e : Record.nodeTagged Cat K V (Record.faceContent V fi) = _ := h.tagW
  rw [e, h.prog]; exact hl

/-- **Every occurrence letter of the rotated diagram has an old occurrence letter on the run of its image.** -/
theorem Record.RotContent.leafOcc (q : ℕ) (hq : q < s.program.length) (p : ℕ) (x : WPos)
    (hx : Record.WOcc Cat K V q p x) :
    ∃ y, Record.WOcc Cat K s q p y ∧ Record.WLinked Cat K s y (Record.rotBackW Cat K s fi Y C x) := by
  cases x with
  | side κ c k =>
    exact ⟨.side κ c k, (h.wOcc_side q p κ c k).mp hx, Relation.EqvGen.refl _⟩
  | content f u =>
    obtain ⟨hf, hu⟩ := hx
    rw [h.face_lt] at hf
    by_cases hfi : f ≠ fi
    · refine ⟨.content f u, ⟨hf, ?_⟩, by simp only [Record.rotBackW, if_neg hfi]; exact Relation.EqvGen.refl _⟩
      have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
      rw [e, h.prog] at hu; exact hu
    rw [not_not] at hfi
    subst hfi
    set ws := s.program
    set Q := Cat.flatAddr ws q
    set X := Record.nodeTagged Cat K s (Record.faceContent s f)
    have hu' : OccLetter (Cat.plusProgram ws) (Cat.rotE ws X Y C) Q p u := by
      have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
      rw [e, h.prog] at hu; exact hu
    obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hu'
    have hQ : 0 < Cat.qLen ws Q := by simp only [PlusCatalogue.qLen]; omega
    have hfV : f < V.faces.length := by rw [h.len]; exact hf
    simp only [Record.rotBackW_self]
    rcases FreshRep.rotE (Cat := Cat) (ws := ws) hQ h.src h.tgtLen (FreshRep.base X (Y ++ C) Q) B hB with
      ⟨B'', ⟨B₀, hB₀, rfl⟩, hch⟩ | ⟨L, w, R, kd, TB, ⟨hW, hk, hTB, hlet⟩, hch⟩
    · -- inherited from the old content
      refine ⟨.content f (blockLetter (Cat.plusProgram ws) Q B₀ p), ⟨hf, (occLetter_iff _ _ _ _ _).mpr ⟨hp, B₀, hB₀, rfl⟩⟩, ?_⟩
      have hl := h.linked_back (h.chain_linked hch hp)
      simp only [Record.rotBackW_self, blockLetter_shiftB] at hl
      rw [rotBack_shift Cat ws (x := X) (Y := Y) (C := C) (by have := occAtO_leaf_range hB₀; simp only [blockLetter]; omega)] at hl
      exact Relation.EqvGen.symm _ _ hl
    · -- chained to the target of the rotation
      have hlx := h.chain_linked (Q := Q) hch hp
      set jj := Cat.pLen ws L + Cat.occPos ws Q kd p
      have hjj := hlet p hp
      have hn : Record.itemLen Cat s q = Cat.qLen ws Q := itemLen_eq_qLen hq
      have hc := h.cover.rotate
      have hpi : p < Record.itemLen Cat s q := by rw [hn]; exact hp
      have hm : ((tgtL (Cat.plusProgram ws) X 0).map (WPos.content f)).length = Cat.pLen ws Y + Cat.pLen ws C := by
        rw [List.length_map, h.tgtLen]
      have hjm : jj < Cat.pLen ws Y + Cat.pLen ws C := by
        have := (List.getElem?_eq_some_iff.mp hjj).1
        rw [tgtL_rotE, length_tgtL_idPorts', pLen_append] at this; omega
      obtain ⟨⟨tl, b⟩, hrt, htl⟩ : ∃ tb, (runTgt (Cat.plusProgram ws) (Cat.rotE ws X Y C) 0)[jj]? = some tb ∧
          tb.1 = blockLetter (Cat.plusProgram ws) Q TB p := by
        simp only [tgtL, List.getElem?_map, Option.map_eq_some_iff] at hjj
        obtain ⟨tb, h1, h2⟩ := hjj; exact ⟨tb, h1, h2⟩
      simp only at htl
      subst htl
      rcases hc.2.2 q hq (by omega) L w R hW kd hk with ⟨κ, c, sd, hsd, hS⟩ | ⟨f', X', hX', hT⟩
      · -- at a side of the reading
        have hS' := hS p hpi
        rw [occPos_eq_cat hn] at hS'
        refine ⟨.side κ c (occPos (Record.itemLen Cat s q) sd p),
          (wOcc_side_iff Cat K s q p κ c _).mpr ⟨hpi, sd, hsd, rfl⟩, ?_⟩
        have hjoin : Record.WJoin Cat K V (.content f (blockLetter (Cat.plusProgram ws) Q TB p))
            (.side κ c (occPos (Record.itemLen Cat s q) sd p)) := by
          refine ⟨hfV, jj, b, ?_, ?_⟩
          · have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
            rw [e, h.prog]; exact hrt
          · rw [h.slotsW]; exact hS'
        have hl := h.linked_back (Relation.EqvGen.trans _ _ _ hlx (Relation.EqvGen.rel _ _ hjoin))
        simp only [Record.rotBackW_self] at hl
        exact Relation.EqvGen.symm _ _ hl
      · -- at an old occurrence standing at the target
        have hT' := hT p hpi
        rw [occPos_eq_cat hn] at hT'
        have hy : Record.wLetter Cat s q (.content f' X') p =
            .content f (Cat.rotBack ws X Y C (blockLetter (Cat.plusProgram ws) Q TB p)) := by
          rw [← Option.some.injEq, ← hT', List.getElem?_rotate (by rw [hm]; exact hjm), hm,
            rotBack_tgt Cat ws jj _ hjj, List.getElem?_map]
          have hlt : (jj + Cat.pLen ws Y) % (Cat.pLen ws Y + Cat.pLen ws C) <
              (tgtL (Cat.plusProgram ws) X 0).length := by rw [h.tgtLen]; exact Nat.mod_lt _ (by omega)
          rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]
          rfl
        have hf' : f' = f := by
          have := congrArg (fun z => match z with | WPos.content g _ => g | _ => 0) hy
          simpa [Record.wLetter] using this
        subst hf'
        refine ⟨Record.wLetter Cat s q (.content f' X') p,
          ⟨hX'.1, (occLetter_iff _ _ _ _ _).mpr ⟨hp, X', hX'.2, rfl⟩⟩, ?_⟩
        rw [hy]
        have hl := h.linked_back hlx
        simp only [Record.rotBackW_self] at hl
        exact Relation.EqvGen.symm _ _ hl

end Rot

end SymPlGH.Paper.Section14Record
