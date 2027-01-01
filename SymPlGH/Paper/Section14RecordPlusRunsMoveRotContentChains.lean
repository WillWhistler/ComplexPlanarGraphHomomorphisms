module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTgtOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshRot

/-!
# A content rotated in its face: the chains (Lemma 14.40, (R3))

For a content rotated in its face (`Record.RotContent`), the occurrences of a node move with the letters
(`Record.rotFwdB`). A step of a chain of the old diagram goes into a chain of the rotated one
(`Record.RotContent.step_fwd`): a step inside the old content is a step inside the rotation (`chainStep_rotE`); a step
from the old content to a side of the reading stands at one interval of the reading (`keyed`), hence at one occurrence
at the old target (`TgtCover`), which the rotation carries to its target at the rotated place (`rot_tgt_step_at`),
joined there to the same side. Every occurrence of the rotated diagram is chained to the image of an old one
(`Record.RotContent.block_back`): an occurrence of the rotation is chained to one of the old content moved, or to
the target of the rotation, where it stands at a side of the reading or at an old occurrence at the old target
(`BackRep.rotE`). So the chains of the old diagram give those of the rotated one (`Record.RotContent.chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- A step inside a content is a step inside its rotation, moved to the place of the content. -/
theorem chainStep_rotE {ws : WordProgram} {X : CExpr P.R.signature} {Y C : List (ℕ × Bool)} {Q : ℕ} {B B' : OccBlock}
    (h : ChainStep (Cat.plusProgram ws) X Q B B') :
    ChainStep (Cat.plusProgram ws) (Cat.rotE ws X Y C) Q (shiftB (Cat.rotD ws Y) B) (shiftB (Cat.rotD ws Y) B') := by
  have e : Cat.rotD ws Y = 0 + leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (Cat.idPorts ws (dualPorts Y)) := by
    simp [PlusCatalogue.rotD]
  rcases h with ⟨l, s, t, hl, hleaf, hp0, hp1, hj⟩ | ⟨T, Sr, hT, hk⟩
  · left
    refine ⟨l, s, t, ?_, by simp [shiftB, hleaf], hp0, hp1, fun p hp => ?_⟩
    · have hm : (B.leaf + Cat.rotD ws Y, CExpr.table l s t) ∈ leavesFrom X (Cat.rotD ws Y) := by
        rw [leavesFrom_offset]; exact List.mem_map.mpr ⟨_, hl, rfl⟩
      rw [e] at hm
      simp only [shiftB]
      rw [e]
      simp only [PlusCatalogue.rotE, leavesFrom, List.mem_append]
      tauto
    · obtain ⟨j, hj', e1, e2, e3⟩ := hj p hp
      refine ⟨j, hj', ?_, ?_, e3⟩
      · rw [blockLetter_shiftB, e1]; rfl
      · rw [blockLetter_shiftB, e2]; rfl
  · right
    refine ⟨T.map (shiftL (Cat.rotD ws Y)), Sr.map (shiftL (Cat.rotD ws Y)), ?_, fun p hp => ?_⟩
    · have hm : (T.map (shiftL (Cat.rotD ws Y)), Sr.map (shiftL (Cat.rotD ws Y))) ∈
          compPairs (Cat.plusProgram ws) X (Cat.rotD ws Y) := by
        rw [compPairs_offset (Cat.plusProgram ws) X]; exact List.mem_map.mpr ⟨_, hT, rfl⟩
      rw [e] at hm
      rw [e]
      simp only [PlusCatalogue.rotE, compPairs, List.mem_cons, List.mem_append]
      tauto
    · obtain ⟨k, h1, h2⟩ := hk p hp
      exact ⟨k, by rw [List.getElem?_map, h1, blockLetter_shiftB]; rfl,
        by rw [List.getElem?_map, h2, blockLetter_shiftB]; rfl⟩

/-- **The occurrences moved with the letters**: an occurrence of the old content to its place in the rotation, every
other occurrence to itself. -/
def Record.rotFwdB (Cat : PlusCatalogue P) (s : Record) (fi : ℕ) (Y : List (ℕ × Bool)) : WBlock → WBlock
  | .content f B => if f = fi then .content fi (shiftB (Cat.rotD s.program Y) B) else .content f B
  | .side κ c off rev => .side κ c off rev

@[simp] theorem Record.rotFwdB_self (Cat : PlusCatalogue P) (s : Record) (fi : ℕ) (Y : List (ℕ × Bool)) (B : OccBlock) :
    Record.rotFwdB Cat s fi Y (.content fi B) = .content fi (shiftB (Cat.rotD s.program Y) B) := by
  simp [Record.rotFwdB]

/-- A chain inside a content is a chain of the diagram. -/
theorem chainLinked_wChain {r : Record} {f q : ℕ} (hf : f < r.faces.length) {B B' : OccBlock}
    (h : ChainLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K r q (.content f B) (.content f B') := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨⟨hf, hab.1⟩, ⟨hf, hab.2.1⟩, rfl, hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The positions of a port inside the ports `Y ++ C`, read from `C` on. -/
theorem rot_pos {ws : WordProgram} {Y C : List (ℕ × Bool)} {L R : List (ℕ × Bool)} {w : ℕ × Bool}
    (hW : Y ++ C = L ++ w :: R) {i : ℕ} (hi : i < Cat.plen ws w) :
    (if Cat.pLen ws L < Cat.pLen ws Y then Cat.pLen ws C + Cat.pLen ws L else Cat.pLen ws L - Cat.pLen ws Y) + i +
        Cat.pLen ws Y ≡ Cat.pLen ws L + i [MOD Cat.pLen ws Y + Cat.pLen ws C] ∧
      Cat.pLen ws L + i < Cat.pLen ws Y + Cat.pLen ws C ∧
      (if Cat.pLen ws L < Cat.pLen ws Y then Cat.pLen ws C + Cat.pLen ws L else Cat.pLen ws L - Cat.pLen ws Y) + i <
        Cat.pLen ws Y + Cat.pLen ws C := by
  have htot : Cat.pLen ws (Y ++ C) = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws R := by
    rw [hW, pLen_append, pLen_cons]; omega
  rw [pLen_append] at htot
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hC⟩ | ⟨c', hY, hR⟩
  · -- the port lies in `C`
    have hLl : Cat.pLen ws L = Cat.pLen ws Y + Cat.pLen ws a' := by rw [hL, pLen_append]
    have hCl : Cat.pLen ws C = Cat.pLen ws a' + Cat.plen ws w + Cat.pLen ws R := by
      rw [hC, pLen_append, pLen_cons]; omega
    rw [if_neg (by omega)]
    refine ⟨?_, by omega, by omega⟩
    unfold Nat.ModEq
    rw [show Cat.pLen ws L - Cat.pLen ws Y + i + Cat.pLen ws Y = Cat.pLen ws L + i by omega]
  · cases c' with
    | nil =>
      simp only [List.append_nil] at hY
      have hCw : C = w :: R := by simpa using hR.symm
      have hCl : Cat.pLen ws C = Cat.plen ws w + Cat.pLen ws R := by rw [hCw, pLen_cons]
      rw [hY, if_neg (lt_irrefl _)]
      refine ⟨?_, by omega, by omega⟩
      unfold Nat.ModEq
      rw [show Cat.pLen ws L - Cat.pLen ws L + i + Cat.pLen ws L = Cat.pLen ws L + i by omega]
    | cons a rest =>
      have hw : w = a ∧ R = rest ++ C := by simpa using hR
      obtain ⟨rfl, -⟩ := hw
      have hYl : Cat.pLen ws Y = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws rest := by
        rw [hY, pLen_append, pLen_cons]; omega
      rw [if_pos (by omega)]
      refine ⟨?_, by omega, by omega⟩
      unfold Nat.ModEq
      rw [show Cat.pLen ws C + Cat.pLen ws L + i + Cat.pLen ws Y =
        (Cat.pLen ws L + i) + (Cat.pLen ws Y + Cat.pLen ws C) by omega, Nat.add_mod_right]

section Rot

variable {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

theorem Record.RotContent.blockAt_side (q κ c off : ℕ) (rev : Bool) :
    Record.WBlockAt Cat K V q (.side κ c off rev) ↔ Record.WBlockAt Cat K s q (.side κ c off rev) := by
  simp only [Record.WBlockAt, h.crossings, h.readouts, h.sideDual, h.prog]

theorem Record.RotContent.wLetter_eq (q : ℕ) (B : WBlock) (p : ℕ) :
    Record.wLetter Cat V q B p = Record.wLetter Cat s q B p := by
  cases B <;> simp only [Record.wLetter, h.prog, h.itemLen]

/-- A chain inside the rotated content is a chain of the rotated diagram. -/
theorem Record.RotContent.chainO_wChain {q : ℕ} {B B' : OccBlock}
    (hch : ChainO Cat s.program (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C) 0 (Cat.flatAddr s.program q) B B') :
    Record.WChainLinked Cat K V q (.content fi B) (.content fi B') := by
  refine chainLinked_wChain (by rw [h.len]; exact h.hfi) ?_
  have e : Record.nodeTagged Cat K V (Record.faceContent V fi) = _ := h.tagW
  rw [e, h.prog]; exact ChainO.chainLinked hch

/-- **An old occurrence moved is an occurrence of the rotated diagram.** -/
theorem Record.RotContent.blockAt_fwd {q : ℕ} {B : WBlock} (hB : Record.WBlockAt Cat K s q B) :
    Record.WBlockAt Cat K V q (Record.rotFwdB Cat s fi Y B) := by
  cases B with
  | content f B =>
    obtain ⟨hf, hB⟩ := hB
    by_cases hfi : f = fi
    · subst hfi
      simp only [Record.rotFwdB_self]
      refine ⟨by rw [h.len]; exact hf, ?_⟩
      have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
      rw [e, h.prog]
      exact occAtO_rot_x ((OccAtO.offset_iff _ _ _ B).mpr hB)
    · simp only [Record.rotFwdB, if_neg hfi]
      refine ⟨by rw [h.len]; exact hf, ?_⟩
      have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
      rw [e, h.prog]; exact hB
  | side κ c off rev => exact (h.blockAt_side q κ c off rev).mpr hB

/-- **A step of a chain of the old diagram goes into a chain of the rotated one.** -/
theorem Record.RotContent.step_fwd {q : ℕ} (hq : q < s.program.length) (hn : 0 < Record.itemLen Cat s q)
    {B B' : WBlock} (hB : Record.WBlockAt Cat K s q B) (hB' : Record.WBlockAt Cat K s q B')
    (hst : Record.WStep Cat K s q B B') :
    Record.WChainLinked Cat K V q (Record.rotFwdB Cat s fi Y B) (Record.rotFwdB Cat s fi Y B') := by
  have hnQ : Record.itemLen Cat s q = Cat.qLen s.program (Cat.flatAddr s.program q) := itemLen_eq_qLen hq
  have hfV : fi < V.faces.length := by rw [h.len]; exact h.hfi
  have hVB := h.blockAt_fwd hB
  have hVB' := h.blockAt_fwd hB'
  cases B with
  | content f B₀ =>
    cases B' with
    | content f' B₀' =>
      obtain ⟨rfl, hcs⟩ := hst
      refine Relation.EqvGen.rel _ _ ⟨hVB, hVB', ?_⟩
      by_cases hfi : f = fi
      · subst hfi
        simp only [Record.rotFwdB_self]
        refine ⟨rfl, ?_⟩
        have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
        rw [e, h.prog]; exact chainStep_rotE hcs
      · simp only [Record.rotFwdB, if_neg hfi]
        refine ⟨rfl, ?_⟩
        have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
        rw [e, h.prog]; exact hcs
    | side κ c off rev =>
      by_cases hfi : f = fi
      · subst hfi
        set ws := s.program
        set Q := Cat.flatAddr ws q
        set X := Record.nodeTagged Cat K s (Record.faceContent s f)
        set n := Record.itemLen Cat s q
        set sp : ℕ → ℕ := fun p => if rev then off + n - 1 - p else off + p
        obtain ⟨b₀, hb₀⟩ := h.keyed κ c
        set jf : ℕ → ℕ := fun p => b₀ + sp p
        have hjf : ∀ p < n, (tgtL (Cat.plusProgram ws) X 0)[jf p]? = some (blockLetter (Cat.plusProgram ws) Q B₀ p) ∧
            (Record.readingSlots Cat s f)[jf p]? = some (κ, c, sp p) := by
          intro p hp
          obtain ⟨-, j, b, h1, h2⟩ := hst p hp
          have := hb₀ j (sp p) h2
          simp only [jf]
          rw [← this]
          refine ⟨?_, h2⟩
          rw [tgtL, List.getElem?_map]
          exact congrArg (Option.map Prod.fst) h1
        have hadj : AdjPlaces (Cat.qLen ws Q) jf := by
          intro p hp
          rw [← hnQ] at hp
          simp only [jf, sp]
          split <;> omega
        obtain ⟨L, w, R, kd, ht, hpos⟩ := h.tgtCov q hq B₀ hB.2 (by rw [← hnQ]; exact hn) jf hadj
          (fun p hp => (hjf p (by rw [hnQ]; exact hp)).1)
        obtain ⟨L', R', TB', ht', hch, hpl⟩ := rot_tgt_step_at (by rw [← hnQ]; exact hn) h.src h.tgtLen ht
        obtain ⟨hW', hk', hTB', hlet'⟩ := ht'
        have hTBV : Record.WBlockAt Cat K V q (.content f TB') := by
          refine ⟨hfV, ?_⟩
          have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
          rw [e, h.prog]; exact hTB'
        have hstepV : Record.WStep Cat K V q (.content f TB') (.side κ c off rev) := by
          intro p hp
          rw [h.itemLen] at hp
          rw [h.wLetter_eq, h.wLetter_eq]
          have hpQ : p < Cat.qLen ws Q := by rw [← hnQ]; exact hp
          have hl' := hlet' p hpQ
          obtain ⟨⟨u, bb⟩, hrt, hu⟩ : ∃ ub, (runTgt (Cat.plusProgram ws) (Cat.rotE ws X Y C) 0)[Cat.pLen ws L' +
              Cat.occPos ws Q kd p]? = some ub ∧ ub.1 = blockLetter (Cat.plusProgram ws) Q TB' p := by
            simp only [tgtL, List.getElem?_map, Option.map_eq_some_iff] at hl'
            obtain ⟨ub, h1, h2⟩ := hl'; exact ⟨ub, h1, h2⟩
          simp only at hu
          subst hu
          obtain ⟨hmod, hlt1, hlt2⟩ := rot_pos (ws := ws) (Y := Y) (C := C) ht.1 (runOccPos_lt Cat ws Q ht.2.1 hpQ)
          rw [← hpl] at hmod hlt2
          refine ⟨hfV, Cat.pLen ws L' + Cat.occPos ws Q kd p, bb, ?_, ?_⟩
          · have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
            show (runTgt (Cat.plusProgram V.program) (Record.nodeTagged Cat K V (Record.faceContent V f)) 0)[_]? = _
            rw [e, h.prog]; exact hrt
          · show (Record.readingSlots Cat V f)[_]? = some (κ, c, if rev then off + Record.itemLen Cat s q - 1 - p else off + p)
            rw [h.slotsW, List.getElem?_rotate (by rw [h.slotLen]; exact hlt2), h.slotLen]
            unfold Nat.ModEq at hmod
            rw [hmod, Nat.mod_eq_of_lt hlt1, hpos p hpQ]
            exact (hjf p hp).2
        exact Relation.EqvGen.trans _ _ _ (by simp only [Record.rotFwdB_self]; exact h.chainO_wChain hch)
          (Relation.EqvGen.rel _ _ ⟨hTBV, hVB', hstepV⟩)
      · refine Relation.EqvGen.rel _ _ ⟨hVB, hVB', ?_⟩
        simp only [Record.rotFwdB, if_neg hfi]
        intro p hp
        rw [h.itemLen] at hp
        rw [h.wLetter_eq, h.wLetter_eq]
        obtain ⟨hf, j, b, ht, hs⟩ := hst p hp
        have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
        refine ⟨by rw [h.len]; exact hf, j, b, ?_, ?_⟩
        · show (runTgt (Cat.plusProgram V.program) (Record.nodeTagged Cat K V (Record.faceContent V f)) 0)[_]? = _
          rw [e, h.prog]; exact ht
        · show (Record.readingSlots Cat V f)[_]? = _
          rw [h.slotsO f hfi]; exact hs
  | side κ c off rev =>
    cases B' with
    | content _ _ => exact absurd hst id
    | side κ' c' off' rev' =>
      refine Relation.EqvGen.rel _ _ ⟨hVB, hVB', ?_⟩
      simp only [Record.rotFwdB]
      intro p hp
      rw [h.itemLen] at hp
      rw [h.wLetter_eq, h.wLetter_eq]
      have := hst p hp
      simp only [Record.wLetter, Record.WJoin, h.crossings, h.readouts, h.itemLen, h.readoutPairs] at this ⊢
      exact this

/-- **Every occurrence of the rotated diagram is chained to an old occurrence moved.** -/
theorem Record.RotContent.block_back {q : ℕ} (hq : q < s.program.length) (hn : 0 < Record.itemLen Cat s q)
    {B : WBlock} (hB : Record.WBlockAt Cat K V q B) :
    ∃ B₀, Record.WBlockAt Cat K s q B₀ ∧ Record.WChainLinked Cat K V q B (Record.rotFwdB Cat s fi Y B₀) := by
  have hnQ : Record.itemLen Cat s q = Cat.qLen s.program (Cat.flatAddr s.program q) := itemLen_eq_qLen hq
  have hfV : fi < V.faces.length := by rw [h.len]; exact h.hfi
  cases B with
  | side κ c off rev => exact ⟨_, (h.blockAt_side q κ c off rev).mp hB, Relation.EqvGen.refl _⟩
  | content f B =>
    by_cases hfi : f = fi
    · subst hfi
      set ws := s.program
      set Q := Cat.flatAddr ws q
      set X := Record.nodeTagged Cat K s (Record.faceContent s f)
      have hQ : 0 < Cat.qLen ws Q := by rw [← hnQ]; exact hn
      have hB' : OccAtO Cat ws (Cat.rotE ws X Y C) 0 Q B := by
        have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
        have := hB.2
        rw [e, h.prog] at this; exact this
      rcases FreshRep.rotE (Cat := Cat) (ws := ws) hQ h.src h.tgtLen (FreshRep.base X (Y ++ C) Q) B hB' with
        ⟨B'', ⟨B₀, hB₀, rfl⟩, hch⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
      · exact ⟨.content f B₀, ⟨h.hfi, hB₀⟩, by simp only [Record.rotFwdB_self]; exact h.chainO_wChain hch⟩
      · have hc := h.cover.rotate
        obtain ⟨hW, hk, hTB, hlet⟩ := ht
        have hTBV : Record.WBlockAt Cat K V q (.content f TB) := by
          refine ⟨hfV, ?_⟩
          have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
          rw [e, h.prog]; exact hTB
        rcases hc.2.2 q hq hn L w R hW kd hk with ⟨κ, c, sd, hsd, hS⟩ | ⟨f', X', hX', hT⟩
        · -- at a side of the reading
          refine ⟨.side κ c sd.1 sd.2, hsd, ?_⟩
          refine Relation.EqvGen.trans _ _ _ (h.chainO_wChain hch)
            (Relation.EqvGen.rel _ _ ⟨hTBV, (h.blockAt_side q κ c sd.1 sd.2).mpr hsd, fun p hp => ?_⟩)
          rw [h.itemLen] at hp
          rw [h.wLetter_eq, h.wLetter_eq]
          have hpQ : p < Cat.qLen ws Q := by rw [← hnQ]; exact hp
          have hl' := hlet p hpQ
          obtain ⟨⟨u, bb⟩, hrt, hu⟩ : ∃ ub, (runTgt (Cat.plusProgram ws) (Cat.rotE ws X Y C) 0)[Cat.pLen ws L +
              Cat.occPos ws Q kd p]? = some ub ∧ ub.1 = blockLetter (Cat.plusProgram ws) Q TB p := by
            simp only [tgtL, List.getElem?_map, Option.map_eq_some_iff] at hl'
            obtain ⟨ub, h1, h2⟩ := hl'; exact ⟨ub, h1, h2⟩
          simp only at hu
          subst hu
          refine ⟨hfV, Cat.pLen ws L + Cat.occPos ws Q kd p, bb, ?_, ?_⟩
          · have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagW
            show (runTgt (Cat.plusProgram V.program) (Record.nodeTagged Cat K V (Record.faceContent V f)) 0)[_]? = _
            rw [e, h.prog]; exact hrt
          · have hS' := hS p hp
            rw [occPos_eq_cat hnQ] at hS'
            show (Record.readingSlots Cat V f)[_]? = _
            rw [h.slotsW]
            rw [hS']
            rfl
        · -- at an old occurrence at the old target
          have hT0 := hT 0 hn
          have hf' : f' = f := by
            have hm := List.mem_of_getElem? hT0
            rw [List.mem_rotate] at hm
            obtain ⟨z, -, hz⟩ := List.mem_map.mp hm
            simp only [Record.wLetter, WPos.content.injEq] at hz
            exact hz.1.symm
          subst hf'
          set T := (tgtL (Cat.plusProgram ws) X 0).map (WPos.content f')
          have base : BackRep (Cat := Cat) (ws := ws) X (Y ++ C) Q (OccAtO Cat ws X 0 Q) T
              (fun g => ∃ X'', OccAtO Cat ws X 0 Q X'' ∧ ∀ p, g p = .content f' (blockLetter (Cat.plusProgram ws) Q X'' p)) := by
            refine BackRep.base fun L₀ w₀ R₀ kd₀ g _ _ hg hTg => ?_
            obtain ⟨X'', hX'', hgX⟩ := hg
            refine ⟨X'', hX'', hX'', fun p hp => ?_⟩
            have := hTg p hp
            rw [hgX p] at this
            simp only [T, List.getElem?_map, Option.map_eq_some_iff] at this
            obtain ⟨z, hz, hz2⟩ := this
            simp only [WPos.content.injEq, true_and] at hz2
            rw [← hz2]; exact hz
          have rot := BackRep.rotE hQ h.src h.tgtLen (by simp only [T, List.length_map]; exact h.tgtLen) base
          obtain ⟨B', ⟨B₀, hB₀, rfl⟩, hch'⟩ := BackRep.chain hQ rot ⟨hW, hk, hTB, hlet⟩
            (g := fun p => .content f' (blockLetter (Cat.plusProgram ws) Q X' p)) ⟨X', hX'.2, fun p => rfl⟩
            (fun p hp => by
              have := hT p (by rw [hnQ]; exact hp)
              rw [occPos_eq_cat hnQ] at this
              exact this)
          exact ⟨.content f' B₀, ⟨h.hfi, hB₀⟩, Relation.EqvGen.trans _ _ _ (h.chainO_wChain hch)
            (by simp only [Record.rotFwdB_self]; exact h.chainO_wChain hch')⟩
    · refine ⟨.content f B, ⟨by rw [← h.len]; exact hB.1, ?_⟩, ?_⟩
      · have e : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
        have := hB.2
        rw [e, h.prog] at this; exact this
      · simp only [Record.rotFwdB, if_neg hfi]; exact Relation.EqvGen.refl _

/-- **The chains of the rotated diagram.** -/
theorem Record.RotContent.chains (hr : PlusRunInvW Cat K s) : Record.WRibbonsChain Cat K V := by
  intro q hq hsh hex B B' hB hB'
  rw [h.prog] at hq
  rw [h.shared q hq] at hsh
  obtain ⟨p, x, hx⟩ := hex
  obtain ⟨y, hy, -⟩ := h.leafOcc q hq p x hx
  have hn : 0 < Record.itemLen Cat s q := by
    cases y with
    | content f u =>
      obtain ⟨hp, -⟩ := hy.2
      rw [itemLen_eq_qLen hq]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp
    | side κ c k => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hy.1
  obtain ⟨B₀, hB₀, h1⟩ := h.block_back hq hn hB
  obtain ⟨B₀', hB₀', h2⟩ := h.block_back hq hn hB'
  have hs := hr.chains q hq hsh ⟨p, y, hy⟩ B₀ B₀' hB₀ hB₀'
  have hm : Record.WChainLinked Cat K V q (Record.rotFwdB Cat s fi Y B₀) (Record.rotFwdB Cat s fi Y B₀') := by
    clear h1 h2 hB₀ hB₀'
    induction hs with
    | rel a b hab => exact h.step_fwd hq hn hab.1 hab.2.1 hab.2.2
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.symm _ _ h2))

end Rot

end SymPlGH.Paper.Section14Record
