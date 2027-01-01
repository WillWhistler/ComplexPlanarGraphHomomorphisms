module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddLeaves
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces

/-!
# The cover of a face with one more port and one more letter (Theorem 14.10, Lemma 14.40)

A face whose target ports gain one port of one letter at the end, read by one more slot, has its occurrences
covered (`Record.SlotOcc`) when the old ports were covered, the sides of the old slots and the occurrences of the
old letters carry over, and the occurrences in the new port are covered (`slotOcc_snoc`). So the faces after a
crossing added with an emitted vector are covered (`Record.AddShape.vacFaceCover`): the disk gains the port of the
identity on `pD`, whose occurrences stand at the identity, and its old occurrences go to `J` through the targets of
the stored form; the face beyond gains the port of `pM`, read by the far side of `kM`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem append_cons_eq_snoc {α : Type} {L R Wp : List α} {a w : α} (h : L ++ a :: R = Wp ++ [w]) :
    (∃ R', R = R' ++ [w] ∧ Wp = L ++ a :: R') ∨ (L = Wp ∧ a = w ∧ R = []) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rcases a' with _ | ⟨b, a''⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inr ⟨by simpa using h1.symm, rfl, rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨a'', rfl, h1⟩
  · rcases c' with _ | ⟨b, c''⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inr ⟨by simpa using h1, rfl, rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨-, h3⟩ := h2
      exact absurd h3.symm (by simp)

/-- **The cover of a face with one more port of one letter, read by one more slot.** -/
theorem slotOcc_snoc {r R : Record} (hp : R.program = r.program) {Wp : List (ℕ × Bool)} {w : ℕ × Bool}
    {S : List (ℕ × ℕ × ℕ)} {sl : ℕ × ℕ × ℕ} {T T' : List WPos}
    (h : Record.SlotOcc Cat K r Wp S T) (hw : Cat.plen r.program w = 1) (hT' : T'.length = S.length + 1)
    (hside : ∀ q κ c : ℕ, ∀ sd : ℕ × Bool, ∀ j x : ℕ, Record.SideOcc Cat r q κ c sd → S[j]? = some (κ, c, x) →
      Record.SideOcc Cat R q κ c sd)
    (hcont : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ (L : List (ℕ × Bool)) (kd : ℕ × Bool) f X,
      Record.WBlockAt Cat K r q (.content f X) →
      (∀ p < Record.itemLen Cat r q, T[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? =
        some (Record.wLetter Cat r q (.content f X) p)) →
      ∃ f' X', Record.WBlockAt Cat K R q (.content f' X') ∧ ∀ p < Record.itemLen Cat r q,
        T'[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? = some (Record.wLetter Cat R q (.content f' X') p))
    (hlast : ∀ q < r.program.length, 0 < Record.itemLen Cat r q →
      ∀ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w,
      (∃ κ c sd, Record.SideOcc Cat R q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
        (S ++ [sl])[Cat.pLen r.program Wp + occPos (Record.itemLen Cat r q) kd p]? =
          some (κ, c, occPos (Record.itemLen Cat r q) sd p)) ∨
      (∃ f X, Record.WBlockAt Cat K R q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
        T'[Cat.pLen r.program Wp + occPos (Record.itemLen Cat r q) kd p]? = some (Record.wLetter Cat R q (.content f X) p))) :
    Record.SlotOcc Cat K R (Wp ++ [w]) (S ++ [sl]) T' := by
  obtain ⟨h1, h2, h3⟩ := h
  have eI : Record.itemLen Cat R = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  refine ⟨?_, by rw [hT']; simp, fun q hq hpos L a Rr hW kd hkd => ?_⟩
  · rw [hp]; simp only [PlusCatalogue.pLen, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_append, List.length_singleton]
    rw [hw]; unfold PlusCatalogue.pLen at h1; omega
  rw [hp] at hq hkd ⊢
  rw [eI] at hpos ⊢
  rcases append_cons_eq_snoc hW.symm with ⟨R', -, hWp⟩ | ⟨rfl, rfl, -⟩
  · rcases h3 q hq hpos L a R' hWp kd hkd with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
    · refine .inl ⟨κ, c, sd, hside q κ c sd _ _ hs (hS 0 hpos), fun p hp' => ?_⟩
      have := hS p hp'
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
    · exact .inr (hcont q hq hpos L kd f X hX hT)
  · exact hlast q hq hpos kd hkd


section Faces

variable {r R : Record} {fD fB kM pM pD : ℕ} {βD φD : ℕ × ℕ → ℕ × ℕ} {ND GD NB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A B₀ H₀ J C Y Bx : CExpr P.R.signature} {cl : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

theorem ports_snoc_node (ws : WordProgram) (t : List Item) (q : ℕ) (b : Bool) :
    Cat.ports ws (t ++ [Item.node q b]) = Cat.ports ws t ++ [(Cat.flatAddr ws q, b)] := by
  simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]

/-- **The faces after a crossing added with an emitted vector are covered** (see the head of the file). -/
theorem Record.AddShape.vacFaceCover
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (D : VacDiskShape Cat K r R fD pM pD E A B₀ H₀ J cl)
    (X : FormRunsX Cat K r J C back fwd bBack bFwd NewM NewC)
    (hC : Record.nodeTagged Cat K r (Record.faceContent r fD) = C)
    (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
    (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)
    (hJlen : (runTgt (Cat.plusProgram r.program) J 0).length = (Record.readingSlots Cat r fD).length)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBw : Backward r.program)
    (hpM : ∃ c o, r.program.getD pM .empty = .letter c o) (hpD : r.program.getD pD .empty = .dual pM)
    (hDl : pD < r.program.length)
    (hplM : Cat.plen r.program (Cat.flatAddr r.program pM, false) = 1)
    (hplD : Cat.plen r.program (Cat.flatAddr r.program pD, false) = 1)
    (hdual : Record.sideDual R kM 1 = false)
    (hBx1 : (runTgt (Cat.plusProgram r.program) Bx 0).length = 1)
    (hsh : ∀ q < r.program.length, Record.SharedLeaf K r q → ∀ p x, ¬ Record.WOcc Cat K r q p x)
    (hlegD : ∀ t, R.exprLegs K (Record.faceContent R fD) = some ([], t) →
      ∃ t₀, r.exprLegs K (Record.faceContent r fD) = some ([], t₀) ∧ t = t₀ ++ [Item.node pD false])
    (hlegB : ∀ t, R.exprLegs K (Record.faceContent R fB) = some ([], t) →
      ∃ t₀, r.exprLegs K (Record.faceContent r fB) = some ([], t₀) ∧ t = t₀ ++ [Item.node pM false])
    (hlegO : ∀ f, f ≠ fD → f ≠ fB → R.exprLegs K (Record.faceContent R f) = r.exprLegs K (Record.faceContent r f))
    (hreadO : ∀ f, f ≠ fD → f ≠ fB → (R.faces.getD f ([], [], 0)).2.1 = (r.faces.getD f ([], [], 0)).2.1)
    (hcov : FaceCover Cat K r) : FaceCover Cat K R := by
  set W := Cat.plusProgram r.program with hW
  have hMD : pM < pD := lt_of_dual_occ hBw hpD hDl
  have hMl : pM < r.program.length := hMD.trans hDl
  have hfMD : Cat.flatAddr r.program pM < Cat.flatAddr r.program pD := (hFC r.program hBw pM hMl pD hDl).2.2 hMD
  have occDD : portOccs W (Cat.flatAddr r.program pD) (Cat.flatAddr r.program pD, false) = [(0, false)] := by
    rw [hW, (hFC r.program hBw pD hDl pD hDl).2.1 pM hpD, if_pos rfl, portOccs_of_lt _ (by exact hfMD),
      List.append_nil]
  have occMD : portOccs W (Cat.flatAddr r.program pM) (Cat.flatAddr r.program pD, false) = [(0, true)] := by
    rw [hW, (hFC r.program hBw pD hDl pM hMl).2.1 pM hpD, if_neg (Nat.ne_of_gt hMD), List.nil_append,
      portOccs_true_eq, portOccs_self_node]
    simp
  have occMM : portOccs W (Cat.flatAddr r.program pM) (Cat.flatAddr r.program pM, false) = [(0, false)] :=
    portOccs_self_node _ _
  have reachD : ∀ q < r.program.length, portOccs W (Cat.flatAddr r.program q) (Cat.flatAddr r.program pD, false) ≠ [] →
      q = pD ∨ q = pM := by
    intro q hq hne
    by_contra hc
    push Not at hc
    refine hne (hFR r.program hBw pD q hDl hq (fun h' => ?_) false)
    rcases progReach_dual_letter hpM hpD h' with h' | h'
    · exact hc.1 h'
    · exact hc.2 h'
  have reachM : ∀ q < r.program.length, portOccs W (Cat.flatAddr r.program q) (Cat.flatAddr r.program pM, false) ≠ [] →
      q = pM := by
    intro q hq hne
    by_contra hc
    exact hne (hFR r.program hBw pM q hMl hq (fun h' => hc (progReach_letter hpM h')) false)
  have lenOne : ∀ q, q = pD ∨ q = pM → Record.itemLen Cat r q = 1 := by
    rintro q (rfl | rfl)
    · rw [itemLen_eq_qLen hDl, ← portWordAt_length (p := (Cat.flatAddr r.program q, false))]; exact hplD
    · rw [← h.itemLenEq]; exact h.lenM
  have hfD : fD < R.faces.length := by rw [h.len]; exact h.fD_lt
  have hfB : fB < R.faces.length := by rw [h.len]; exact h.fB_lt
  -- the old sides carry over
  have sideT : ∀ q κ c sd, Record.SideOcc Cat r q κ c sd → Record.SideOcc Cat R q κ c sd := by
    intro q κ c sd hs
    have hκ : κ ≠ kM := by
      rintro rfl
      obtain ⟨-, p', hp', -⟩ := hs
      rcases hp' with hc | ⟨d, hd⟩
      · exact h.freshC p' hc
      · exact h.freshR' p' d hd
    have hk := h.kept κ hκ
    simp only [Record.SideOcc, hk.cross, hk.read, hk.dual, h.prog]
    exact hs
  have eI : Record.itemLen Cat R = Record.itemLen Cat r := h.itemLenEq
  intro f hf t ht
  by_cases hD : f = fD
  · subst hD
    obtain ⟨t₀, ht₀, rfl⟩ := hlegD t ht
    have hold := hcov _ h.fD_lt t₀ ht₀
    rw [ports_snoc_node, h.slotsD, h.prog, D.content]
    rw [hC] at hold
    have hTl : (tgtL W C 0).map (WPos.content f) = (tgtL W C 0).map (WPos.content f) := rfl
    refine slotOcc_snoc h.prog hold hplD ?_ (fun q κ c sd _ _ hs _ => sideT q κ c sd hs) ?_ ?_
    · simp only [tgtL, List.length_map, D.tgt, List.length_append, List.length_singleton]
      rw [hJlen, hold.1]
    · -- the old occurrences go to `J`
      intro q hq hpos L kd f' X' hX' hT
      have hp0 := hT 0 hpos
      rw [List.getElem?_map] at hp0
      obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp hp0
      have hf' : f' = f := by simp only [Record.wLetter] at hy; exact (WPos.content.inj hy).1.symm
      rw [hf'] at hX' hT
      have hnsh : ¬ Record.SharedLeaf K r q := fun hs =>
        hsh q hq hs 0 _ (wOcc_of_wBlockAt Cat K hq hX' hpos)
      have hOX : OccAt W C (Cat.flatAddr r.program q) X' := by have := hX'.2; rw [hC] at this; exact this
      set ks : ℕ → ℕ := fun p => Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p with hks
      have hks1 : ∀ p < (W.word (Cat.flatAddr r.program q)).length, ∃ a,
          (runTgt W C 0)[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) X' p, a) := by
        intro p hp
        rw [← itemLen_eq_qLen hq] at hp
        have := hT p hp
        simp only [tgtL, List.getElem?_map, Record.wLetter] at this
        obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp this
        obtain ⟨⟨z₁, a⟩, hz₁, rfl⟩ := Option.map_eq_some_iff.mp hz
        exact ⟨a, by rw [hz₁]; simp only at hz'; rw [(WPos.content.inj hz').2]⟩
      obtain ⟨D', hD', hD't, -⟩ := X.tgtBlock q hq hnsh X' ks hOX hks1
      refine ⟨f, shiftB (leafCount A) D', ⟨hfD, ?_⟩, fun p hp => ?_⟩
      · rw [h.plusW, h.prog, D.content]; exact D.emb.occAt hD'
      · have hp' : p < (W.word (Cat.flatAddr r.program q)).length := by rw [← itemLen_eq_qLen hq]; exact hp
        obtain ⟨a, ha⟩ := hD't p hp'
        have hlt : ks p < (runTgt W J 0).length := (List.getElem?_eq_some_iff.mp ha).1
        show ((tgtL (Cat.plusProgram r.program) E 0).map (WPos.content f))[ks p]? = _
        rw [List.getElem?_map, tgtL, List.getElem?_map, ← hW, D.tgt,
          List.getElem?_append_left (by simpa using hlt), List.getElem?_map, ha]
        simp [Record.wLetter, shiftLB, blockLetter_shiftB_add, h.prog]
    · -- the port of the identity
      intro q hq hpos kd hkd
      have hq2 := reachD q hq (by intro e; rw [e] at hkd; exact List.not_mem_nil hkd)
      have h1 := lenOne q hq2
      have hkd0 : kd.1 = 0 := by
        rcases hq2 with rfl | rfl
        · rw [occDD, List.mem_singleton] at hkd; rw [hkd]
        · rw [occMD, List.mem_singleton] at hkd; rw [hkd]
      refine .inr ⟨f, ⟨leafCount A + leafCount J, 0, kd.1, kd.2⟩, ⟨hfD, ?_⟩, fun p hp => ?_⟩
      · rw [h.plusW, h.prog, D.content]; exact D.ident _ kd hkd
      · rw [h1] at hp
        have hp0 : p = 0 := by omega
        subst hp0
        have hlen : Cat.pLen r.program (Cat.ports r.program t₀) = (runTgt W J 0).length := by
          rw [hJlen, hold.1]
        have hw1 : (W.word (Cat.flatAddr r.program q)).length = 1 := by rw [← itemLen_eq_qLen hq]; exact h1
        show ((tgtL (Cat.plusProgram r.program) E 0).map (WPos.content f))[_]? = _
        rw [List.getElem?_map, tgtL, List.getElem?_map, ← hW, D.tgt, h1]
        have ho : occPos 1 kd 0 = 0 := by unfold occPos; split <;> omega
        rw [ho, Nat.add_zero, hlen, List.getElem?_append_right (by simp [hW]), List.length_map, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.map_some, Record.wLetter, blockLetter, addI]
        rw [h.prog, ← hW, hw1, hkd0]
        split <;> simp
  · by_cases hB : f = fB
    · subst hB
      obtain ⟨t₀, ht₀, rfl⟩ := hlegB t ht
      have hold := hcov _ h.fB_lt t₀ ht₀
      rw [ports_snoc_node, h.slotsB, h.prog, hYe]
      rw [hYo] at hold
      refine slotOcc_snoc h.prog hold hplM ?_ (fun q κ c sd _ _ hs _ => sideT q κ c sd hs) ?_ ?_
      · obtain ⟨-, h2, -⟩ := hold
        simp only [tgtL, List.length_map] at h2 ⊢
        rw [runTgt, List.length_append, h2]
        have : (runTgt (Cat.plusProgram r.program) Bx (0 + leafCount Y)).length = 1 := by
          rw [runTgt_offset, List.length_map]; exact hBx1
        omega
      · intro q hq hpos L kd f' X' hX' hT
        have hp0 := hT 0 hpos
        rw [List.getElem?_map] at hp0
        obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp hp0
        have hf' : f' = f := by simp only [Record.wLetter] at hy; exact (WPos.content.inj hy).1.symm
        rw [hf'] at hX' hT
        refine ⟨f, X', ⟨hfB, ?_⟩, fun p hp => ?_⟩
        · rw [h.plusW, h.prog, hYe]; have := hX'.2; rw [hYo] at this; exact occAt_tensor_left0 this
        · have := hT p hp
          rw [h.wLetter_content]
          show ((tgtL (Cat.plusProgram r.program) (.tensor Y Bx) 0).map (WPos.content f))[_]? = _
          rw [List.getElem?_map, tgtL, runTgt, List.map_append, List.getElem?_append_left]
          · simp only [tgtL, List.getElem?_map] at this ⊢; exact this
          · have := (List.getElem?_eq_some_iff.mp this).1
            simpa [tgtL] using this
      · intro q hq hpos kd hkd
        have hqM := reachM q hq (by intro e; rw [e] at hkd; exact List.not_mem_nil hkd)
        subst hqM
        rw [occMM, List.mem_singleton] at hkd
        subst hkd
        have h1 := lenOne _ (.inr rfl)
        refine .inl ⟨kM, 1, (0, false), ⟨.inl ⟨q, (h.crossM q).mpr rfl, by omega⟩, q, .inl ((h.crossM q).mpr rfl), ?_⟩,
          fun p hp => ?_⟩
        · rw [hdual, h.prog]; rw [occMM]; exact List.mem_singleton_self _
        · rw [h1] at hp
          have hp0 : p = 0 := by omega
          subst hp0
          rw [h1]
          simp only [occPos, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [List.getElem?_append_right (by rw [hold.1]), hold.1, Nat.sub_self]; rfl
    · exact faceCoverAt_ofFace h.prog hf ((h.lenIff f).mp hf) (hreadO f hD hB) (h.tag f hD hB) (hlegO f hD hB)
        (fun q κ c sd hs _ => sideT q κ c sd hs) hcov t ht

end Faces

end SymPlGH.Paper.Section14Record
