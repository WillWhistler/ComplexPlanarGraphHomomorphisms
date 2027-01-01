module

public import SymPlGH.Paper.Section14RecordMoveWLPLeafTyped
public import SymPlGH.Paper.Section14RecordMoveWLPInvStage
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionBelow
public import SymPlGH.Paper.Section14RecordMoveWLPRecFacts
public import SymPlGH.Paper.Section14RecordMoveWLPBigonRead

/-!
# The invariants after the move at an unshaded doubled leaf, for the emission of the kit (Lemma 14.23)

The emission of the kit (`leafEmission`, (B5) with the readout of (B2)) obeys the laws that the move at an unshaded
doubled leaf asks of the emitted vector, when the record keeps the invariants between the stages, its forms are sound
and its bigon reads, from the near side of the string `U` of the hub, the items before it and then the rest
(`BigonRead`). So the
record after the move keeps the invariants between the stages and its forms are sound
(`wlpStep_stageInv_leafEmission`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Run

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The run of the emission refers backwards in the program and keeps the wires in their banks**; with an exposed
wire it writes the letter of the wire and its dual after the aligned program. -/
theorem leafRun_banks (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record} {d : ℕ} (hB : Backward r.program)
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length)
    (hR : OptBank bank true (r.bigonForm d).right) (hL : OptBank bank false (r.bigonForm d).left) :
    Backward (r.leafRun ops cT d).1.program ∧ OptBank bank true (r.leafRun ops cT d).2.right ∧
      OptBank bank false (r.leafRun ops cT d).2.left ∧
      ∀ m, (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m →
        (r.leafAligned ops d).1.program.length + 2 ≤ (r.leafRun ops cT d).1.program.length := by
  obtain ⟨b₁, o₁, R₁, L₁⟩ := wlpRotStep_progOn ops r (r.bigonForm d) _ hB hon hl₁ hR hL
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  have b₁' : Backward s₁.program := b₁
  have o₁' : ProgAll (MagicBlocks.OnWord letters) s₁.program := o₁
  have R₁' : OptBank bank true f₁.right := R₁
  have L₁' : OptBank bank false f₁.left := L₁
  obtain ⟨⟨m₁, p₁, -⟩, -⟩ := wlpRotStep_grow ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  have p₁' : s₁.program = r.program ++ m₁ := p₁
  set x₂ := emitStep ops cT (r.hubSide d) s₁ f₁ with hx₂
  -- the emission
  have E : Backward x₂.1.program ∧ ProgAll (MagicBlocks.OnWord letters) x₂.1.program ∧
      ∃ more, x₂.1.program = s₁.program ++ more := by
    cases hw : f₁.sideWire (r.hubSide d) with
    | none =>
      have : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
      rw [this]; exact ⟨b₁', o₁', [], by simp⟩
    | some m =>
      have hx : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire !(r.hubSide d)) := by
        show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
        rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
      have hmB : ∃ sd, bank sd m := by
        cases hsd : r.hubSide d
        · rw [hsd] at hw; exact ⟨false, L₁' m hw⟩
        · rw [hsd] at hw; exact ⟨true, R₁' m hw⟩
      obtain ⟨sd, hmB⟩ := hmB
      have hoB : ∀ a, f₁.sideWire (!(r.hubSide d)) = some a → ∃ sd, bank sd a := fun a ha =>
        ⟨_, sideWire_other_bank R₁' L₁' _ a ha⟩
      refine ⟨by rw [hx]; exact backward_append b₁' (emitWords_refs K s₁.program m _), ?_, ⟨_, hx⟩⟩
      rw [hx]
      intro p hp
      by_cases hold : p < s₁.program.length
      · rw [WordProgram.word_append _ _ hold]; exact o₁' p hold
      · rw [List.length_append, emitWords_length] at hp
        have h1 : (f₁.sideWire (!(r.hubSide d))).toList.length ≤ 1 := by
          cases f₁.sideWire (!(r.hubSide d)) <;> simp
        have hMl : MagicBlocks.OnWord letters [K.wire m] := by
          intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl sd m hmB
        rcases (by omega : p = s₁.program.length ∨ p = s₁.program.length + 1 ∨ p = s₁.program.length + 2) with
          rfl | rfl | rfl
        · rw [emitWords_word₀]; exact hMl
        · rw [emitWords_word₁]; exact onWord_dualWord hMl
        · cases ho : f₁.sideWire (!(r.hubSide d)) with
          | none => rw [ho] at hp; simp at hp
          | some a =>
            obtain ⟨sa, ha⟩ := hoB a ho
            rw [emitWords_word₂]
            intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl sa a ha
  obtain ⟨b₂, o₂, m₂, p₂⟩ := E
  -- the last rotation
  set l₃ := r.emitMoved d (r.hubSide d) (f₁.sideWire (r.hubSide d)) (s₁.program.length + 1)
  have hl₃ : ∀ x ∈ l₃, x.1 < x₂.1.program.length := by
    intro x hx
    have hlen : s₁.program.length + 2 ≤ x₂.1.program.length ∨ l₃ = r.leafUPairs d := by
      cases hw : f₁.sideWire (r.hubSide d) with
      | none =>
        right; show r.emitMoved d _ _ _ = _; unfold Record.emitMoved; rw [hw]; simp
      | some m =>
        left
        have : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire !(r.hubSide d)) := by
          show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
          rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
        rw [this, List.length_append, emitWords_length]; omega
    have hU : ∀ x ∈ r.leafUPairs d, x.1 < x₂.1.program.length := fun x hx => by
      have := hlU x hx; rw [p₂, p₁']; simp; omega
    rcases hlen with hlen | hlen
    · unfold l₃ Record.emitMoved at hx
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · simp only [List.mem_singleton] at hx; subst hx; show s₁.program.length + 1 < _; omega
        · simp at hx
      · exact hU x hx
    · rw [hlen] at hx; exact hU x hx
  have xB : OptBank bank true x₂.2.right ∧ OptBank bank false x₂.2.left := by
    cases hw : f₁.sideWire (r.hubSide d) with
    | none =>
      have : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
      rw [this]; exact ⟨R₁', L₁'⟩
    | some m =>
      show OptBank bank true (emitStep ops cT (r.hubSide d) s₁ f₁).2.right ∧
        OptBank bank false (emitStep ops cT (r.hubSide d) s₁ f₁).2.left
      rw [emitStep_unfold ops cT _ s₁ f₁ hw]
      exact emitForm_banks _ _ _ (sideWire_other_bank R₁' L₁' _)
  obtain ⟨b₃, -, R₃, L₃⟩ := wlpRotStep_progOn ops x₂.1 x₂.2 l₃ b₂ o₂ hl₃ xB.1 xB.2
  obtain ⟨⟨m₃, p₃, -⟩, -⟩ := wlpRotStep_grow ops x₂.1 x₂.2 l₃
  refine ⟨b₃, R₃, L₃, fun m hw => ?_⟩
  have hx : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire !(r.hubSide d)) := by
    show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
    rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
  show s₁.program.length + 2 ≤ (wlpRotStep ops x₂.1 x₂.2 l₃).1.program.length
  rw [p₃, hx, List.length_append, List.length_append, emitWords_length]
  omega


/-- **The emission writes no empty nodes.** -/
theorem emitStep_noEmpty (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool) {s : Record}
    (h : NoEmpty s.program) (f : BVForm) : NoEmpty (emitStep ops cT side s f).1.program := by
  cases hw : f.sideWire side with
  | none =>
    have : emitStep ops cT side s f = (s, f) := by unfold emitStep; rw [hw]
    rw [this]; exact h
  | some m =>
    rw [emitStep_unfold ops cT side s f hw, Record.pushExprs_program]
    refine h.append ?_
    intro n hn
    simp only [emitWords, List.mem_append, List.mem_cons, List.mem_map, Option.mem_toList, List.not_mem_nil,
      or_false] at hn
    rcases hn with (rfl | rfl) | ⟨a, -, rfl⟩ <;> intro e <;> cases e

/-- **The run of the emission writes no empty nodes.** -/
theorem leafRun_noEmpty (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) {r : Record} (d : ℕ)
    (h : NoEmpty r.program) : NoEmpty (r.leafRun ops cT d).1.program :=
  wlpRotStep_noEmpty ops (emitStep_noEmpty ops cT _ (wlpRotStep_noEmpty ops h _ _) _) _ _

end Run

/-! ## The move -/

section Move

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r r' : Record} {d : ℕ}

/-- **The record after the move at an unshaded doubled leaf, for the emission of the kit, keeps the invariants between
the stages, and its forms are sound**, when the record keeps them, its forms are sound, it has the cleared shape at
the leaf and its bigon is read from the near side of `U`. -/
theorem wlpStep_stageInv_leafEmission (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hI : StageInv K letters r) (hFS : r.FormsSound K Kt) (hS : LeafShape r d)
    (hth : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) → 0 < th.leaves ∨ th = .nil)
    (hbr : BigonRead K r d) (h : wlpStep ops (leafEmission ops cT dT) r d = some r') :
    StageInv K letters r' ∧ r'.FormsSound K Kt := by
  have hF : LeafFaces r d (r.leafU d) := hS.faces
  have hP : LeafForms r d := leafForms_of hFS.2 hF
  have hfm : r.bigonForm d ∈ r.forms := hP.bigonMem
  have hnode : (r.bigonForm d).node = (r.faceWith d).2.2 := hP.bigonNode
  obtain ⟨hn, hm⟩ := fb_lt hI hP
  have hne : (r.bigonForm d).node ≠ (r.bigonForm d).map := fun e =>
    (hI.mapsFree _ hfm).2.2 _ hF.bigon.1 (e ▸ hnode)
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hf : r.FormSoundAt K Kt (r.bigonForm d) := ((formsSound_iff K Kt r).mp hFS).1 _ hfm
  have hR : OptBank (kbankW K) true (r.bigonForm d).right := fun b hb => (hI.formsInBanks _ hfm).1 b hb
  have hL : OptBank (kbankW K) false (r.bigonForm d).left := fun b hb => (hI.formsInBanks _ hfm).2 b hb
  have hgen : K.gen (nodeValue K r (r.bigonForm d).map).src (nodeValue K r (r.bigonForm d).map).tgt
      (nodeValue K r (r.bigonForm d).map).f := hI.formsGen _ hfm
  have hon : ProgAll (MagicBlocks.OnWord letters) r.program := hI.programOn
  obtain ⟨hl₁, hlU⟩ := hbr.nodes
  have hcw : ∀ x : ℕ × Bool, x.1 < r.program.length → crossWord r.program x.1 x.2 ≠ [] := by
    intro x hx
    have hw := hI.wordsNonempty x.1 hx
    unfold crossWord
    split
    · simpa [WordNode.dualWord] using hw
    · exact hw
  have hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [] := fun x hx =>
    hcw x (hl₁ x hx)
  have hlUne : ∀ x ∈ r.leafUPairs d, crossWord r.program x.1 x.2 ≠ [] := fun x hx => hcw x (hlU x hx)
  have hIlt : ∀ it ∈ (r.leafInterval d).flatMap (fun t => t.2.ritems), it.node < r.program.length := by
    intro it hit
    have h₁ : it ∈ (r.faceWith d).2.1.flatten := hF.bigonItems.symm.subset (List.mem_append_left _ hit)
    exact (item_node_key hI.treesBelow hI.itemsOfTrees (List.mem_flatMap.mpr ⟨_, hF.bigon.1, h₁⟩)).1
  obtain ⟨T₁, T₂, TU, Ns, hc, hTT, hw₁, hne₁, hwU, hneU, hNs⟩ := hbr.legs
  obtain ⟨S, tgt, hc', hm'⟩ := hI.formItems _ hfm
  rw [hc] at hc'
  cases hc'
  -- the strings of the bigon
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed _ hf.1
  rw [hc] at hce; cases hce
  obtain ⟨ms, mt, hme, hms, hmt, hmon⟩ := hO.typed _ hf.2.1
  rw [hm'] at hme; cases hme
  have hv : (nodeValue K r (r.bigonForm d).node).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hct, itemsWord_app, hw₁]
  have hJ : (nodeValue K r (r.bigonForm d).map).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hmt, itemsWord_app, hw₁]
  have hRY : itemsWord r.program T₂ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) =
      itemsString r.program (r.leafUPairs d) ++ itemsWord r.program Ns.flatten := by
    rw [← hw₁, ← itemsWord_app, hTT, itemsWord_app, hwU]
  -- the laws of the emission
  have hl := leafEmission_refs ops cT dT r d hn hm hne
  have hLL := leafEmission_legs hK hdim PL ops hrot M hbl cT dT hO hf hR hL hgen hon hl₁ hlU hl₁ne hlUne hIlt
    (itemsString_wlpItemPair_eq r r.program _) hc hm' hTT hw₁ hne₁ hwU hneU hNs
  have hML := leafEmission_mapLegs hK hdim PL ops hrot M hbl cT dT hO hf hR hL hgen hon hl₁ hlU hl₁ne hlUne hc hm'
    hTT hw₁ hne₁ hwU hneU
  have hFL := leafEmission_formLaw hK hdim PL ops M hbl cT dT ⟨hI.backward, hI.exprsBelow⟩ hf hR hL hgen hl₁ hv hJ
    (onWord_itemsString hon _ hl₁) hRY hlU rfl (onWord_itemsString hon _ hlU)
  have hTL := leafEmission_typedLaw hK hdim PL ops hrot M hbl cT dT hO hI.exprTyped hI.exprBackward hne hf hR hL hgen
    hon hl₁ hlU hl₁ne hlUne hc hm' hTT hw₁ hne₁ hwU hneU
  have hnd₁ : (r.below (r.exprs.length + 1) (r.bigonForm d).node).Nodup := by
    rw [hnode]
    exact (List.nodup_flatMap.mp hI.belowSep.1).1 _ (List.mem_map_of_mem hF.bigon.1)
  have hnd₂ : (r.below (r.exprs.length + 1) (r.bigonForm d).map).Nodup :=
    (List.nodup_flatMap.mp hI.belowSep.2.1).1 _ (List.mem_map_of_mem hfm)
  have hb := leafEmission_below ops cT dT hI.exprBackward hn hm hne hnd₁ hnd₂
  -- the program and the expressions of the emission
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -⟩⟩ := leafRun_grow ops cT r d
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  have hp' : r.program ++ (leafEmission ops cT dT).prog r d = (r.leafRun ops cT d).1.program := hp
  have he' : (leafEmission ops cT dT).exprs r d = (r.leafRun ops cT d).1.exprs.drop r.exprs.length := rfl
  obtain ⟨bB, bR, bL, blen⟩ := leafRun_banks ops cT hbl hI.backward hon hl₁ hlU hR hL
  have hOr := (leafRun_typed hK hdim PL ops hrot M hbl cT hO hf hR hL hgen hon hl₁ hlU hl₁ne hlUne hc hm' hTT hw₁
    hne₁ hwU hneU).1
  have hlkB : Backward (r.program ++ (leafEmission ops cT dT).prog r d) := by rw [hp']; exact bB
  have hlkE : ∀ e ∈ (leafEmission ops cT dT).exprs r d,
      e.NodesBelow (r.program ++ (leafEmission ops cT dT).prog r d).length := by
    intro e hmem
    rw [hp']
    rw [he'] at hmem
    exact hOr.below e (List.mem_of_mem_drop hmem)
  have hro : ∀ x, (leafEmission ops cT dT).readout r d = some x →
      x.2 < (r.program ++ (leafEmission ops cT dT).prog r d).length := by
    intro x hx
    rw [hp']
    change ((r.leafAligned ops d).2.sideWire (r.hubSide d)).map (fun m =>
      (dT (r.hubSide d) m, (r.leafAligned ops d).1.program.length + 1)) = some x at hx
    cases hw : (r.leafAligned ops d).2.sideWire (r.hubSide d) with
    | none => rw [hw] at hx; cases hx
    | some m =>
      rw [hw] at hx
      cases hx
      have := blen m hw
      show (r.leafAligned ops d).1.program.length + 1 < _
      omega
  have hEb : FormBanks K (r.wlpFE (leafEmission ops cT dT) d) := ⟨bR, bL⟩
  have hlkNE : NoEmpty ((leafEmission ops cT dT).prog r d) := by
    have hN := leafRun_noEmpty ops cT d (noEmpty_of_words_nonempty hI.wordsNonempty)
    intro n hn
    exact hN n (List.mem_of_mem_drop hn)
  exact wlpStep_stageInv ops hrot hK hdim PL M hbl hI hFS hS hth hl hLL hML hFL hTL hb hlkB hlkE
    (leafEmission_arity ops cT dT r d) (leafEmission_progOn ops cT dT hbl hI.backward hon hl₁ hlU hR hL) hro hEb
    hlkNE h

end Move

end SymPlGH.Paper.Section14Record
