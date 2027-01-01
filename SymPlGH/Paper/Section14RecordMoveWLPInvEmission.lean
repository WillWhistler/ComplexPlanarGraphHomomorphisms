module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLegs
public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsRot

/-!
# The map and the form of the emitted vector (proof of Lemma 14.23, `Boxes`, Step 1 (c))

The run of the emission (`Record.leafRun`) gives the map of the form of the emitted vector the target items of its
node (`leafRun_typed_map`, `leafEmission_mapLegs`), and the form of the emitted vector is sound with a generated map
(`leafEmission_formLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem leafRun_typed_map (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {r : Record} {d : ℕ} (hO : OldExprs K r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length)
    (hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [])
    (hlUne : ∀ x ∈ r.leafUPairs d, crossWord r.program x.1 x.2 ≠ [])
    {S T₁ T₂ TU : List Item} {Ns : List (List Item)}
    (hc : r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K (r.bigonForm d).map = some (S, T₁ ++ T₂)) (hTT : T₂ ++ T₁ = TU ++ Ns.flatten)
    (hw₁ : itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair))
    (hne₁ : ∀ it ∈ T₁, it.word r.program ≠ [])
    (hwU : itemsWord r.program TU = itemsString r.program (r.leafUPairs d))
    (hneU : ∀ it ∈ TU, it.word r.program ≠ []) :
    OldExprs K (r.leafRun ops cT d).1 ∧
      (r.leafRun ops cT d).1.exprLegs K (r.leafRun ops cT d).2.node =
        some ([], Ns.flatten ++ ((r.leafAligned ops d).2.sideWire (r.hubSide d)).toList.map
          (fun _ => Item.node ((r.leafAligned ops d).1.program.length + 1) false) ++ TU) ∧
      ∃ S', (r.leafRun ops cT d).1.exprLegs K (r.leafRun ops cT d).2.map =
        some (S', Ns.flatten ++ ((r.leafAligned ops d).2.sideWire (r.hubSide d)).toList.map
          (fun _ => Item.node ((r.leafAligned ops d).1.program.length + 1) false) ++ TU) := by
  -- the words of the bigon
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed _ hf.1
  rw [hc] at hce; cases hce
  obtain ⟨ms, mt, hme, hms, hmt, hmon⟩ := hO.typed _ hf.2.1
  rw [hm] at hme; cases hme
  have hTU_in : ∀ it ∈ TU ++ Ns.flatten, it.InProgram r.program := by
    rw [← hTT]; intro it h
    rcases List.mem_append.mp h with h | h
    · exact hcon it (List.mem_append_right _ (List.mem_append_right _ h))
    · exact hcon it (List.mem_append_right _ (List.mem_append_left _ h))
  have hv : (nodeValue K r (r.bigonForm d).node).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hct, itemsWord_app, hw₁]
  have hJ : (nodeValue K r (r.bigonForm d).map).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hmt, itemsWord_app, hw₁]
  have hRY : itemsWord r.program T₂ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) =
      itemsString r.program (r.leafUPairs d) ++ itemsWord r.program Ns.flatten := by
    rw [← hw₁, ← itemsWord_app, hTT, itemsWord_app, hwU]
  have hQ := onWord_itemsString hon _ hl₁
  obtain ⟨aS, aR, aL, aG, aJt, aNt, aW, aE⟩ :=
    leafAligned_spec hK hdim PL ops MC hbl ⟨hO.backward, hO.below⟩ hf hR hL hgen hl₁ hv hJ hQ hRY
  obtain ⟨tO, tN, S₁, tM⟩ := wlpRotStep_typed ops hrot MC hO hf hR hL _ hl₁ hon hl₁ne hc hm hw₁ hne₁
  rw [hTT] at tN tM
  obtain ⟨b₁, o₁, -, -⟩ := wlpRotStep_progOn ops r (r.bigonForm d) _ hO.backward hon hl₁ hR hL
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  have tO' : OldExprs K s₁ := tO
  have tN' : s₁.exprLegs K f₁.node = some ([], TU ++ Ns.flatten) := tN
  have tM' : s₁.exprLegs K f₁.map = some (S₁, TU ++ Ns.flatten) := tM
  have o₁' : ProgAll (MagicBlocks.OnWord letters) s₁.program := o₁
  obtain ⟨⟨more₁, hmore₁⟩, -⟩ := aE
  have hlU₁ : ∀ x ∈ r.leafUPairs d, x.1 < s₁.program.length := fun x hx => by
    have := hlU x hx; rw [hmore₁, List.length_append]; omega
  have hTUw₁ : itemsWord s₁.program TU = itemsString s₁.program (r.leafUPairs d) := by
    rw [hmore₁, itemsWord_append_prog _ _ _ (fun it h => hTU_in it (List.mem_append_left _ h)),
      itemsString_progExt _ _ _ hlU, hwU]
  have hneU₁ : ∀ it ∈ TU, it.word s₁.program ≠ [] := fun it h => by
    rw [hmore₁, Item.word_append _ _ _ (hTU_in it (List.mem_append_left _ h))]; exact hneU it h
  have hlUne₁ : ∀ x ∈ r.leafUPairs d, crossWord s₁.program x.1 x.2 ≠ [] := fun x hx => by
    have e : crossWord s₁.program x.1 x.2 = crossWord r.program x.1 x.2 := by
      simp only [crossWord, hmore₁, WordProgram.word_append _ _ (hlU x hx)]
    rw [e]; exact hlUne x hx
  -- the emission and the last rotation
  set x₂ := emitStep ops cT (r.hubSide d) s₁ f₁ with hx₂
  have hrun : r.leafRun ops cT d = wlpRotStep ops x₂.1 x₂.2
      (r.emitMoved d (r.hubSide d) (f₁.sideWire (r.hubSide d)) (s₁.program.length + 1)) := rfl
  obtain ⟨b₂, o₂, R₂, L₂⟩ := emitStep_progOn ops cT hbl (r.hubSide d) b₁ o₁' aR aL
  rw [hrun]
  cases hw : f₁.sideWire (r.hubSide d) with
  | none =>
    have hx : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
    have hmv : r.emitMoved d (r.hubSide d) none (s₁.program.length + 1) = r.leafUPairs d := by
      unfold Record.emitMoved; simp
    rw [hmv, hx]
    obtain ⟨u₁, u₂, S'', u₃⟩ := wlpRotStep_typed ops hrot MC tO' aS aR aL (r.leafUPairs d) hlU₁ o₁' hlUne₁ tN' tM'
      hTUw₁ hneU₁
    refine ⟨u₁, ?_, S'', ?_⟩
    · rw [u₂]; simp
    · rw [u₃]; simp
  | some m =>
    have hmv : r.emitMoved d (r.hubSide d) (some m) (s₁.program.length + 1) =
        (if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d := by
      unfold Record.emitMoved; cases r.hubSide d <;> simp
    rw [hmv]
    have hpD : x₂.1.program.length = s₁.program.length + 2 + (f₁.sideWire (!(r.hubSide d))).toList.length := by
      show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program.length = _
      rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]
      show (s₁.program ++ _).length = _
      rw [List.length_append, emitWords_length]; omega
    have hprog₂ : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire (!(r.hubSide d))) := by
      show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
      rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
    have hDw : x₂.1.program.word (s₁.program.length + 1) = WordNode.dualWord [K.wire m] := by
      rw [hprog₂]; exact emitWords_word₁ K s₁.program m _
    have hTU_in₁ : ∀ it ∈ TU ++ Ns.flatten, it.InProgram s₁.program := fun it h => by
      rw [hmore₁]; exact (hTU_in it h).append _
    have hlU₂ : ∀ x ∈ r.leafUPairs d, x.1 < x₂.1.program.length := fun x hx => by
      have := hlU₁ x hx; omega
    have hTUw₂ : itemsWord x₂.1.program TU = itemsString x₂.1.program (r.leafUPairs d) := by
      rw [hprog₂, itemsWord_append_prog _ _ _ (fun it h => hTU_in₁ it (List.mem_append_left _ h)),
        itemsString_progExt _ _ _ hlU₁, hTUw₁]
    have hneU₂ : ∀ it ∈ TU, it.word x₂.1.program ≠ [] := fun it h => by
      rw [hprog₂, Item.word_append _ _ _ (hTU_in₁ it (List.mem_append_left _ h))]; exact hneU₁ it h
    have hlUne₂ : ∀ x ∈ r.leafUPairs d, crossWord x₂.1.program x.1 x.2 ≠ [] := fun x hx => by
      have e : crossWord x₂.1.program x.1 x.2 = crossWord s₁.program x.1 x.2 := by
        simp only [crossWord, hprog₂, WordProgram.word_append _ _ (hlU₁ x hx)]
      rw [e]; exact hlUne₁ x hx
    have hDne : WordNode.dualWord [K.wire m] ≠ [] := by simp [WordNode.dualWord]
    -- the four emissions
    have key : ∀ (T₁' T₂' : List Item), OldExprs K x₂.1 → x₂.1.FormSoundAt K Kt x₂.2 →
        x₂.1.exprLegs K x₂.2.node = some ([], T₁' ++ T₂') → (∃ S', x₂.1.exprLegs K x₂.2.map = some (S', T₁' ++ T₂')) →
        itemsWord x₂.1.program T₁' = itemsString x₂.1.program
          ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d) →
        (∀ it ∈ T₁', it.word x₂.1.program ≠ []) →
        OldExprs K (wlpRotStep ops x₂.1 x₂.2
          ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).1 ∧
        (wlpRotStep ops x₂.1 x₂.2 ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++
          r.leafUPairs d)).1.exprLegs K (wlpRotStep ops x₂.1 x₂.2
            ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).2.node =
          some ([], T₂' ++ T₁') ∧
        ∃ S'', (wlpRotStep ops x₂.1 x₂.2 ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++
          r.leafUPairs d)).1.exprLegs K (wlpRotStep ops x₂.1 x₂.2
            ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).2.map =
          some (S'', T₂' ++ T₁') := by
      intro T₁' T₂' hO₂ hS₂ hN₂ ⟨S', hM₂⟩ hw' hne'
      have hl₃ : ∀ x ∈ (if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d,
          x.1 < x₂.1.program.length := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx; show s₁.program.length + 1 < _; omega
          · simp at hx
        · exact hlU₂ x hx
      have hl₃ne : ∀ x ∈ (if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d,
          crossWord x₂.1.program x.1 x.2 ≠ [] := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx
            simp only [crossWord, Bool.false_eq_true, ite_false, hDw]; exact hDne
          · simp at hx
        · exact hlUne₂ x hx
      exact wlpRotStep_typed ops hrot MC hO₂ hS₂ R₂ L₂ _ hl₃ o₂ hl₃ne hN₂ hM₂ hw' hne'
    have hDit : (Item.node (s₁.program.length + 1) false).word x₂.1.program = WordNode.dualWord [K.wire m] := hDw
    have hcrossD : crossWord x₂.1.program (s₁.program.length + 1) false = WordNode.dualWord [K.wire m] := by
      simp only [crossWord, Bool.false_eq_true, ite_false, hDw]
    cases hs : r.hubSide d
    · -- the left side
      rw [hs] at hw R₂ L₂ key
      have ex : x₂ = emitStep ops cT false s₁ f₁ := by rw [hx₂, hs]
      rw [ex] at key ⊢
      have hLm : f₁.left = some m := hw
      simp only [Bool.false_eq_true, ite_false, List.nil_append] at key ⊢
      cases hRo : f₁.right with
      | some a =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_left_some_typed hK hdim PL ops MC hbl cT tO' aS hRo (aR a hRo) hLm
          (aL m hLm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_left_some hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRo (aR a hRo)
          hLm (aL m hLm) aG
        rw [List.append_assoc] at e₂ e₃
        have := key TU (Ns.flatten ++ [Item.node (s₁.program.length + 1) false]) e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hTUw₂) (by rw [← ex]; exact hneU₂)
        obtain ⟨t₁, t₂, S'', t₃⟩ := this
        exact ⟨t₁, by rw [t₂]; simp, S'', by rw [t₃]; simp⟩
      | none =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_left_none_typed hK hdim PL ops MC hbl cT tO' aS hRo hLm
          (aL m hLm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_left_none hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRo
          hLm (aL m hLm) aG
        rw [List.append_assoc] at e₂ e₃
        have := key TU (Ns.flatten ++ [Item.node (s₁.program.length + 1) false]) e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hTUw₂) (by rw [← ex]; exact hneU₂)
        obtain ⟨t₁, t₂, S'', t₃⟩ := this
        exact ⟨t₁, by rw [t₂]; simp, S'', by rw [t₃]; simp⟩
    · -- the right side
      rw [hs] at hw R₂ L₂ key
      have ex : x₂ = emitStep ops cT true s₁ f₁ := by rw [hx₂, hs]
      rw [ex] at key ⊢
      have hRm : f₁.right = some m := hw
      simp only [ite_true] at key ⊢
      have hw' : itemsWord x₂.1.program ([Item.node (s₁.program.length + 1) false] ++ TU) =
          itemsString x₂.1.program ([(s₁.program.length + 1, false)] ++ r.leafUPairs d) := by
        rw [itemsWord_app, hTUw₂]
        simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, itemsString, List.cons_append,
          List.nil_append, hDit, hcrossD]
      have hne' : ∀ it ∈ [Item.node (s₁.program.length + 1) false] ++ TU, it.word x₂.1.program ≠ [] := by
        intro it h
        rcases List.mem_append.mp h with h | h
        · simp only [List.mem_singleton] at h; subst h; rw [hDit]; exact hDne
        · exact hneU₂ it h
      cases hLo : f₁.left with
      | some a =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_right_some_typed hK hdim PL ops MC hbl cT tO' aS hRm (aR m hRm) hLo
          (aL a hLo) aG tM'
        obtain ⟨xS, -⟩ := emitStep_right_some hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRm (aR m hRm)
          hLo (aL a hLo) aG
        rw [← List.append_assoc] at e₂ e₃
        have := key ([Item.node (s₁.program.length + 1) false] ++ TU) Ns.flatten e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hw') (by rw [← ex]; exact hne')
        obtain ⟨t₁, t₂, S'', t₃⟩ := this
        exact ⟨t₁, by rw [t₂]; simp, S'', by rw [t₃]; simp⟩
      | none =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_right_none_typed hK hdim PL ops MC hbl cT tO' aS hRm hLo
          (aR m hRm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_right_none hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRm hLo
          (aR m hRm) aG
        rw [← List.append_assoc] at e₂ e₃
        have := key ([Item.node (s₁.program.length + 1) false] ++ TU) Ns.flatten e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hw') (by rw [← ex]; exact hne')
        obtain ⟨t₁, t₂, S'', t₃⟩ := this
        exact ⟨t₁, by rw [t₂]; simp, S'', by rw [t₃]; simp⟩

/-- **The map of the form of the emitted vector has the target items of its node.** -/
theorem leafEmission_mapLegs (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r : Record} {d : ℕ}
    (hO : OldExprs K r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length)
    (hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [])
    (hlUne : ∀ x ∈ r.leafUPairs d, crossWord r.program x.1 x.2 ≠ [])
    {S T₁ T₂ TU : List Item} {Ns : List (List Item)}
    (hc : r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K (r.bigonForm d).map = some (S, T₁ ++ T₂)) (hTT : T₂ ++ T₁ = TU ++ Ns.flatten)
    (hw₁ : itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair))
    (hne₁ : ∀ it ∈ T₁, it.word r.program ≠ [])
    (hwU : itemsWord r.program TU = itemsString r.program (r.leafUPairs d))
    (hneU : ∀ it ∈ TU, it.word r.program ≠ []) :
    LeafMapLegs K (leafEmission ops cT dT) r d := by
  obtain ⟨-, tN, S', tM⟩ := leafRun_typed_map hK hdim PL ops hrot MC hbl cT hO hf hR hL hgen hon hl₁ hlU hl₁ne hlUne
    hc hm hTT hw₁ hne₁ hwU hneU
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  have hE : r.Extends (r.leafRun ops cT d).1 := ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  have hp' : (r.wlpS₀ (leafEmission ops cT dT) d).program = (r.leafRun ops cT d).1.program := hp
  have he' : (r.wlpS₀ (leafEmission ops cT dT) d).exprs = (r.leafRun ops cT d).1.exprs := he
  have hFE : r.wlpFE (leafEmission ops cT dT) d = (r.leafRun ops cT d).2 := rfl
  refine ⟨fun T hT => ⟨S', ?_⟩⟩
  rw [hFE, exprLegs_congr_wlp hp' he'] at hT ⊢
  rw [tN] at hT
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hT)
  exact tM

/-- **The form of the emitted vector is sound, with a generated map.** -/
theorem leafEmission_formLaw (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r : Record} {d : ℕ}
    (hg : WlpGood r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) {R₁ Pu Y : Word}
    (hv : (nodeValue K r (r.bigonForm d).node).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hJ : (nodeValue K r (r.bigonForm d).map).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hQ : MagicBlocks.OnWord letters (itemsString r.program ((r.bigonPre d).map r.wlpItemPair)))
    (hRY : R₁ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) = Pu ++ Y)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length) (hPu : itemsString r.program (r.leafUPairs d) = Pu)
    (hQu : MagicBlocks.OnWord letters Pu) :
    LeafFormLaw K Kt Gen (leafEmission ops cT dT) r d := by
  have key : (r.leafRun ops cT d).1.FormSoundAt K Kt (r.leafRun ops cT d).2 ∧
      Gen (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.map) := by
    cases hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) with
    | none =>
      obtain ⟨a, -, -, b, -⟩ := leafRun_none hK hdim PL ops MC hbl cT hg hf hR hL hgen hl₁ hv hJ hQ hRY hlU hPu hQu hM
      exact ⟨a, b⟩
    | some m =>
      obtain ⟨a, -, -, b, -⟩ := leafRun_some hK hdim PL ops MC hbl cT hg hf hR hL hgen hl₁ hv hJ hQ hRY hlU hPu hQu hM
      exact ⟨a, b⟩
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  have hE : r.Extends (r.leafRun ops cT d).1 := ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  have hp' : (r.wlpS₀ (leafEmission ops cT dT) d).program = (r.leafRun ops cT d).1.program := hp
  have he' : (r.wlpS₀ (leafEmission ops cT dT) d).exprs = (r.leafRun ops cT d).1.exprs := he
  refine ⟨formSoundAt_congr_pe hp' he' key.1, ?_⟩
  rw [show r.wlpFE (leafEmission ops cT dT) d = (r.leafRun ops cT d).2 from rfl, nodeValue_congr_wlp hp' he']
  exact key.2

end SymPlGH.Paper.Section14Record
