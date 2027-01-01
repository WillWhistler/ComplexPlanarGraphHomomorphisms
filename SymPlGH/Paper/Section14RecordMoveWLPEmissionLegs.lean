module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRefs
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotTyped

/-!
# The items of the emission (proof of Lemma 14.23, Step 1 (c))

The nodes the emission writes have their items, whose words are the strings of their values:

* a rotation of a form whose node reads the items `T₁ T₂` (and whose map reads `S` to `T₁ T₂`), `T₁` spelling the
  string of the rotated items, keeps the record well typed, and the rotated node reads `T₂ T₁` (`wlpRotStep_typed`);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem emitItems_nil {ws : WordProgram} {A : List Item} (h : (itemsWord ws A).length = 0)
    (hne : ∀ it ∈ A, it.word ws ≠ []) : A = [] := by
  cases A with
  | nil => rfl
  | cons a A =>
    exfalso
    simp only [itemsWord, List.flatMap_cons, List.length_append] at h
    exact hne a List.mem_cons_self (List.length_eq_zero_iff.mp (by omega))

/-- Well typedness depends on the program and the expressions only. -/
theorem wellTyped_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : r.WellTyped K) : r'.WellTyped K := by
  intro i hi
  rw [he] at hi
  obtain ⟨src, tgt, h₁, h₂, h₃, h₄⟩ := h i hi
  refine ⟨src, tgt, by rw [exprLegs_eq_of K hp he]; exact h₁, ?_, ?_, ?_⟩
  · rw [hp, nodeValue_congr_progExprs K hp he]; exact h₂
  · rw [hp, nodeValue_congr_progExprs K hp he]; exact h₃
  · rw [hp]; exact h₄

theorem oldExprs_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : OldExprs K r) : OldExprs K r' :=
  ⟨by rw [hp]; exact h.backward, by rw [hp, he]; exact h.below, wellTyped_congr_pe hp he h.typed, h.detached⟩

/-- **A rotation step keeps the record well typed**, and the rotated node reads the rotated items. -/
theorem wlpRotStep_typed (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (MC : MapClosure K.A.dim letters Gen) {s : Record} (hO : OldExprs K s) {fm : BVForm} (hf : s.FormSoundAt K Kt fm)
    (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) (l : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1 < s.program.length) (hon : ProgAll (MagicBlocks.OnWord letters) s.program)
    (hlne : ∀ x ∈ l, crossWord s.program x.1 x.2 ≠ []) {S T₁ T₂ : List Item} (hc : s.exprLegs K fm.node = some ([], T₁ ++ T₂))
    (hm : s.exprLegs K fm.map = some (S, T₁ ++ T₂)) (hw : itemsWord s.program T₁ = itemsString s.program l)
    (hne : ∀ it ∈ T₁, it.word s.program ≠ []) :
    OldExprs K (wlpRotStep ops s fm l).1 ∧
      (wlpRotStep ops s fm l).1.exprLegs K (wlpRotStep ops s fm l).2.node = some ([], T₂ ++ T₁) ∧
      ∃ S', (wlpRotStep ops s fm l).1.exprLegs K (wlpRotStep ops s fm l).2.map = some (S', T₂ ++ T₁) := by
  cases l with
  | nil =>
    have hT : T₁ = [] := emitItems_nil (by rw [hw]; rfl) hne
    subst hT
    exact ⟨hO, by simpa [wlpRotStep] using hc, S, by simpa [wlpRotStep] using hm⟩
  | cons y l =>
    obtain ⟨hB', ⟨mo, hmo⟩, hp⟩ := wlpDualNode_spec hO.backward (y :: l) (by simp) hl
    set ws := (wlpDualNode s.program (y :: l)).2 with hws
    set p := (wlpDualNode s.program (y :: l)).1 with hpdef
    have hwp : ws.word p = WordNode.dualWord (itemsString s.program (y :: l)) :=
      wlpDualNode_word hO.backward (y :: l) (by simp) hl
    have hl' : ∀ x ∈ wlpDualPairs (y :: l), x.1 < s.program.length := fun x hx => by
      simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact hl z hz
    have hon' : ProgAll (MagicBlocks.OnWord letters) ws := progAll_onWord_pushAll hO.backward hon _ hl'
    -- an auxiliary record with one face holding the node of the form
    set s' : Record := { s with program := ws, faces := [([], [], fm.node)], forms := [fm] } with hs'
    have hext : s.Extends s' := ⟨⟨mo, hmo⟩, ⟨[], by simp [hs']⟩⟩
    have hO' : OldExprs K s' := ⟨hB', fun e he => wlpNodesBelow_le (show s.program.length ≤ ws.length by rw [hmo]; simp) e (hO.below e he),
      wellTyped_extend hO hext fun i h₁ h₂ => absurd h₂ (by simp [hs']; omega), hO.detached⟩
    have hfo : s'.formOfNode (s'.contentOf 0) = some fm := by
      simp [Record.formOfNode, Record.contentOf, hs']
    have hf' : s'.FormSoundAt K Kt fm := by
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hf
      have hv : ∀ j, nodeValue K s' j = nodeValue K s j := fun j => by
        show nodeValue K { s with program := ws, faces := _, forms := _ } j = _
        rw [show ws = s.program ++ mo from hmo]
        unfold nodeValue
        exact (nodeValue_progExt hO.detached ⟨hO.backward, hO.below⟩ mo j)
      exact ⟨a₁, a₂, by rw [hv]; exact a₃, by rw [hv, hv]; exact a₄⟩
    have hold : ∀ i < s.exprs.length, s'.exprLegs K i = s.exprLegs K i := fun i hi =>
      exprLegs_extend hO.detached hext hO.backward hO.below (itemsOn_of_wellTyped hO.typed) i hi
    obtain ⟨cs, ct, hce, -, -, hcon⟩ := hO.typed fm.node hf.1
    rw [hc] at hce; cases hce
    have hin : ∀ it ∈ T₁, it.InProgram s.program := fun it hit =>
      hcon it (List.mem_append_right _ (List.mem_append_left _ hit))
    have hw' : itemsWord s'.program T₁ = WordNode.dualWord (s'.program.word p) := by
      show itemsWord ws T₁ = WordNode.dualWord (ws.word p)
      rw [hwp, vac_dualWord_dualWord, hmo, itemsWord_append_prog _ _ _ hin, hw]
    have hne' : ∀ it ∈ T₁, it.word s'.program ≠ [] := fun it hit => by
      show it.word ws ≠ []
      rw [hmo, Item.word_append _ _ _ (hin it hit)]; exact hne it hit
    have hpne : s'.program.word p ≠ [] := by
      show ws.word p ≠ []
      rw [hwp]
      intro h0
      have h1 := congrArg List.length h0
      rw [length_dualWord'] at h1
      have h2 := hlne y List.mem_cons_self
      simp only [itemsString, List.flatMap_cons, List.length_append, List.length_nil] at h1
      exact h2 (List.length_eq_zero_iff.mp (by omega))
    have hpon : MagicBlocks.OnWord letters (s'.program.word p) := hon' p hp
    obtain ⟨hW, hlT, hlS, -⟩ := rotFace_typed ops hrot MC hO' hfo hf' hR hL hp hpne hpon
      (by rw [hold _ hf.1]; exact hc) (by rw [hold _ hf.2.1]; exact hm) hw' hne'
    have hk : (s'.program.word p).length = (itemsString s.program (y :: l)).length := by
      show (ws.word p).length = _; rw [hwp, length_dualWord']
    rw [hk] at hW hlT hlS
    have hrf : s'.rotFace ops 0 p (itemsString s.program (y :: l)).length =
        ((s'.pushExprs (rotateNodes ops s' fm p (itemsString s.program (y :: l)).length)).setContent 0
          (s'.exprs.length + 4)).setForm fm.node (rotateForm ops s' fm p) := by
      unfold Record.rotFace; rw [hfo]
    have hx : wlpRotStep ops s fm (y :: l) = (({ s with program := ws } : Record).pushExprs
        (rotateNodes ops { s with program := ws } fm p (itemsString s.program (y :: l)).length),
        rotateForm ops { s with program := ws } fm p) := rfl
    have hpp : (wlpRotStep ops s fm (y :: l)).1.program = (s'.rotFace ops 0 p (itemsString s.program (y :: l)).length).program := by
      rw [hx, hrf]; rfl
    have hee : (wlpRotStep ops s fm (y :: l)).1.exprs = (s'.rotFace ops 0 p (itemsString s.program (y :: l)).length).exprs := by
      rw [hx, hrf]; rfl
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨hG, -⟩ := wlpRotStep_val ops hO.detached ⟨hO.backward, hO.below⟩ fm hf.1 (y :: l) hl
      exact ⟨hG.1, hG.2, wellTyped_congr_pe hpp hee hW, hO.detached⟩
    · rw [exprLegs_eq_of K hpp hee]; exact hlT
    · obtain ⟨S', hS'⟩ := hlS
      exact ⟨S', by rw [exprLegs_eq_of K hpp hee]; exact hS'⟩

/-! ## The items of the emitted vector -/

section Emit

/-- **The emitted vector at a hub of the left side, with a right wire, is typed.** -/
theorem emitStep_left_some_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hO : OldExprs K s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {a m : ℕ} (hR : f.right = some a) (haB : bank true a) (hL : f.left = some m)
    (hmB : bank false m) (hg : Gen (nodeValue K s f.map)) {S T : List Item}
    (hm : s.exprLegs K f.map = some (S, T)) :
    OldExprs K (emitStep ops cT false s f).1 ∧
      (emitStep ops cT false s f).1.exprLegs K (emitStep ops cT false s f).2.node =
        some ([], T ++ [Item.node (s.program.length + 1) false]) ∧
      ∃ S', (emitStep ops cT false s f).1.exprLegs K (emitStep ops cT false s f).2.map =
        some (S', T ++ [Item.node (s.program.length + 1) false]) := by
  have hP : VacProg s := ⟨hO.backward, hO.below⟩
  obtain ⟨-, xF, xG, xV, -, xP, xE, xprog, -⟩ := emitStep_left_some hK hdim PL ops MC hbl cT hP hf hR haB hL hmB hg
  have hm' : f.sideWire false = some m := hL
  have ho : f.sideWire (!false) = some a := hR
  have hx : emitStep ops cT false s f = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs
      (emitNodes ops false (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm false s.exprs.length (some a)) := by
    rw [emitStep_unfold ops cT false s f hm', ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m (some a)) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops false (cT m) n f.map b (b + 1) (b + 2) (some a) with hes
  have wM : r₁.program.word b = [K.wire m] := emitWords_word₀ K s.program m (some a)
  have wD : r₁.program.word (b + 1) = WordNode.dualWord [K.wire m] := emitWords_word₁ K s.program m (some a)
  have wA : r₁.program.word (b + 2) = [K.wire a] := emitWords_word₂ K s.program m a
  have hl₁ : r₁.program.length = b + 3 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
  have hext₁ : s.Extends r₁ := vacPushWords_extends s _
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < n, (r₁.pushExprs es).exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached (hext₁.emitTrans (pushExprs_extends r₁ es)) hO.backward hO.below hon i hi
  obtain ⟨S₀, T₀, hme, hS, hT, hST⟩ := hO.typed f.map hf.2.1
  rw [hm] at hme; cases hme
  -- values
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (n + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have hn₁ : r₁.exprs.length = n := rfl
  have pre : ∀ k (hk : k ≤ es.length) i, i < n + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have km : nodeValue K r₁ f.map = J := nodeValue_vacPushWords hK hP _ hf.2.1
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) f.map = J := fun k => by
    rw [nodeValue_pushExprs_lt K r₁ _ hf.2.1, km]
  have v0 : nodeValue K (r₁.pushExprs es) n = K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a] := by
    rw [show n = n + 0 from rfl, v 0 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixedMap (ops.holdTag true a) [b + 2] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = NVal.cupOf [K.wire m] := by
    rw [v 1 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup b) = _
    simp [ENode.value, wM]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m]) := by
    rw [v 2 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor n (n + 1)) = _
    simp only [ENode.value]
    rw [pre 2 (by simp [hes, emitNodes]) _ (by omega), pre 2 (by simp [hes, emitNodes]) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 3 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = J.tensor (identVal (WordNode.dualWord [K.wire m])) := by
    rw [v 4 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor f.map (n + 3)) = _
    simp only [ENode.value]
    rw [old, pre 4 (by simp [hes, emitNodes]) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = NVal.comp K.A.dim ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m])) (J.tensor (identVal (WordNode.dualWord [K.wire m]))) := by
    rw [v 5 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5))) (ENode.mcomp (n + 2) (n + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by simp [hes, emitNodes]) _ (by omega), pre 5 (by simp [hes, emitNodes]) _ (by omega), v2, v4]
  have hJs : J.src = [K.wire a, K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact haB) (by rw [hL]; intro y hy; cases hy; exact hmB)).2, hR, hL]; rfl
  have v7 : nodeValue K (r₁.pushExprs es) (n + 7) = K.fixedVal (ops.baseTag a) [] [K.wire a] := by
    rw [v 7 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed (ops.baseTag a) [] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  rw [hx] at xG xV xP xE xprog xF ⊢
  rw [xF] at xG xV
  simp only at xG xV
  -- items
  set A := Item.node (b + 2) false
  set Mi := Item.node b false
  set Md := Item.node b true
  set D := Item.node (b + 1) false
  have hAw : A.word r₁.program = [K.wire a] := wA
  have hDw : D.word r₁.program = WordNode.dualWord [K.wire m] := wD
  have hMw : Mi.word r₁.program = [K.wire m] := wM
  have hMdw : Md.word r₁.program = WordNode.dualWord [K.wire m] := by show WordNode.dualWord _ = _; rw [wM]
  have hpr : (r₁.pushExprs es).program = r₁.program := Record.pushExprs_program _ _
  have hSw : itemsWord r₁.program S = [K.wire a, K.wire m] := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_left _ h)), hS,
      hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left) (by rw [hR]; intro y hy; cases hy; exact haB)
        (by rw [hL]; intro y hy; cases hy; exact hmB)).2, hR, hL]; rfl
  have hTw : itemsWord r₁.program T = J.tgt := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_right _ h)), hT]
  have at_ : ∀ j (hj : j < es.length), (r₁.pushExprs es).exprLegs K (n + j) =
      es[j].legs K r₁.program (fun i => if i < n + j then (r₁.pushExprs es).exprLegs K i else none) :=
    fun j hj => exprLegs_pushExprs_at K r₁ es j hj
  have l0 : (r₁.pushExprs es).exprLegs K n = some ([A], [A]) := by
    rw [show n = n + 0 from rfl, at_ 0 (by simp [hes, emitNodes])]; rfl
  have l1 : (r₁.pushExprs es).exprLegs K (n + 1) = some ([], [Mi, Md]) := by
    rw [at_ 1 (by simp [hes, emitNodes])]; rfl
  have l2 : (r₁.pushExprs es).exprLegs K (n + 2) = some ([A], [A, Mi, Md]) := by
    rw [at_ 2 (by simp [hes, emitNodes])]
    show (ENode.mtensor n (n + 1)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l0, l1]
    rfl
  have l3 : (r₁.pushExprs es).exprLegs K (n + 3) = some ([D], [D]) := by
    rw [at_ 3 (by simp [hes, emitNodes])]; rfl
  have l4 : (r₁.pushExprs es).exprLegs K (n + 4) = some (S ++ [D], T ++ [D]) := by
    rw [at_ 4 (by simp [hes, emitNodes])]
    show (ENode.mtensor f.map (n + 3)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by have := hf.2.1; omega), ite_eq_left (by omega), hold _ hf.2.1, hm, l3]
    rfl
  have l5 : (r₁.pushExprs es).exprLegs K (n + 5) = some ([A], T ++ [D]) := by
    rw [at_ 5 (by simp [hes, emitNodes])]
    show (ENode.mcomp (n + 2) (n + 4)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l2, l4]
    simp only [Option.bind_some]
    rw [ite_eq_left]
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil] at hSw ⊢
    rw [hSw, hAw, hMw, hMdw, hDw]; simp [WordNode.dualWord]
  have l6 : (r₁.pushExprs es).exprLegs K (n + 6) = some ([A], T ++ [D]) := by
    rw [at_ 6 (by simp [hes, emitNodes])]
    show (ENode.scalar (cT m) (n + 5)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), l5]
  have l7 : (r₁.pushExprs es).exprLegs K (n + 7) = some ([], [A]) := by
    rw [at_ 7 (by simp [hes, emitNodes])]; rfl
  have l8 : (r₁.pushExprs es).exprLegs K (n + 8) = some ([], T ++ [D]) := by
    rw [at_ 8 (by simp [hes, emitNodes])]
    show (ENode.apply (n + 6) (n + 7)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l7, l6]
    simp
  have hin : ∀ it ∈ S ++ T, it.InProgram r₁.program := fun it h => by
    rw [hr₁]; exact (hST it h).append _
  have hA : A.InProgram r₁.program := by show b + 2 < _; omega
  have hMi : Mi.InProgram r₁.program := by show b < _; omega
  have hMd : Md.InProgram r₁.program := by show b < _; omega
  have hD : D.InProgram r₁.program := by show b + 1 < _; omega
  have hW : (r₁.pushExprs es).WellTyped K := by
    refine wellTyped_extend ⟨hO.backward, hO.below, hO.typed, hO.detached⟩ (hext₁.emitTrans (pushExprs_extends r₁ es))
      fun i h₁ h₂ => ?_
    rw [Record.pushExprs_length] at h₂
    have hl : es.length = 9 := rfl
    rw [hpr]
    rcases (by omega : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 ∨ i = n + 4 ∨ i = n + 5 ∨ i = n + 6 ∨ i = n + 7 ∨
        i = n + 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, _, l0, by rw [v0]; simp [itemsWord, hAw, RecordKit.fixedVal],
        by rw [v0]; simp [itemsWord, hAw, RecordKit.fixedVal], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> exact hA
    · refine ⟨_, _, l1, by rw [v1]; simp [itemsWord, NVal.cupOf], by rw [v1]; simp [itemsWord, hMw, hMdw, NVal.cupOf, vac_dualWord_dualWord], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> first | exact hMi | exact hMd
    · refine ⟨_, _, l2, by rw [v2]; simp [itemsWord, hAw, NVal.tensor, NVal.cupOf, RecordKit.fixedVal], by rw [v2]; simp [itemsWord, hAw, hMw, hMdw, NVal.tensor, NVal.cupOf, RecordKit.fixedVal, vac_dualWord_dualWord], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl | rfl <;> first | exact hA | exact hMi | exact hMd
    · refine ⟨_, _, l3, by rw [v3]; simp [itemsWord, hDw, identVal], by rw [v3]; simp [itemsWord, hDw, identVal], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> exact hD
    · refine ⟨_, _, l4, ?_, ?_, ?_⟩
      · rw [v4]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hSw, hJs]; simp [itemsWord, hDw]
      · rw [v4]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h | rfl) | (h | rfl)
        · exact hin it (List.mem_append_left _ h)
        · exact hD
        · exact hin it (List.mem_append_right _ h)
        · exact hD
    · refine ⟨_, _, l5, by rw [v5]; simp [itemsWord, hAw, NVal.comp, NVal.tensor, NVal.cupOf, RecordKit.fixedVal], ?_, ?_⟩
      · rw [v5]; simp only [NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with rfl | h | rfl
        · exact hA
        · exact hin it (List.mem_append_right _ h)
        · exact hD
    · refine ⟨_, _, l6, by rw [xG]; simp [itemsWord, hAw, NVal.smul, NVal.comp, NVal.tensor, NVal.cupOf,
        RecordKit.fixedVal], ?_, ?_⟩
      · rw [xG]; simp only [NVal.smul, NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with rfl | h | rfl
        · exact hA
        · exact hin it (List.mem_append_right _ h)
        · exact hD
    · refine ⟨_, _, l7, by rw [v7]; rfl, by rw [v7]; simp [itemsWord, hAw, RecordKit.fixedVal], ?_⟩
      intro it h; simp at h; subst h; exact hA
    · refine ⟨_, _, l8, by rw [xV]; rfl, ?_, ?_⟩
      · rw [xV]; simp only [NVal.comp, NVal.smul, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with h | rfl
        · exact hin it (List.mem_append_right _ h)
        · exact hD
  refine ⟨⟨xP.1, xP.2, hW, hO.detached⟩, ?_, ⟨[A], ?_⟩⟩
  · show (r₁.pushExprs es).exprLegs K (n + 8) = _; exact l8
  · show (r₁.pushExprs es).exprLegs K (n + 6) = _; exact l6

/-- **The emitted vector at a hub of the right side, with a left wire, is typed.** -/
theorem emitStep_right_some_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hO : OldExprs K s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {a m : ℕ} (hR : f.right = some m) (hmB : bank true m) (hL : f.left = some a)
    (haB : bank false a) (hg : Gen (nodeValue K s f.map)) {S T : List Item}
    (hm : s.exprLegs K f.map = some (S, T)) :
    OldExprs K (emitStep ops cT true s f).1 ∧
      (emitStep ops cT true s f).1.exprLegs K (emitStep ops cT true s f).2.node =
        some ([], [Item.node (s.program.length + 1) false] ++ T) ∧
      ∃ S', (emitStep ops cT true s f).1.exprLegs K (emitStep ops cT true s f).2.map =
        some (S', [Item.node (s.program.length + 1) false] ++ T) := by
  have hP : VacProg s := ⟨hO.backward, hO.below⟩
  obtain ⟨-, xF, xG, xV, -, xP, xE, xprog, -⟩ := emitStep_right_some hK hdim PL ops MC hbl cT hP hf hR hmB hL haB hg
  have hm' : f.sideWire true = some m := hR
  have ho : f.sideWire (!true) = some a := hL
  have hx : emitStep ops cT true s f = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm true s.exprs.length (some a)) := by
    rw [emitStep_unfold ops cT true s f hm', ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m (some a)) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops true (cT m) n f.map b (b + 1) (b + 2) (some a) with hes
  have wM : r₁.program.word b = [K.wire m] := emitWords_word₀ K s.program m (some a)
  have wD : r₁.program.word (b + 1) = WordNode.dualWord [K.wire m] := emitWords_word₁ K s.program m (some a)
  have wA : r₁.program.word (b + 2) = [K.wire a] := emitWords_word₂ K s.program m a
  have hl₁ : r₁.program.length = b + 3 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
  have hext₁ : s.Extends r₁ := vacPushWords_extends s _
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < n, (r₁.pushExprs es).exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached (hext₁.emitTrans (pushExprs_extends r₁ es)) hO.backward hO.below hon i hi
  obtain ⟨S₀, T₀, hme, hS, hT, hST⟩ := hO.typed f.map hf.2.1
  rw [hm] at hme; cases hme
  -- values
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (n + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have hn₁ : r₁.exprs.length = n := rfl
  have pre : ∀ k (hk : k ≤ es.length) i, i < n + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have km : nodeValue K r₁ f.map = J := nodeValue_vacPushWords hK hP _ hf.2.1
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) f.map = J := fun k => by
    rw [nodeValue_pushExprs_lt K r₁ _ hf.2.1, km]
  have v0 : nodeValue K (r₁.pushExprs es) n = K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a] := by
    rw [show n = n + 0 from rfl, v 0 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixedMap (ops.holdTag false a) [b + 2] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = NVal.cupOf (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup (b + 1)) = _
    simp [ENode.value, wD]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a]) := by
    rw [v 2 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor (n + 1) n) = _
    simp only [ENode.value]
    rw [pre 2 (by simp [hes, emitNodes]) _ (by omega), pre 2 (by simp [hes, emitNodes]) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 3 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = (identVal (WordNode.dualWord [K.wire m])).tensor J := by
    rw [v 4 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor (n + 3) f.map) = _
    simp only [ENode.value]
    rw [old, pre 4 (by simp [hes, emitNodes]) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = NVal.comp K.A.dim ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])) ((identVal (WordNode.dualWord [K.wire m])).tensor J) := by
    rw [v 5 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5))) (ENode.mcomp (n + 2) (n + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by simp [hes, emitNodes]) _ (by omega), pre 5 (by simp [hes, emitNodes]) _ (by omega), v2, v4]
  have hJs : J.src = [K.wire m, K.wire a] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact hmB) (by rw [hL]; intro y hy; cases hy; exact haB)).2, hR, hL]; rfl
  have v7 : nodeValue K (r₁.pushExprs es) (n + 7) = K.fixedVal (ops.baseTag a) [] [K.wire a] := by
    rw [v 7 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed (ops.baseTag a) [] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  rw [hx] at xG xV xP xE xprog xF ⊢
  rw [xF] at xG xV
  simp only at xG xV
  -- items
  set A := Item.node (b + 2) false
  set Mi := Item.node b false
  set Md := Item.node b true
  set D := Item.node (b + 1) false
  set Dd := Item.node (b + 1) true
  have hAw : A.word r₁.program = [K.wire a] := wA
  have hDw : D.word r₁.program = WordNode.dualWord [K.wire m] := wD
  have hMw : Mi.word r₁.program = [K.wire m] := wM
  have hDdw : Dd.word r₁.program = [K.wire m] := by
    show WordNode.dualWord _ = _; rw [wD, vac_dualWord_dualWord]
  have hMdw : Md.word r₁.program = WordNode.dualWord [K.wire m] := by show WordNode.dualWord _ = _; rw [wM]
  have hpr : (r₁.pushExprs es).program = r₁.program := Record.pushExprs_program _ _
  have hSw : itemsWord r₁.program S = [K.wire m, K.wire a] := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_left _ h)), hS,
      hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left) (by rw [hR]; intro y hy; cases hy; exact hmB)
        (by rw [hL]; intro y hy; cases hy; exact haB)).2, hR, hL]; rfl
  have hTw : itemsWord r₁.program T = J.tgt := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_right _ h)), hT]
  have at_ : ∀ j (hj : j < es.length), (r₁.pushExprs es).exprLegs K (n + j) =
      es[j].legs K r₁.program (fun i => if i < n + j then (r₁.pushExprs es).exprLegs K i else none) :=
    fun j hj => exprLegs_pushExprs_at K r₁ es j hj
  have l0 : (r₁.pushExprs es).exprLegs K n = some ([A], [A]) := by
    rw [show n = n + 0 from rfl, at_ 0 (by simp [hes, emitNodes])]; rfl
  have l1 : (r₁.pushExprs es).exprLegs K (n + 1) = some ([], [D, Dd]) := by
    rw [at_ 1 (by simp [hes, emitNodes])]; rfl
  have l2 : (r₁.pushExprs es).exprLegs K (n + 2) = some ([A], [D, Dd, A]) := by
    rw [at_ 2 (by simp [hes, emitNodes])]
    show (ENode.mtensor (n + 1) n).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l1, l0]
    rfl
  have l3 : (r₁.pushExprs es).exprLegs K (n + 3) = some ([D], [D]) := by
    rw [at_ 3 (by simp [hes, emitNodes])]; rfl
  have l4 : (r₁.pushExprs es).exprLegs K (n + 4) = some ([D] ++ S, [D] ++ T) := by
    rw [at_ 4 (by simp [hes, emitNodes])]
    show (ENode.mtensor (n + 3) f.map).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by have := hf.2.1; omega), l3, hold _ hf.2.1, hm]
    rfl
  have l5 : (r₁.pushExprs es).exprLegs K (n + 5) = some ([A], [D] ++ T) := by
    rw [at_ 5 (by simp [hes, emitNodes])]
    show (ENode.mcomp (n + 2) (n + 4)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l2, l4]
    simp only [Option.bind_some]
    rw [ite_eq_left]
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil] at hSw ⊢
    rw [hSw, hAw, hDdw, hDw]; simp [WordNode.dualWord]
  have l6 : (r₁.pushExprs es).exprLegs K (n + 6) = some ([A], [D] ++ T) := by
    rw [at_ 6 (by simp [hes, emitNodes])]
    show (ENode.scalar (cT m) (n + 5)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), l5]
  have l7 : (r₁.pushExprs es).exprLegs K (n + 7) = some ([], [A]) := by
    rw [at_ 7 (by simp [hes, emitNodes])]; rfl
  have l8 : (r₁.pushExprs es).exprLegs K (n + 8) = some ([], [D] ++ T) := by
    rw [at_ 8 (by simp [hes, emitNodes])]
    show (ENode.apply (n + 6) (n + 7)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l7, l6]
    simp
  have hin : ∀ it ∈ S ++ T, it.InProgram r₁.program := fun it h => by
    rw [hr₁]; exact (hST it h).append _
  have hA : A.InProgram r₁.program := by show b + 2 < _; omega
  have hMi : Mi.InProgram r₁.program := by show b < _; omega
  have hMd : Md.InProgram r₁.program := by show b < _; omega
  have hD : D.InProgram r₁.program := by show b + 1 < _; omega
  have hDd : Dd.InProgram r₁.program := by show b + 1 < _; omega
  have hW : (r₁.pushExprs es).WellTyped K := by
    refine wellTyped_extend ⟨hO.backward, hO.below, hO.typed, hO.detached⟩ (hext₁.emitTrans (pushExprs_extends r₁ es))
      fun i h₁ h₂ => ?_
    rw [Record.pushExprs_length] at h₂
    have hl : es.length = 9 := rfl
    rw [hpr]
    rcases (by omega : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 ∨ i = n + 4 ∨ i = n + 5 ∨ i = n + 6 ∨ i = n + 7 ∨
        i = n + 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, _, l0, by rw [v0]; simp [itemsWord, hAw, RecordKit.fixedVal],
        by rw [v0]; simp [itemsWord, hAw, RecordKit.fixedVal], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> exact hA
    · refine ⟨_, _, l1, by rw [v1]; simp [itemsWord, NVal.cupOf], by rw [v1]; simp [itemsWord, hDw, hDdw, NVal.cupOf, vac_dualWord_dualWord], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> first | exact hD | exact hDd
    · refine ⟨_, _, l2, by rw [v2]; simp [itemsWord, hAw, NVal.tensor, NVal.cupOf, RecordKit.fixedVal], by rw [v2]; simp [itemsWord, hAw, hDw, hDdw, NVal.tensor, NVal.cupOf, RecordKit.fixedVal, vac_dualWord_dualWord], ?_⟩
      intro it h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> subst h <;> first | exact hA | exact hD | exact hDd
    · refine ⟨_, _, l3, by rw [v3]; simp [itemsWord, hDw, identVal], by rw [v3]; simp [itemsWord, hDw, identVal], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> exact hD
    · refine ⟨_, _, l4, ?_, ?_, ?_⟩
      · rw [v4]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hSw, hJs]; simp [itemsWord, hDw]
      · rw [v4]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (rfl | h) | (rfl | h)
        · exact hD
        · exact hin it (List.mem_append_left _ h)
        · exact hD
        · exact hin it (List.mem_append_right _ h)
    · refine ⟨_, _, l5, by rw [v5]; simp [itemsWord, hAw, NVal.comp, NVal.tensor, NVal.cupOf, RecordKit.fixedVal], ?_, ?_⟩
      · rw [v5]; simp only [NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append,
          List.singleton_append] at h
        rcases h with rfl | rfl | h
        · exact hA
        · exact hD
        · exact hin it (List.mem_append_right _ h)
    · refine ⟨_, _, l6, by rw [xG]; simp [itemsWord, hAw, NVal.smul, NVal.comp, NVal.tensor, NVal.cupOf,
        RecordKit.fixedVal], ?_, ?_⟩
      · rw [xG]; simp only [NVal.smul, NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append,
          List.singleton_append] at h
        rcases h with rfl | rfl | h
        · exact hA
        · exact hD
        · exact hin it (List.mem_append_right _ h)
    · refine ⟨_, _, l7, by rw [v7]; rfl, by rw [v7]; simp [itemsWord, hAw, RecordKit.fixedVal], ?_⟩
      intro it h; simp at h; subst h; exact hA
    · refine ⟨_, _, l8, by rw [xV]; rfl, ?_, ?_⟩
      · rw [xV]; simp only [NVal.comp, NVal.smul, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append,
          List.singleton_append] at h
        rcases h with rfl | h
        · exact hD
        · exact hin it (List.mem_append_right _ h)
  refine ⟨⟨xP.1, xP.2, hW, hO.detached⟩, ?_, ⟨[A], ?_⟩⟩
  · show (r₁.pushExprs es).exprLegs K (n + 8) = _; exact l8
  · show (r₁.pushExprs es).exprLegs K (n + 6) = _; exact l6

/-- **The emitted vector at a hub of the left side, without a right wire, is typed.** -/
theorem emitStep_left_none_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hO : OldExprs K s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {m : ℕ} (hR : f.right = none) (hL : f.left = some m)
    (hmB : bank false m) (hg : Gen (nodeValue K s f.map)) {S T : List Item}
    (hm : s.exprLegs K f.map = some (S, T)) :
    OldExprs K (emitStep ops cT false s f).1 ∧
      (emitStep ops cT false s f).1.exprLegs K (emitStep ops cT false s f).2.node =
        some ([], T ++ [Item.node (s.program.length + 1) false]) ∧
      ∃ S', (emitStep ops cT false s f).1.exprLegs K (emitStep ops cT false s f).2.map =
        some (S', T ++ [Item.node (s.program.length + 1) false]) := by
  have hP : VacProg s := ⟨hO.backward, hO.below⟩
  obtain ⟨-, xF, xG, xV, -, xP, xE, xprog, -⟩ := emitStep_left_none hK hdim PL ops MC hbl cT hP hf hR hL hmB hg
  have hm' : f.sideWire false = some m := hL
  have ho : f.sideWire (!false) = none := hR
  have hx : emitStep ops cT false s f = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs
      (emitNodes ops false (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm false s.exprs.length none) := by
    rw [emitStep_unfold ops cT false s f hm', ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m none) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops false (cT m) n f.map b (b + 1) (b + 2) none with hes
  have wM : r₁.program.word b = [K.wire m] := emitWords_word₀ K s.program m none
  have wD : r₁.program.word (b + 1) = WordNode.dualWord [K.wire m] := emitWords_word₁ K s.program m none
  have hl₁ : r₁.program.length = b + 2 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
  have hext₁ : s.Extends r₁ := vacPushWords_extends s _
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < n, (r₁.pushExprs es).exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached (hext₁.emitTrans (pushExprs_extends r₁ es)) hO.backward hO.below hon i hi
  obtain ⟨S₀, T₀, hme, hS, hT, hST⟩ := hO.typed f.map hf.2.1
  rw [hm] at hme; cases hme
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (n + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have hn₁ : r₁.exprs.length = n := rfl
  have pre : ∀ k (hk : k ≤ es.length) i, i < n + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have km : nodeValue K r₁ f.map = J := nodeValue_vacPushWords hK hP _ hf.2.1
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) f.map = J := fun k => by
    rw [nodeValue_pushExprs_lt K r₁ _ hf.2.1, km]
  have v0 : nodeValue K (r₁.pushExprs es) n = NVal.cupOf [K.wire m] := by
    rw [show n = n + 0 from rfl, v 0 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup b) = _
    simp [ENode.value, wM]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = J.tensor (identVal (WordNode.dualWord [K.wire m])) := by
    rw [v 2 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor f.map (n + 1)) = _
    simp only [ENode.value]
    rw [old, pre 2 (by simp [hes, emitNodes]) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = NVal.comp K.A.dim (NVal.cupOf [K.wire m])
      (J.tensor (identVal (WordNode.dualWord [K.wire m]))) := by
    rw [v 3 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3))) (ENode.mcomp n (n + 2)) = _
    simp only [ENode.value]
    rw [pre 3 (by simp [hes, emitNodes]) _ (by omega), pre 3 (by simp [hes, emitNodes]) _ (by omega), v0, v2]
  have hJs : J.src = [K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy) (by rw [hL]; intro y hy; cases hy; exact hmB)).2, hR, hL]; rfl
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = K.fixedVal ops.unitTag [] [] := by
    rw [v 5 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed ops.unitTag [] []) = _
    simp [ENode.value, legWord, RecordKit.fixedVal]
  rw [hx] at xG xV xP xE xprog xF ⊢
  rw [xF] at xG xV
  simp only at xG xV
  set Mi := Item.node b false
  set Md := Item.node b true
  set D := Item.node (b + 1) false
  have hDw : D.word r₁.program = WordNode.dualWord [K.wire m] := wD
  have hMw : Mi.word r₁.program = [K.wire m] := wM
  have hMdw : Md.word r₁.program = WordNode.dualWord [K.wire m] := by show WordNode.dualWord _ = _; rw [wM]
  have hpr : (r₁.pushExprs es).program = r₁.program := Record.pushExprs_program _ _
  have hSw : itemsWord r₁.program S = [K.wire m] := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_left _ h)), hS,
      hJs]
  have hTw : itemsWord r₁.program T = J.tgt := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_right _ h)), hT]
  have at_ : ∀ j (hj : j < es.length), (r₁.pushExprs es).exprLegs K (n + j) =
      es[j].legs K r₁.program (fun i => if i < n + j then (r₁.pushExprs es).exprLegs K i else none) :=
    fun j hj => exprLegs_pushExprs_at K r₁ es j hj
  have l0 : (r₁.pushExprs es).exprLegs K n = some ([], [Mi, Md]) := by
    rw [show n = n + 0 from rfl, at_ 0 (by simp [hes, emitNodes])]; rfl
  have l1 : (r₁.pushExprs es).exprLegs K (n + 1) = some ([D], [D]) := by
    rw [at_ 1 (by simp [hes, emitNodes])]; rfl
  have l2 : (r₁.pushExprs es).exprLegs K (n + 2) = some (S ++ [D], T ++ [D]) := by
    rw [at_ 2 (by simp [hes, emitNodes])]
    show (ENode.mtensor f.map (n + 1)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by have := hf.2.1; omega), ite_eq_left (by omega), hold _ hf.2.1, hm, l1]
    rfl
  have l3 : (r₁.pushExprs es).exprLegs K (n + 3) = some ([], T ++ [D]) := by
    rw [at_ 3 (by simp [hes, emitNodes])]
    show (ENode.mcomp n (n + 2)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l0, l2]
    simp only [Option.bind_some]
    rw [ite_eq_left]
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil] at hSw ⊢
    rw [hSw, hMw, hMdw, hDw]
  have l4 : (r₁.pushExprs es).exprLegs K (n + 4) = some ([], T ++ [D]) := by
    rw [at_ 4 (by simp [hes, emitNodes])]
    show (ENode.scalar (cT m) (n + 3)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), l3]
  have l5 : (r₁.pushExprs es).exprLegs K (n + 5) = some ([], []) := by
    rw [at_ 5 (by simp [hes, emitNodes])]; rfl
  have l6 : (r₁.pushExprs es).exprLegs K (n + 6) = some ([], T ++ [D]) := by
    rw [at_ 6 (by simp [hes, emitNodes])]
    show (ENode.apply (n + 4) (n + 5)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l5, l4]
    simp
  have hin : ∀ it ∈ S ++ T, it.InProgram r₁.program := fun it h => by
    rw [hr₁]; exact (hST it h).append _
  have hMi : Mi.InProgram r₁.program := by show b < _; omega
  have hMd : Md.InProgram r₁.program := by show b < _; omega
  have hD : D.InProgram r₁.program := by show b + 1 < _; omega
  have hW : (r₁.pushExprs es).WellTyped K := by
    refine wellTyped_extend ⟨hO.backward, hO.below, hO.typed, hO.detached⟩ (hext₁.emitTrans (pushExprs_extends r₁ es))
      fun i h₁ h₂ => ?_
    rw [Record.pushExprs_length] at h₂
    have hl : es.length = 7 := rfl
    rw [hpr]
    rcases (by omega : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 ∨ i = n + 4 ∨ i = n + 5 ∨ i = n + 6)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, _, l0, by rw [v0]; rfl, by rw [v0]; simp [itemsWord, hMw, hMdw, NVal.cupOf], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> first | exact hMi | exact hMd
    · refine ⟨_, _, l1, by rw [v1]; simp [itemsWord, hDw, identVal], by rw [v1]; simp [itemsWord, hDw, identVal], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> exact hD
    · refine ⟨_, _, l2, ?_, ?_, ?_⟩
      · rw [v2]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hSw, hJs]; simp [itemsWord, hDw]
      · rw [v2]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h | rfl) | (h | rfl)
        · exact hin it (List.mem_append_left _ h)
        · exact hD
        · exact hin it (List.mem_append_right _ h)
        · exact hD
    · refine ⟨_, _, l3, by rw [v3]; rfl, ?_, ?_⟩
      · rw [v3]; simp only [NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with h | rfl
        · exact hin it (List.mem_append_right _ h)
        · exact hD
    · refine ⟨_, _, l4, by rw [xG]; rfl, ?_, ?_⟩
      · rw [xG]; simp only [NVal.smul, NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with h | rfl
        · exact hin it (List.mem_append_right _ h)
        · exact hD
    · refine ⟨_, _, l5, by rw [v5]; rfl, by rw [v5]; rfl, ?_⟩
      intro it h; simp at h
    · refine ⟨_, _, l6, by rw [xV]; rfl, ?_, ?_⟩
      · rw [xV]; simp only [NVal.comp, NVal.smul, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with h | rfl
        · exact hin it (List.mem_append_right _ h)
        · exact hD
  refine ⟨⟨xP.1, xP.2, hW, hO.detached⟩, ?_, ⟨[], ?_⟩⟩
  · show (r₁.pushExprs es).exprLegs K (n + 6) = _; exact l6
  · show (r₁.pushExprs es).exprLegs K (n + 4) = _; exact l4

/-- **The emitted vector at a hub of the right side, without a left wire, is typed.** -/
theorem emitStep_right_none_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hO : OldExprs K s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {m : ℕ} (hR : f.right = some m) (hL : f.left = none)
    (hmB : bank true m) (hg : Gen (nodeValue K s f.map)) {S T : List Item}
    (hm : s.exprLegs K f.map = some (S, T)) :
    OldExprs K (emitStep ops cT true s f).1 ∧
      (emitStep ops cT true s f).1.exprLegs K (emitStep ops cT true s f).2.node =
        some ([], [Item.node (s.program.length + 1) false] ++ T) ∧
      ∃ S', (emitStep ops cT true s f).1.exprLegs K (emitStep ops cT true s f).2.map =
        some (S', [Item.node (s.program.length + 1) false] ++ T) := by
  have hP : VacProg s := ⟨hO.backward, hO.below⟩
  obtain ⟨-, xF, xG, xV, -, xP, xE, xprog, -⟩ := emitStep_right_none hK hdim PL ops MC hbl cT hP hf hR hL hmB hg
  have hm' : f.sideWire true = some m := hR
  have ho : f.sideWire (!true) = none := hL
  have hx : emitStep ops cT true s f = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm true s.exprs.length none) := by
    rw [emitStep_unfold ops cT true s f hm', ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m none) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops true (cT m) n f.map b (b + 1) (b + 2) none with hes
  have wM : r₁.program.word b = [K.wire m] := emitWords_word₀ K s.program m none
  have wD : r₁.program.word (b + 1) = WordNode.dualWord [K.wire m] := emitWords_word₁ K s.program m none
  have hl₁ : r₁.program.length = b + 2 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
  have hext₁ : s.Extends r₁ := vacPushWords_extends s _
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < n, (r₁.pushExprs es).exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached (hext₁.emitTrans (pushExprs_extends r₁ es)) hO.backward hO.below hon i hi
  obtain ⟨S₀, T₀, hme, hS, hT, hST⟩ := hO.typed f.map hf.2.1
  rw [hm] at hme; cases hme
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (n + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have hn₁ : r₁.exprs.length = n := rfl
  have pre : ∀ k (hk : k ≤ es.length) i, i < n + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have km : nodeValue K r₁ f.map = J := nodeValue_vacPushWords hK hP _ hf.2.1
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) f.map = J := fun k => by
    rw [nodeValue_pushExprs_lt K r₁ _ hf.2.1, km]
  have v0 : nodeValue K (r₁.pushExprs es) n = NVal.cupOf (WordNode.dualWord [K.wire m]) := by
    rw [show n = n + 0 from rfl, v 0 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup (b + 1)) = _
    simp [ENode.value, wD]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (identVal (WordNode.dualWord [K.wire m])).tensor J := by
    rw [v 2 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor (n + 1) f.map) = _
    simp only [ENode.value]
    rw [old, pre 2 (by simp [hes, emitNodes]) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = NVal.comp K.A.dim (NVal.cupOf (WordNode.dualWord [K.wire m]))
      ((identVal (WordNode.dualWord [K.wire m])).tensor J) := by
    rw [v 3 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3))) (ENode.mcomp n (n + 2)) = _
    simp only [ENode.value]
    rw [pre 3 (by simp [hes, emitNodes]) _ (by omega), pre 3 (by simp [hes, emitNodes]) _ (by omega), v0, v2]
  have hJs : J.src = [K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact hmB) (by rw [hL]; intro y hy; cases hy)).2, hR, hL]; rfl
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = K.fixedVal ops.unitTag [] [] := by
    rw [v 5 (by simp [hes, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed ops.unitTag [] []) = _
    simp [ENode.value, legWord, RecordKit.fixedVal]
  rw [hx] at xG xV xP xE xprog xF ⊢
  rw [xF] at xG xV
  simp only at xG xV
  set Mi := Item.node b false
  set Md := Item.node b true
  set D := Item.node (b + 1) false
  set Dd := Item.node (b + 1) true
  have hDw : D.word r₁.program = WordNode.dualWord [K.wire m] := wD
  have hMw : Mi.word r₁.program = [K.wire m] := wM
  have hDdw : Dd.word r₁.program = [K.wire m] := by
    show WordNode.dualWord _ = _; rw [wD, vac_dualWord_dualWord]
  have hMdw : Md.word r₁.program = WordNode.dualWord [K.wire m] := by show WordNode.dualWord _ = _; rw [wM]
  have hpr : (r₁.pushExprs es).program = r₁.program := Record.pushExprs_program _ _
  have hSw : itemsWord r₁.program S = [K.wire m] := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_left _ h)), hS,
      hJs]
  have hTw : itemsWord r₁.program T = J.tgt := by
    rw [hr₁, Record.vacPushWords, itemsWord_append_prog _ _ _ (fun it h => hST it (List.mem_append_right _ h)), hT]
  have at_ : ∀ j (hj : j < es.length), (r₁.pushExprs es).exprLegs K (n + j) =
      es[j].legs K r₁.program (fun i => if i < n + j then (r₁.pushExprs es).exprLegs K i else none) :=
    fun j hj => exprLegs_pushExprs_at K r₁ es j hj
  have l0 : (r₁.pushExprs es).exprLegs K n = some ([], [D, Dd]) := by
    rw [show n = n + 0 from rfl, at_ 0 (by simp [hes, emitNodes])]; rfl
  have l1 : (r₁.pushExprs es).exprLegs K (n + 1) = some ([D], [D]) := by
    rw [at_ 1 (by simp [hes, emitNodes])]; rfl
  have l2 : (r₁.pushExprs es).exprLegs K (n + 2) = some ([D] ++ S, [D] ++ T) := by
    rw [at_ 2 (by simp [hes, emitNodes])]
    show (ENode.mtensor (n + 1) f.map).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by have := hf.2.1; omega), l1, hold _ hf.2.1, hm]
    rfl
  have l3 : (r₁.pushExprs es).exprLegs K (n + 3) = some ([], [D] ++ T) := by
    rw [at_ 3 (by simp [hes, emitNodes])]
    show (ENode.mcomp n (n + 2)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l0, l2]
    simp only [Option.bind_some]
    rw [ite_eq_left]
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil] at hSw ⊢
    rw [hSw, hDdw, hDw]
  have l4 : (r₁.pushExprs es).exprLegs K (n + 4) = some ([], [D] ++ T) := by
    rw [at_ 4 (by simp [hes, emitNodes])]
    show (ENode.scalar (cT m) (n + 3)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), l3]
  have l5 : (r₁.pushExprs es).exprLegs K (n + 5) = some ([], []) := by
    rw [at_ 5 (by simp [hes, emitNodes])]; rfl
  have l6 : (r₁.pushExprs es).exprLegs K (n + 6) = some ([], [D] ++ T) := by
    rw [at_ 6 (by simp [hes, emitNodes])]
    show (ENode.apply (n + 4) (n + 5)).legs K r₁.program _ = _
    simp only [ENode.legs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), l5, l4]
    simp
  have hin : ∀ it ∈ S ++ T, it.InProgram r₁.program := fun it h => by
    rw [hr₁]; exact (hST it h).append _
  have hMi : Mi.InProgram r₁.program := by show b < _; omega
  have hMd : Md.InProgram r₁.program := by show b < _; omega
  have hD : D.InProgram r₁.program := by show b + 1 < _; omega
  have hDd : Dd.InProgram r₁.program := by show b + 1 < _; omega
  have hW : (r₁.pushExprs es).WellTyped K := by
    refine wellTyped_extend ⟨hO.backward, hO.below, hO.typed, hO.detached⟩ (hext₁.emitTrans (pushExprs_extends r₁ es))
      fun i h₁ h₂ => ?_
    rw [Record.pushExprs_length] at h₂
    have hl : es.length = 7 := rfl
    rw [hpr]
    rcases (by omega : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 ∨ i = n + 4 ∨ i = n + 5 ∨ i = n + 6)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, _, l0, by rw [v0]; rfl, by rw [v0]; simp [itemsWord, hDw, hDdw, NVal.cupOf, vac_dualWord_dualWord], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> first | exact hD | exact hDd
    · refine ⟨_, _, l1, by rw [v1]; simp [itemsWord, hDw, identVal], by rw [v1]; simp [itemsWord, hDw, identVal], ?_⟩
      intro it h; simp at h; rcases h with rfl | rfl <;> exact hD
    · refine ⟨_, _, l2, ?_, ?_, ?_⟩
      · rw [v2]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hSw, hJs]; simp [itemsWord, hDw]
      · rw [v2]; simp only [NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (rfl | h) | (rfl | h)
        · exact hD
        · exact hin it (List.mem_append_left _ h)
        · exact hD
        · exact hin it (List.mem_append_right _ h)
    · refine ⟨_, _, l3, by rw [v3]; rfl, ?_, ?_⟩
      · rw [v3]; simp only [NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with rfl | h
        · exact hD
        · exact hin it (List.mem_append_right _ h)
    · refine ⟨_, _, l4, by rw [xG]; rfl, ?_, ?_⟩
      · rw [xG]; simp only [NVal.smul, NVal.comp, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with rfl | h
        · exact hD
        · exact hin it (List.mem_append_right _ h)
    · refine ⟨_, _, l5, by rw [v5]; rfl, by rw [v5]; rfl, ?_⟩
      intro it h; simp at h
    · refine ⟨_, _, l6, by rw [xV]; rfl, ?_, ?_⟩
      · rw [xV]; simp only [NVal.comp, NVal.smul, NVal.tensor, identVal]
        rw [itemsWord_app, hTw]; simp [itemsWord, hDw]
      · intro it h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at h
        rcases h with rfl | h
        · exact hD
        · exact hin it (List.mem_append_right _ h)
  refine ⟨⟨xP.1, xP.2, hW, hO.detached⟩, ?_, ⟨[], ?_⟩⟩
  · show (r₁.pushExprs es).exprLegs K (n + 6) = _; exact l6
  · show (r₁.pushExprs es).exprLegs K (n + 4) = _; exact l4

end Emit

/-! ## The items of the run -/

section RunLegs

/-- The string of items of a program whose words are of listed letters is of listed letters. -/
theorem onWord_itemsString {ws : WordProgram} (hon : ProgAll (MagicBlocks.OnWord letters) ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → MagicBlocks.OnWord letters (itemsString ws l)
  | [], _ => fun y hy => by simp [itemsString] at hy
  | x :: l, hl => by
    intro y hy
    simp only [itemsString, List.flatMap_cons, List.mem_append] at hy
    rcases hy with hy | hy
    · have h := hon x.1 (hl x List.mem_cons_self)
      unfold crossWord at hy
      split at hy
      · exact onWord_dualWord h y hy
      · exact h y hy
    · exact onWord_itemsString hon l (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy

/-- **The emission step writes words of listed letters** and keeps the wires in their banks. -/
theorem emitStep_progOn (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (side : Bool) {s : Record} {f : BVForm}
    (hB : Backward s.program) (hon : ProgAll (MagicBlocks.OnWord letters) s.program)
    (hR : OptBank bank true f.right) (hL : OptBank bank false f.left) :
    Backward (emitStep ops cT side s f).1.program ∧
      ProgAll (MagicBlocks.OnWord letters) (emitStep ops cT side s f).1.program ∧
      OptBank bank true (emitStep ops cT side s f).2.right ∧ OptBank bank false (emitStep ops cT side s f).2.left := by
  cases hw : f.sideWire side with
  | none =>
    have : emitStep ops cT side s f = (s, f) := by unfold emitStep; rw [hw]
    rw [this]; exact ⟨hB, hon, hR, hL⟩
  | some m =>
    rw [emitStep_unfold ops cT side s f hw, Record.pushExprs_program]
    have hmB : bank side m := by
      cases side
      · exact hL m hw
      · exact hR m hw
    have hMl : MagicBlocks.OnWord letters [K.wire m] := by
      intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl side m hmB
    refine ⟨backward_append hB (emitWords_refs K s.program m _), ?_,
      (emitForm_banks _ _ _ (sideWire_other_bank hR hL side)).1, (emitForm_banks _ _ _ (sideWire_other_bank hR hL side)).2⟩
    show ProgAll _ (s.program ++ _)
    intro p hp
    by_cases hold : p < s.program.length
    · rw [WordProgram.word_append _ _ hold]; exact hon p hold
    · rw [List.length_append, emitWords_length] at hp
      have h1 : (f.sideWire (!side)).toList.length ≤ 1 := by cases f.sideWire (!side) <;> simp
      rcases (by omega : p = s.program.length ∨ p = s.program.length + 1 ∨ p = s.program.length + 2) with
        rfl | rfl | rfl
      · rw [emitWords_word₀]; exact hMl
      · rw [emitWords_word₁]; exact onWord_dualWord hMl
      · cases ho : f.sideWire (!side) with
        | none => rw [ho] at hp; simp at hp
        | some a =>
          rw [emitWords_word₂]
          intro y hy; simp only [List.mem_singleton] at hy; subst hy
          exact hbl _ a (sideWire_other_bank hR hL side a ho)

/-- **The run of the emission keeps the record well typed**, and the emitted vector reads the items of the stretch,
the dual of the exposed wire (when there is one) and then those of the near side of `U`. -/
theorem leafRun_typed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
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
    obtain ⟨u₁, u₂, -⟩ := wlpRotStep_typed ops hrot MC tO' aS aR aL (r.leafUPairs d) hlU₁ o₁' hlUne₁ tN' tM'
      hTUw₁ hneU₁
    refine ⟨u₁, ?_⟩
    rw [u₂]; simp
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
          some ([], T₂' ++ T₁') := by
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
      obtain ⟨u₁, u₂, -⟩ := wlpRotStep_typed ops hrot MC hO₂ hS₂ R₂ L₂ _ hl₃ o₂ hl₃ne hN₂ hM₂ hw' hne'
      exact ⟨u₁, u₂⟩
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
        rw [this.2]
        exact ⟨this.1, by simp [hs]⟩
      | none =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_left_none_typed hK hdim PL ops MC hbl cT tO' aS hRo hLm
          (aL m hLm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_left_none hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRo
          hLm (aL m hLm) aG
        rw [List.append_assoc] at e₂ e₃
        have := key TU (Ns.flatten ++ [Item.node (s₁.program.length + 1) false]) e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hTUw₂) (by rw [← ex]; exact hneU₂)
        rw [this.2]
        exact ⟨this.1, by simp [hs]⟩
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
        rw [this.2]
        exact ⟨this.1, by simp [hs]⟩
      | none =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_right_none_typed hK hdim PL ops MC hbl cT tO' aS hRm hLo
          (aR m hRm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_right_none hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRm hLo
          (aR m hRm) aG
        rw [← List.append_assoc] at e₂ e₃
        have := key ([Item.node (s₁.program.length + 1) false] ++ TU) Ns.flatten e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hw') (by rw [← ex]; exact hne')
        rw [this.2]
        exact ⟨this.1, by simp [hs]⟩

theorem emitForall₂_imp {α β : Type} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, a ∈ l₁ → b ∈ l₂ → R a b → R' a b) →
      List.Forall₂ R' l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | a :: l₁, b :: l₂, List.Forall₂.cons h t, H =>
    List.Forall₂.cons (H a b List.mem_cons_self List.mem_cons_self h)
      (emitForall₂_imp t fun x y hx hy => H x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

/-- **The items of the emission** (`LeafLegsLaw`): its new nodes are typed, and the emitted vector reads, item by
item, the new items of the face beyond and then the near side of `U`. -/
theorem leafEmission_legs (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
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
    (hIlt : ∀ it ∈ (r.leafInterval d).flatMap (fun t => t.2.ritems), it.node < r.program.length)
    (hnear : itemsString r.program (r.leafUPairs d) = (leafNear (r.leafU d)).flatMap r.itemWord)
    {S T₁ T₂ TU : List Item} {Ns : List (List Item)}
    (hc : r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K (r.bigonForm d).map = some (S, T₁ ++ T₂)) (hTT : T₂ ++ T₁ = TU ++ Ns.flatten)
    (hw₁ : itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair))
    (hne₁ : ∀ it ∈ T₁, it.word r.program ≠ [])
    (hwU : itemsWord r.program TU = itemsString r.program (r.leafUPairs d))
    (hneU : ∀ it ∈ TU, it.word r.program ≠ [])
    (hNs : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
      ((r.leafInterval d).flatMap (fun t => t.2.ritems)) Ns) :
    LeafLegsLaw K (leafEmission ops cT dT) r d := by
  obtain ⟨tO, tN⟩ := leafRun_typed hK hdim PL ops hrot MC hbl cT hO hf hR hL hgen hon hl₁ hlU hl₁ne hlUne hc hm hTT
    hw₁ hne₁ hwU hneU
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  have hE : r.Extends (r.leafRun ops cT d).1 := ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d hE
  have hp' : (r.wlpS₀ (leafEmission ops cT dT) d).program = (r.leafRun ops cT d).1.program := hp
  have he' : (r.wlpS₀ (leafEmission ops cT dT) d).exprs = (r.leafRun ops cT d).1.exprs := he
  have hW := wellTyped_congr_pe hp' he' tO.typed
  have hFE : r.wlpFE (leafEmission ops cT dT) d = (r.leafRun ops cT d).2 := rfl
  -- the words of the record with the emission
  have hiw : ∀ it : RItem, it.node < r.program.length →
      (r.wlpS₀ (leafEmission ops cT dT) d).itemWord it = r.itemWord it := by
    intro it h
    have hw : (r.wlpS₀ (leafEmission ops cT dT) d).program.word it.node = r.program.word it.node :=
      WordProgram.word_append _ _ h
    unfold Record.itemWord crossWord
    rw [hw]
    rfl
  have hin : ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := by
    obtain ⟨cs, ct, hce, -, -, hcon⟩ := hO.typed _ hf.1
    rw [hc] at hce; cases hce
    exact fun it h => hcon it (List.mem_append_right _ h)
  have hinTN : ∀ it ∈ TU ++ Ns.flatten, it.InProgram r.program := by
    rw [← hTT]; intro it h
    exact hin it (List.mem_append.mpr ((List.mem_append.mp h).symm))
  refine ⟨fun i h₁ h₂ => ?_, ?_⟩
  · exact hW i h₂
  · set side := r.hubSide d
    set M := (r.leafAligned ops d).2.sideWire side
    set pD := (r.leafAligned ops d).1.program.length + 1
    refine ⟨Ns ++ M.toList.map (fun _ => [Item.node pD false]), TU, ?_, ?_, ?_⟩
    · rw [hFE, exprLegs_eq_of K hp' he', tN]
      congr 2
      simp only [List.flatten_append, List.append_assoc]
      congr 1
      cases M <;> simp
    · -- the new items
      have hNs' : List.Forall₂ (fun (it : RItem) (l : List Item) =>
          itemsWord (r.wlpS₀ (leafEmission ops cT dT) d).program l = (r.wlpS₀ (leafEmission ops cT dT) d).itemWord it)
          ((r.leafInterval d).flatMap (fun t => t.2.ritems)) Ns := by
        refine emitForall₂_imp hNs fun it l hit hl hw => ?_
        rw [hiw it (hIlt it hit), ← hw, show (r.wlpS₀ (leafEmission ops cT dT) d).program =
          r.program ++ (leafEmission ops cT dT).prog r d from rfl, itemsWord_append_prog]
        intro x hx
        exact hinTN x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, hx⟩))
      unfold Record.leafNew Record.leafReadout
      refine List.rel_append hNs' ?_
      have hro : (leafEmission ops cT dT).readout r d = M.map fun m => (dT side m, pD) := rfl
      rw [hro]
      cases hM : M with
      | none => exact List.Forall₂.nil
      | some m =>
        simp only [Option.map_some, readoutItems, Option.toList_some, List.map_cons, List.map_nil]
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        show itemsWord _ [Item.node pD false] = (r.wlpS₀ (leafEmission ops cT dT) d).program.word pD
        simp [itemsWord, Item.word]
    · rw [show (r.wlpS₀ (leafEmission ops cT dT) d).program = r.program ++ (leafEmission ops cT dT).prog r d from rfl,
        itemsWord_append_prog _ _ _ (fun it h => hinTN it (List.mem_append_left _ h)), hwU, hnear]
      refine List.flatMap_congr fun it hit => (hiw it ?_).symm
      have : (r.wlpItemPair it).1 < r.program.length := hlU _ (List.mem_map_of_mem hit)
      exact this

end RunLegs

end SymPlGH.Paper.Section14Record
