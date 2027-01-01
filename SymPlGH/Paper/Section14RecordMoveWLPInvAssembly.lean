module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsChain

/-!
# The record after the move at an unshaded doubled leaf keeps the invariants between the stages (Lemma 14.23)

The steps that write the content of the face beyond keep the record typed, typechecking at its composites, and the
form of the new content sound, with bank wires, a generated map and the target items of its node
(`wlpContent_forms`), when the nodes of the emitted vector typecheck (`LeafTypedLaw`). With the references, the program,
the contents, the maps and the nodes below them, the record after the move keeps the invariants between the stages
(`wlpStep_stageInv`) and its base-vector forms are sound (`wlpStep_formsSound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The composites of the emitted vector** (B5) typecheck on the record with the emitted vector. -/
structure LeafTypedLaw (K : RecordKit) (lk : LeafEmission) (r : Record) (d : ℕ) : Prop where
  exprTyped : (r.wlpS₀ lk d).ExprTypedFrom K r.exprs.length

theorem itemsString_wlpItemPair_eq (r : Record) (ws : WordProgram) (l : List RItem) :
    itemsString ws (l.map r.wlpItemPair) = l.flatMap ({ r with program := ws } : Record).itemWord := by
  unfold itemsString
  rw [List.flatMap_map]
  refine List.flatMap_congr fun it _ => ?_
  rcases it with ⟨key, side, node⟩
  unfold Record.wlpItemPair Record.itemWord
  rcases side with _ | (_ | _)
  · rfl
  · show crossWord ws node (!((r.rtrees.map (RTree.invOf key)).reduceOption.headD false)) =
      WordNode.dualWord (crossWord ws node ((r.rtrees.map (RTree.invOf key)).reduceOption.headD false))
    cases ((r.rtrees.map (RTree.invOf key)).reduceOption.headD false) <;> simp [crossWord, dualWord_dual]
  · rfl

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The forms after the move**: the record is typed and typechecks at its composites, and every form has the target
items of its node, bank wires, a generated map, and is sound; every face has a form. -/
theorem wlpStep_forms (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hI : StageInv K letters r) (hFS : r.FormsSound K Kt) (hS : LeafShape r d) (hP : LeafForms r d)
    (hl : LeafRefsLaw lk r d) (hL : LeafLegsLaw K lk r d) (hML : LeafMapLegs K lk r d)
    (hFL : LeafFormLaw K Kt (fun v => K.gen v.src v.tgt v.f) lk r d) (hTL : LeafTypedLaw K lk r d)
    (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hlkOn : ∀ p, r.program.length ≤ p → p < (r.program ++ lk.prog r d).length →
      MagicBlocks.OnWord letters ((r.program ++ lk.prog r d).word p))
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length)
    (hEb : FormBanks K (r.wlpFE lk d)) (hlkNE : NoEmpty (lk.prog r d)) (h : wlpStep ops lk r d = some r') :
    r'.WellTyped K ∧ r'.ExprTyped K ∧
      (∀ fm ∈ r'.forms, ∃ src tgt, r'.exprLegs K fm.node = some ([], tgt) ∧ r'.exprLegs K fm.map = some (src, tgt)) ∧
      (∀ fm ∈ r'.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
        ∀ N, fm.left = some N → K.bank false (K.wire N)) ∧
      (∀ fm ∈ r'.forms, K.gen (nodeValue K r' fm.map).src (nodeValue K r' fm.map).tgt (nodeValue K r' fm.map).f) ∧
      r'.FormsSound K Kt := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, hfaces, hforms⟩ := wlpStep_all h
  have hUe : r.leafU d = U := leafU_eq hs
  have hF' : LeafFaces r d (r.leafU d) := hS.faces
  have hF : LeafFaces r d U := hUe ▸ hF'
  set Y := r.faceWith (r.graph.leafKi d)
  set s₀ := r.wlpS₀ lk d
  set x := wlpContent ops lk r d U (r.wlpNew lk d)
  have hR : WlpExt x.1 r' := ⟨⟨[], by rw [hprog]; simp⟩, ⟨[], by rw [hexprs]; simp⟩⟩
  obtain ⟨⟨mx, hmx⟩, ⟨ex, hex⟩⟩ := wlpContent_ext ops lk r d U (r.wlpNew lk d)
  have hEs : s₀.Extends r' := ⟨⟨mx, by rw [hprog]; exact hmx⟩, ⟨ex, by rw [hexprs]; exact hex⟩⟩
  have hE₀ : r.Extends s₀ := ⟨⟨lk.prog r d, rfl⟩, ⟨lk.exprs r d, rfl⟩⟩
  have hEr : r.Extends r' := ⟨⟨lk.prog r d ++ mx, by rw [hprog, hmx]; simp⟩,
    ⟨lk.exprs r d ++ ex, by rw [hexprs, hex]; simp⟩⟩
  have hOr : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hTs : s₀.WellTyped K := wellTyped_extend hOr hE₀ hL.typed
  have hbs : ∀ e ∈ s₀.exprs, e.NodesBelow s₀.program.length := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (show r.program.length ≤ (r.program ++ lk.prog r d).length by simp) e
        (hI.exprsBelow e he)
    · exact hlkE e he
  have hOs : OldExprs K s₀ := ⟨hlkB, hbs, hTs, hK⟩
  have hsp : s₀.program = r.program ++ lk.prog r d := rfl
  have hrp : ∃ m, r'.program = s₀.program ++ m := hEs.program
  obtain ⟨m', hm'⟩ := hrp
  -- words of the program after the move are nonempty
  have hGood := wlpStep_good hK hI hF' hP hl hlkB hlkE hro h
  have hne' := wlp_words_nonempty h hGood.1 hI.wordsNonempty hlkNE
  -- the old content of the face beyond
  obtain ⟨its, hlρ, hfa⟩ := hI.contentItems Y hF.beyond.1
  have lρr : r.LegsAt K Y.2.2 [] its.flatten := legsAt_of_typed hI.typed hlρ
  have hW : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
      (Record.faceReading Y) its := by
    refine forall₂_words r.program r.itemWord ?_ ?_
    · exact forall₂_imp_of_mem (fun it l _ _ e => by rw [e, itemWord_length_eq]) hfa
    · rw [lρr.2.2.1, hI.contentWord Y hF.beyond.1]
  have hsplit := beyond_split (lk := lk) hI hF
  rw [hsplit.1] at hW
  obtain ⟨m₁, IC, rfl, hW₁, hWC⟩ := forall₂_append_left_split _ _ _ hW
  obtain ⟨IA, IF, rfl, hWA, hWF⟩ := forall₂_append_left_split _ _ _ hW₁
  have hflat : (IA ++ IF ++ IC).flatten = IA.flatten ++ IF.flatten ++ IC.flatten := by simp
  rw [hflat] at lρr
  have lρ := legsAt_extend hOr hEr lρr
  have honρ := lρr.2.2.2
  -- the emitted vector
  obtain ⟨Ns, UI, hlE, hNs, hUI⟩ := hL.legs
  have lEs : s₀.LegsAt K (r.wlpFE lk d).node [] (Ns.flatten ++ UI) := legsAt_of_typed hTs hlE
  have lE := legsAt_extend hOs hEs lEs
  have honE := lEs.2.2.2
  -- the words on the program after the move
  have wr : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) → itemsWord r'.program l = itemsWord r.program l :=
    fun l hl' => by
      obtain ⟨m, hm⟩ := hEr.program; rw [hm]; exact itemsWord_append_prog _ _ _ hl'
  have ws : ∀ l : List Item, (∀ it ∈ l, it.InProgram s₀.program) → itemsWord r'.program l = itemsWord s₀.program l :=
    fun l hl' => by rw [hm']; exact itemsWord_append_prog _ _ _ hl'
  have onA : ∀ it ∈ IA.flatten, it.InProgram r.program := fun it hit => honρ it (by simp [hit])
  have onF : ∀ it ∈ IF.flatten, it.InProgram r.program := fun it hit => honρ it (by simp [hit])
  have onC : ∀ it ∈ IC.flatten, it.InProgram r.program := fun it hit => honρ it (by simp [hit])
  have onN : ∀ it ∈ Ns.flatten, it.InProgram s₀.program := fun it hit => honE it (by simp [hit])
  have onU : ∀ it ∈ UI, it.InProgram s₀.program := fun it hit => honE it (by simp [hit])
  have hpre := wlpPre_lt hI hF.beyond.1
  have hsuf := wlpSuf_lt hI hF.beyond.1 U
  have hwA : itemsWord r.program IA.flatten = (r.wlpPre d).flatMap r.itemWord := forall₂_flatten_words _ _ hWA
  have hwF : itemsWord r.program IF.flatten = (leafFar U).flatMap r.itemWord := forall₂_flatten_words _ _ hWF
  have hwC : itemsWord r.program IC.flatten = (r.wlpSuf d U).flatMap r.itemWord := forall₂_flatten_words _ _ hWC
  have hwN : itemsWord s₀.program Ns.flatten = (r.wlpNew lk d).flatMap s₀.itemWord := forall₂_flatten_words _ _ hNs
  -- the record with the emitted vector typechecks
  have hT₀ : s₀.ExprTyped K := exprTyped_extend_of hOr hE₀ hI.exprTyped hI.exprBackward hTL.exprTyped
  -- the state of the old content of the face beyond
  have hlρ' : r.exprLegs K (r.wlpFρ d).node = some ([], IA.flatten ++ (IF.flatten ++ IC.flatten)) := by
    rw [hP.beyondNode, hlρ]; simp
  have hρr : ChainState K Kt (kbankW K) (fun v => K.gen v.src v.tgt v.f) r (r.wlpFρ d)
      (IA.flatten ++ (IF.flatten ++ IC.flatten)) := by
    obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems _ hP.beyondMem
    rw [hlρ'] at h₁
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
    exact ⟨hOr, hI.exprTyped, hFS.1 _ hP.beyondMem, (hI.formsInBanks _ hP.beyondMem).1,
      (hI.formsInBanks _ hP.beyondMem).2, hI.formsGen _ hP.beyondMem, hlρ', src, h₂⟩
  have hρ := hρr.ext hE₀ hOs hT₀
  -- the state of the emitted vector
  obtain ⟨SE, hmE⟩ := hML.map _ hlE
  have hE : ChainState K Kt (kbankW K) (fun v => K.gen v.src v.tgt v.f) s₀ (r.wlpFE lk d) (Ns.flatten ++ UI) :=
    ⟨hOs, hT₀, hFL.sound, hEb.1, hEb.2, hFL.gen, hlE, SE, hmE⟩
  -- the record after the move
  obtain ⟨-, hBk', -⟩ := wlpStep_refs_of_stage hI hF' hP hl h
  have hBx : x.1.ExprsBackward := exprsBackward_congr_wlp hexprs.symm hBk'
  have hon' := (wlpStep_programOn hK hbl hI hF' hP hl hlkB hlkE hlkOn hro hEb h).1
  have hiw : ∀ it ∈ r.wlpPre d ++ r.wlpSuf d U, s₀.itemWord it = r.itemWord it := fun it hit =>
    itemWord_progExt r (lk.prog r d) it (by
      rcases List.mem_append.mp hit with h' | h'
      · exact hpre it h'
      · exact hsuf it h')
  have hstr : ∀ l : List RItem, itemsString s₀.program (l.map r.wlpItemPair) = l.flatMap s₀.itemWord :=
    fun l => itemsString_wlpItemPair_eq r _ l
  have neS : ∀ it : Item, it.InProgram s₀.program → it.word s₀.program ≠ [] := fun it hit =>
    item_word_ne_of_inProgram (fun p hp => by
      have := hne' p (by rw [hm', List.length_append]; omega)
      rwa [hm', WordProgram.word_append _ _ hp] at this) hit
  have onA' : ∀ it ∈ IA.flatten, it.InProgram s₀.program := fun it h' => Item.inProgram_append _ (onA it h')
  have onC' : ∀ it ∈ IC.flatten, it.InProgram s₀.program := fun it h' => Item.inProgram_append _ (onC it h')
  have onF' : ∀ it ∈ IF.flatten, it.InProgram s₀.program := fun it h' => Item.inProgram_append _ (onF it h')
  have wA₀ : itemsWord s₀.program IA.flatten = itemsWord r.program IA.flatten := itemsWord_append_prog _ _ _ onA
  have wC₀ : itemsWord s₀.program IC.flatten = itemsWord r.program IC.flatten := itemsWord_append_prog _ _ _ onC
  have wF₀ : itemsWord s₀.program IF.flatten = itemsWord r.program IF.flatten := itemsWord_append_prog _ _ _ onF
  have c := wlpContent_forms ops hrot hK hdim PL M hbl lk r d U (r.wlpNew lk d) hρ hE hBx
    (fun p hp => by rw [← hprog] at hp ⊢; exact hon' p hp)
    (fun p hp => by rw [← hprog] at hp ⊢; exact hne' p hp)
    (fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := hpre it hit
      show it.node < (r.program ++ lk.prog r d).length
      simp only [List.length_append]; omega)
    (by
      rw [wA₀, hwA, hstr]
      exact List.flatMap_congr fun it hit => (hiw it (List.mem_append_left _ hit)).symm)
    (fun it h' => neS it (onA' it h'))
    (by rw [hwN, ← itemsLetters_eq_itemWord])
    (fun hU => by
      subst hU
      refine ⟨items_nil_of_length (ws := s₀.program) (by rw [hUI, hUe]; rfl)
        (fun it hit => neS it (onU it hit)), ?_⟩
      cases hWF; rfl)
    (fun k p inv hU => by
      have hp := hubSplit_U_lt hI hs k p inv hU
      obtain ⟨hfar, hnear⟩ := itemWord_sides hI hs hU s₀ rfl
      obtain ⟨hfar', -⟩ := itemWord_sides hI hs hU r rfl
      have hcw : wlpCloseWord s₀.program p inv = wlpCloseWord r.program p inv := by
        simp only [wlpCloseWord, hsp, WordProgram.word_append _ _ hp]
      refine ⟨by rw [hsp, List.length_append]; omega, ?_, ?_⟩
      · rw [hUI, hUe, hU, hcw]
        simp only [leafNear, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hnear, closeWord_eq]
        simp only [crossWord, hsp, WordProgram.word_append _ _ hp]
      · rw [wF₀, hwF, hU, hcw]
        simp only [leafFar, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hfar', closeWord_eq, dualWord_dual])
    (wlpNewSuf_lt hI hF' hro U)
    (by
      rw [itemsWord_append', hwN, wC₀, hwC, hstr, List.flatMap_append]
      congr 1
      exact List.flatMap_congr fun it hit => (hiw it (List.mem_append_right _ hit)).symm)
    (fun it h' => by
      rcases List.mem_append.mp h' with h' | h'
      · exact neS it (onN it h')
      · exact neS it (onC' it h'))
  -- back to the record after the move
  have hv' : nodeValue K r' = nodeValue K x.1 := nodeValue_congr_wlp hprog hexprs
  have hl' : r'.exprLegs K = x.1.exprLegs K := exprLegs_congr_wlp hprog hexprs
  have memF : ∀ g ∈ r'.forms, (g ∈ r.forms ∧ g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 ∧
      g.node ≠ (r.faceWith d).2.2) ∨ g = x.2 := by
    intro g hg
    rw [hforms, List.mem_append, List.mem_filter, List.mem_singleton] at hg
    rcases hg with ⟨hg, hp⟩ | rfl
    · left
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hp
      exact ⟨hg, hp.1, hp.2⟩
    · right; rfl
  have hon₀ := itemsOn_of_wellTyped hI.typed
  have hlt : ∀ g ∈ r.forms, g.node < r.exprs.length ∧ g.map < r.exprs.length := fun g hg => by
    obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems g hg
    exact ⟨exprLegs_lt_of_some h₁, exprLegs_lt_of_some h₂⟩
  have sound' : ∀ fm ∈ r'.forms, r'.FormSoundAt K Kt fm := by
    intro g hg
    rcases memF g hg with ⟨hg, -, -⟩ | rfl
    · obtain ⟨hn, hm, hb, hF⟩ := hFS.1 g hg
      refine ⟨lt_of_lt_of_le hn hEr.length_le, lt_of_lt_of_le hm hEr.length_le, ?_⟩
      rw [nodeValue_extend hK hEr hI.backward hI.exprsBelow _ hn, nodeValue_extend hK hEr hI.backward hI.exprsBelow _ hm]
      exact ⟨hb, hF⟩
    · obtain ⟨hn, hm, hb, hF⟩ := c.sound
      exact ⟨by rw [hexprs]; exact hn, by rw [hexprs]; exact hm, by rw [hv']; exact ⟨hb, hF⟩⟩
  refine ⟨wellTyped_congr_wlp hprog hexprs c.old.typed, exprTyped_congr_wlp hv' hexprs c.typed,
    fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, sound', fun f' hf' => ?_⟩
  · rcases memF g hg with ⟨hg, -, -⟩ | rfl
    · obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems g hg
      exact ⟨src, tgt, by rw [exprLegs_extend hK hEr hI.backward hI.exprsBelow hon₀ _ (hlt g hg).1, h₁],
        by rw [exprLegs_extend hK hEr hI.backward hI.exprsBelow hon₀ _ (hlt g hg).2, h₂]⟩
    · obtain ⟨S', hS'⟩ := c.map
      exact ⟨S', _, by rw [hl']; exact c.node, by rw [hl']; exact hS'⟩
  · rcases memF g hg with ⟨hg, -, -⟩ | rfl
    · exact hI.formsInBanks g hg
    · exact ⟨fun N e => c.right N e, fun N e => c.left N e⟩
  · rcases memF g hg with ⟨hg, -, -⟩ | rfl
    · rw [nodeValue_extend hK hEr hI.backward hI.exprsBelow _ (hlt g hg).2]; exact hI.formsGen g hg
    · rw [hv']; exact c.gen
  · rcases wlpStep_face_cases' hI hF' h hs hf' with ⟨-, hc⟩ | ⟨f, hf, hd, hk, -, hc⟩
    · refine ⟨x.2, ?_, hc.symm⟩
      rw [hforms]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨g, hg, hgn⟩ := hFS.2 f hf
      refine ⟨g, ?_, hgn.trans hc.symm⟩
      rw [hforms, List.mem_append, List.mem_filter]
      refine Or.inl ⟨hg, ?_⟩
      have n₁ : g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 := by
        rw [hgn]; intro e
        have := eq_of_nodup_map hI.contentsFree.1 hf hF.beyond.1 e
        exact hk (this ▸ hF.beyond.2.1)
      have n₂ : g.node ≠ (r.faceWith d).2.2 := by
        rw [hgn]; intro e
        have := eq_of_nodup_map hI.contentsFree.1 hf hF.bigon.1 e
        exact hd (this ▸ hF.bigon.2)
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨n₁, n₂⟩

end SymPlGH.Paper.Section14Record
