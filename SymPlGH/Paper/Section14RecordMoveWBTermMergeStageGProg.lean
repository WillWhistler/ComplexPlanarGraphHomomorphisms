module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvInit
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFaceAt
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsRot

/-!
# The unshaded bigon on records: the invariants of the expressions with nodes appended to the program (Lemma 14.23)

Nodes appended to the program keep the invariants of the expressions and forms (`Record.GState.ofProgram`), when the
program stays backward and writes nonempty words of the listed letters; the items and values of the expressions are
unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **Nodes appended to the program keep the invariants at the old nodes**, the items and the values. -/
theorem oldExprs_pushProgram {s : Record} (hO : OldExprs K s) (more : WordProgram)
    (hB : Backward (s.program ++ more)) :
    OldExprs K { s with program := s.program ++ more } ∧
      (∀ i, ({ s with program := s.program ++ more } : Record).exprLegs K i = s.exprLegs K i) ∧
      (∀ i < s.exprs.length, nodeValue K { s with program := s.program ++ more } i = nodeValue K s i) := by
  have hext : s.Extends { s with program := s.program ++ more } := ⟨⟨more, rfl⟩, ⟨[], by simp⟩⟩
  have hon := itemsOn_of_wellTyped hO.typed
  have hl : ∀ i, ({ s with program := s.program ++ more } : Record).exprLegs K i = s.exprLegs K i := by
    intro i
    by_cases hi : i < s.exprs.length
    · exact exprLegs_extend hO.detached hext hO.backward hO.below hon i hi
    · unfold Record.exprLegs
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        rw [legsFrom_eq, length_foldApp]; simp at hi ⊢; omega), List.getElem?_eq_none (by
        rw [legsFrom_eq, length_foldApp]; simp at hi ⊢; omega)]
  have hv : ∀ i < s.exprs.length, nodeValue K { s with program := s.program ++ more } i = nodeValue K s i :=
    fun i hi => nodeValue_extend hO.detached hext hO.backward hO.below i hi
  refine ⟨⟨hB, fun e he => ENode.nodesBelow_mono (by simp) e (hO.below e he), ?_, hO.detached⟩, hl, hv⟩
  exact wellTyped_extend hO hext fun i h₁ h₂ => by simp at h₂; omega

/-- **Nodes appended to the program keep the invariants of the expressions and forms.** -/
theorem Record.GState.ofProgram {s : Record} (hg : s.GState K Kt letters bank Gen) (more : WordProgram)
    (hB : Backward (s.program ++ more)) (hne : ∀ p < (s.program ++ more).length, (s.program ++ more).word p ≠ [])
    (hon : ∀ p < (s.program ++ more).length, MagicBlocks.OnWord letters ((s.program ++ more).word p)) :
    ({ s with program := s.program ++ more } : Record).GState K Kt letters bank Gen ∧
      (∀ i, ({ s with program := s.program ++ more } : Record).exprLegs K i = s.exprLegs K i) ∧
      (∀ i < s.exprs.length, nodeValue K { s with program := s.program ++ more } i = nodeValue K s i) := by
  obtain ⟨hO, hl, hv⟩ := oldExprs_pushProgram hg.old more hB
  have hext : s.Extends { s with program := s.program ++ more } := ⟨⟨more, rfl⟩, ⟨[], by simp⟩⟩
  refine ⟨⟨hO, fun i hi => ?_, hg.exprBackward, hne, hon, hg.linear, hg.contentsFree, hg.mapsFree, hg.formsNodup,
    ⟨hg.below.forms, hg.below.faces⟩, fun fm hfm => ?_, fun fm hfm => formSoundAt_extend hg.old hext (hg.sound fm hfm), hg.banks,
    fun fm hfm => ?_, hg.hasForm, ?_, ?_⟩, hl, hv⟩
  · have hi' : i < s.exprs.length := hi
    have := hg.exprTyped i hi'
    have hr : ∀ c ∈ (s.exprs[i]'hi').refs, c < s.exprs.length := fun c hc =>
      lt_trans (hg.exprBackward i hi' c hc) hi'
    show match (s.exprs[i]'hi') with
      | .apply m a => (nodeValue K _ a).tgt = (nodeValue K _ m).src
      | .mcomp a b => (nodeValue K _ a).tgt = (nodeValue K _ b).src
      | .rotate a _ => (nodeValue K _ a).src = []
      | .rotMap tR tL j k => _
      | _ => True
    revert this hr
    cases (s.exprs[i]'hi') <;> simp only [ENode.refs, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      false_implies, implies_true, List.mem_singleton, forall_eq] <;> intros <;> simp_all
  · obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems fm hfm
    exact ⟨src, tgt, by rw [hl, h₁], by rw [hl, h₂]⟩
  · rw [hv _ (hg.below.forms fm hfm).2]; exact hg.gen fm hfm
  · have hbe : ({ s with program := s.program ++ more } : Record).below = s.below :=
      WBVisitKeys.below_eq_of_exprs rfl
    unfold Record.BelowSep; rw [hbe]; exact hg.belowSep
  · exact fixedArity_extend hext hg.old.below hg.fixedArity (new := []) (by simp) (by simp)

/-- **A rotation of a content across the string of a node of the program keeps the invariants**, when the content
starts with items spelling the dual of that string; the items of the new content are rotated. -/
theorem Record.GState.rotFace_step {s : Record} (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ}
    (hfi : fi < s.faces.length) {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm) {p : ℕ}
    (hp : p < s.program.length) {S T₁ T₂ : List Item} (hc : s.exprLegs K fm.node = some ([], T₁ ++ T₂))
    (hm : s.exprLegs K fm.map = some (S, T₁ ++ T₂))
    (hw : itemsWord s.program T₁ = WordNode.dualWord (s.program.word p)) (hT₁ : ∀ x ∈ T₁, x.word s.program ≠ []) :
    (s.rotFace ops fi p (s.program.word p).length).GState K Kt letters bank Gen ∧
      (s.rotFace ops fi p (s.program.word p).length).formOfNode
        ((s.rotFace ops fi p (s.program.word p).length).contentOf fi) = some (rotateForm ops s fm p) ∧
      (s.rotFace ops fi p (s.program.word p).length).exprLegs K (s.exprs.length + 4) = some ([], T₂ ++ T₁) ∧
      (∃ S', (s.rotFace ops fi p (s.program.word p).length).exprLegs K (s.exprs.length + 3) = some (S', T₂ ++ T₁)) ∧
      (s.rotFace ops fi p (s.program.word p).length).exprs.length = s.exprs.length + 5 ∧
      (s.rotFace ops fi p (s.program.word p).length).program = s.program ∧
      (s.rotFace ops fi p (s.program.word p).length).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4)) ∧
      (∀ i < s.exprs.length, nodeValue K (s.rotFace ops fi p (s.program.word p).length) i = nodeValue K s i) ∧
      nodeValue K (s.rotFace ops fi p (s.program.word p).length) (s.exprs.length + 4) =
        NVal.rotateOut (s.program.word p).length (nodeValue K s (s.contentOf fi)) ∧
      (s.rotFace ops fi p (s.program.word p).length).forms =
        s.forms.map (fun h => if h.node = fm.node then rotateForm ops s fm p else h) := by
  have hr := hg.faceRot hfi hfo
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hg.old.typed fm.node (hg.sound fm hmem).1
  rw [hc] at hce; cases hce
  set P := itemsWord s.program T₁ with hP
  have hpw : s.program.word p = WordNode.dualWord P := by rw [hw, dualWord_dualWord]
  have hPl : P.length = (s.program.word p).length := by rw [hw, length_dualWord']
  have hv : (nodeValue K s fm.node).tgt = P ++ itemsWord s.program T₂ := by
    rw [← hct, itemsWord_app]
  have hJ : (nodeValue K s fm.map).tgt = P ++ itemsWord s.program T₂ := by
    rw [hg.mapTgt hmem, hv]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := Record.rotFace_spec hdim PL ops M hfi hfo hmem hr.nodes
    (hg.sound fm hmem) hr.right hr.left hpw (hg.on p hp) hv hJ
  rw [hPl] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  obtain ⟨tW, tL, tC, tE⟩ := rotFace_typed ops hrot M hg.old hfo (hg.sound fm hmem) hr.right hr.left hp
    (hg.ne p hp) (hg.on p hp) hc hm hw hT₁
  have hsw := rotFace_swap ops hfi hfo p (s.program.word p).length
  obtain ⟨r₁, f₁⟩ := rotSideNode_facts ops true (s.program.word p) p fm.right
  obtain ⟨r₂, f₂⟩ := rotSideNode_facts ops false (s.program.word p) p fm.left
  obtain ⟨bN, bM⟩ := Record.FaceSwap.below_rot hg.exprBackward hsw.exprs r₁ r₂ (hg.sound fm hmem).2.1
    (hg.sound fm hmem).1
  obtain ⟨S', hS'⟩ := tC
  have hbel : ∀ e ∈ (s.rotFace ops fi p (s.program.word p).length).exprs,
      e.NodesBelow (s.rotFace ops fi p (s.program.word p).length).program.length := by
    rw [h₇, h₆]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hg.old.below e he
    · exact rotateNodes_below ops s fm hp e he
  have hlen : (s.rotFace ops fi p (s.program.word p).length).exprs.length = s.exprs.length + 5 := by
    rw [h₆]; simp [rotateNodes]
  refine ⟨hg.of_swap hsw ⟨by rw [h₇]; exact hg.old.backward, hbel, tW, hg.old.detached⟩
    (tE hg.exprTyped hg.exprBackward)
    (rotFace_backward ops hfo hg.exprBackward (hg.sound fm hmem).1 (hg.sound fm hmem).2.1 p _)
    (by rw [h₇]; exact hg.ne) (by rw [h₇]; exact hg.on) ⟨S', _, tL, hS'⟩ h₃
    ⟨optBank_rotWire ops (hg.on p hp) hr.right, optBank_rotWire ops (hg.on p hp) hr.left⟩
    (h₁₀ hbl (hg.gen fm hmem))
    ⟨[s.exprs.length + 4], by simp, by simp, bN⟩
    ⟨[s.exprs.length + 3, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1], by simp, by simp, bM⟩
    (by intro e he; simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> first | assumption | trivial),
    by rw [h₁]; exact h₂, tL, ⟨S', hS'⟩, hlen, h₇, h₉, h₅, h₄, h₈⟩

/-- **The content of a face rotated by the letters of the first items of its reading keeps the invariants**, and its
items are read along the rotated reading. -/
theorem Record.FaceAt.rotBy {s : Record} {W : RItem → Word} (hg : s.GState K Kt letters bank Gen)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters bank Gen)
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters)
    {fi : ℕ} (hfi : fi < s.faces.length) {L₁ L₂ : List RItem} (h : s.FaceAt K fi (L₁ ++ L₂) W)
    {l : List (ℕ × Bool)} (hl : ∀ x ∈ l, x.1 < s.program.length) (hw : itemsString s.program l = L₁.flatMap W) :
    (s.rotBy ops fi l).GState K Kt letters bank Gen ∧ (s.rotBy ops fi l).FaceAt K fi (L₂ ++ L₁) W ∧
      (∃ more : WordProgram, (s.rotBy ops fi l).program = s.program ++ more) ∧
      (∃ c, (s.rotBy ops fi l).faces = s.faces.modify fi (fun f => (f.1, f.2.1, c))) ∧
      (∃ new : List ENode, (s.rotBy ops fi l).exprs = s.exprs ++ new) ∧
      (∀ i < s.exprs.length, nodeValue K (s.rotBy ops fi l) i = nodeValue K s i) ∧
      (∀ h ∈ s.forms, h.node ≠ s.contentOf fi → h ∈ (s.rotBy ops fi l).forms) := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  have hnode : fm.node = s.contentOf fi := (Record.formOfNode_mem_node hfo).2
  obtain ⟨G₁, G₂, rfl, hF₁, hF₂⟩ := forall₂_groups_split hF
  have hw₁ : itemsWord s.program G₁.flatten = L₁.flatMap W := by
    rw [itemsWord_flatten]
    clear hF₂ hc hm hG hw hF
    induction hF₁ with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.flatten_cons, List.flatMap_cons, h, ih]
  have hc' : s.exprLegs K fm.node = some ([], G₁.flatten ++ G₂.flatten) := by rw [hc, List.flatten_append]
  have hm' : s.exprLegs K fm.map = some (S, G₁.flatten ++ G₂.flatten) := by rw [hm, List.flatten_append]
  have hin : ∀ l ∈ G₁ ++ G₂, ∀ x ∈ l, x.InProgram s.program ∧ x.word s.program ≠ [] := hG
  cases hpa : pushAll s.program (Record.dualPairs l) with
  | mk po ws =>
  cases po with
  | none =>
    have hl0 : l = [] := by
      rcases l with _ | ⟨x, l⟩
      · rfl
      · exfalso
        have e : Record.dualPairs (x :: l) = Record.dualPairs l ++ [(x.1, !x.2)] := by simp [Record.dualPairs]
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show Record.dualPairs (x :: l) ≠ [] by simp [e])
        rw [hy] at hpa
        simp [pushAll] at hpa
    subst hl0
    have hrw : s.rotBy ops fi [] = s := by unfold Record.rotBy; rw [hpa]
    rw [hrw]
    -- the first items spell nothing, so there are none
    have hG₁ : G₁.flatten = [] := by
      have h0 : itemsWord s.program G₁.flatten = [] := by rw [hw₁, ← hw]; rfl
      rcases hG₁ : G₁.flatten with _ | ⟨x, xs⟩
      · rfl
      · exfalso
        have hx : x ∈ G₁.flatten := by rw [hG₁]; exact List.mem_cons_self
        obtain ⟨g, hg', hxg⟩ := List.mem_flatten.mp hx
        have := (hin g (List.mem_append_left _ hg') x hxg).2
        rw [hG₁] at h0
        simp [itemsWord] at h0
        exact this h0.1
    refine ⟨hg, ⟨fm, hfo, S, G₂ ++ G₁, ?_, ?_, forall₂_app hF₂ hF₁, fun g hg' x hx => hin g ?_ x hx⟩,
      ⟨[], by simp⟩, ⟨s.contentOf fi, ?_⟩, ⟨[], by simp⟩, fun _ _ => rfl, fun h hh _ => hh⟩
    · rw [hc', List.flatten_append, hG₁]; simp
    · rw [hm', List.flatten_append, hG₁]; simp
    · rcases List.mem_append.mp hg' with h' | h'
      · exact List.mem_append_right _ h'
      · exact List.mem_append_left _ h'
    · exact (faces_modify_self _ _ _ rfl).symm
  | some p =>
    have hdl : ∀ x ∈ Record.dualPairs l, x.1 < s.program.length := fun x hx => by
      obtain ⟨y, hy, e⟩ := mem_dualPairs hx; rw [← e]; exact hl y hy
    obtain ⟨⟨more, hmore⟩, hB', hlt, hacc, -⟩ := pushAll_spec hg.old.backward (Record.dualPairs l) hdl
    rw [hpa] at hmore hB' hlt hacc
    simp only at hmore hB' hlt hacc
    subst hmore
    have hp : p < (s.program ++ more).length := hlt p rfl
    have hwp : (s.program ++ more).word p = WordNode.dualWord (itemsString s.program l) := by
      rw [show (s.program ++ more).word p = accWordS (s.program ++ more) (some p) from rfl, hacc,
        itemsString_dualPairs_mg]
    have hon' : ProgAll (MagicBlocks.OnWord letters) (s.program ++ more) := by
      have := progAll_onWord_pushAll hg.old.backward hg.on (Record.dualPairs l) hdl
      rwa [hpa] at this
    have hne' : ProgAll (fun W => W ≠ []) (s.program ++ more) := by
      have := progAll_ne_pushAll hg.old.backward hg.ne (Record.dualPairs l) hdl
      rwa [hpa] at this
    obtain ⟨hg₁, hl₁, hv₁⟩ := hg.ofProgram more hB' hne' hon'
    set s₁ : Record := { s with program := s.program ++ more } with hs₁
    have hlenP : (s₁.program.word p).length = (itemsString s.program l).length := by
      show ((s.program ++ more).word p).length = _; rw [hwp, length_dualWord']
    have hrw : s.rotBy ops fi l = s₁.rotFace ops fi p (s₁.program.word p).length := by
      unfold Record.rotBy; rw [hpa, hlenP]
    have hinP : ∀ l ∈ G₁ ++ G₂, ∀ x ∈ l, x.InProgram s₁.program ∧ x.word s₁.program ≠ [] :=
      items_append_prog hin
    have hw₁' : itemsWord s₁.program G₁.flatten = WordNode.dualWord (s₁.program.word p) := by
      show itemsWord (s.program ++ more) G₁.flatten = WordNode.dualWord ((s.program ++ more).word p)
      rw [itemsWord_append_prog _ _ _ (fun x hx => by
          obtain ⟨g, hg', hxg⟩ := List.mem_flatten.mp hx
          exact (hin g (List.mem_append_left _ hg') x hxg).1),
        hwp, dualWord_dualWord, hw₁, hw]
    have hT₁ : ∀ x ∈ G₁.flatten, x.word s₁.program ≠ [] := fun x hx => by
      obtain ⟨g, hg', hxg⟩ := List.mem_flatten.mp hx
      exact (hinP g (List.mem_append_left _ hg') x hxg).2
    obtain ⟨r1, r2, r3, ⟨S', r4⟩, r5, r6, r7, r8, -, r10⟩ := hg₁.rotFace_step hdim PL ops hrot M hbl hfi hfo hp
      (by rw [hl₁]; exact hc') (by rw [hl₁]; exact hm') hw₁' hT₁
    rw [hrw]
    refine ⟨r1, ⟨rotateForm ops s₁ fm p, r2, S', G₂ ++ G₁, ?_, ?_, ?_, ?_⟩, ⟨more, r6⟩, ⟨_, r7⟩,
      ⟨rotateNodes ops s₁ fm p (s₁.program.word p).length, ?_⟩, fun i hi => by rw [r8 i hi, hv₁ i hi],
      fun h hh hne => by
        rw [r10]
        exact List.mem_map.mpr ⟨h, hh, by rw [if_neg (by rw [hnode]; exact hne)]⟩⟩
    · show _ = some ([], (G₂ ++ G₁).flatten); rw [List.flatten_append]; exact r3
    · show _ = some (S', (G₂ ++ G₁).flatten); rw [List.flatten_append]; exact r4
    · rw [r6]
      have := forall₂_words_append (more := more) (forall₂_app hF₂ hF₁) (fun g hg' x hx => (hin g (by
        rcases List.mem_append.mp hg' with h' | h'
        · exact List.mem_append_right _ h'
        · exact List.mem_append_left _ h') x hx).1)
      exact this
    · rw [r6]
      intro g hg' x hx
      exact hinP g (by
        rcases List.mem_append.mp hg' with h' | h'
        · exact List.mem_append_right _ h'
        · exact List.mem_append_left _ h') x hx
    · have := rotFace_swap ops (s := s₁) hfi hfo p (s₁.program.word p).length
      exact this.exprs

end SymPlGH.Paper.Section14Record
