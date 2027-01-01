module

public import SymPlGH.Paper.Section14CompositeDiscsMoveM2
public import SymPlGH.Paper.Section14CompositeDiscsClear
public import SymPlGH.Paper.Section14CompositeBodiesWBClear

/-!
# The discs at the clearing of the unshaded bigon (Theorem 14.10, `Clearing`; Section 14.10, Lemma 14.43)

The clearing (`Record.wbClearRec`) writes cups, chains of cups and, in a wrapped pass or a change of listing, the
nodes of the rotation of the form of the content set aside (`Record.wrapFix`): the two sides, the map of the rotation,
and a fixed scalar times it, with no rotated node. The map of the rotation is its one critical node; it has its disc
when the sides of the rotations of banked forms are read in every final record that extends these four nodes
(`RotReadSpecW`, which gives `RotReadSpec`). The new forms have the last cup of a chain, the map of an old form, a
content of a face or node `0` as their map, so their maps are not loose; and the contents of the faces after a pass
are chains of cups on contents. So the clearing grows the record (`dGrow_wbClearRec`), when the records before its
two passes keep the invariants between the stages and their disk faces are faces, and the words of the program of the
result are on the listed letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

/-! ## The rotations with four nodes -/

section RotW

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) {K : RecordKit} (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The sides of the rotations of banked forms are read, from the first four nodes**: the map of the rotation of a
banked form across the string of a node of the program on the listed letters reads its two sides in every final
record that extends the two sides, the map of the rotation and its scalar. -/
def RotReadSpecW : Prop :=
  ∀ (s : Record) (fm : BVForm) (p k : ℕ), p < s.program.length → k = (s.program.word p).length → fm.Banked bank →
    MagicBlocks.OnWord letters (s.program.word p) →
      ∀ Rf, (s.pushExprs ((rotateNodes ops s fm p k).take 4)).Extends Rf →
        Record.DiscHyps Cat dimE K wk m leg Rf →
          Record.RotRead Cat leg K Rf (s.exprs.length + 2) s.exprs.length (s.exprs.length + 1) fm.map k

variable {Cat dimE wk m leg ops}

/-- The nodes of a rotation extend its first nodes. -/
theorem pushExprs_take_extends (s : Record) (L : List ENode) (n : ℕ) :
    (s.pushExprs (L.take n)).Extends (s.pushExprs L) :=
  ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨L.drop n, by simp [Record.pushExprs_exprs]⟩⟩

theorem rotReadSpec_of_W (h : RotReadSpecW Cat dimE wk m leg ops) : RotReadSpec Cat dimE wk m leg ops :=
  fun s fm p k hp hk hb hon Rf hR hH =>
    h s fm p k hp hk hb hon Rf (extends_trans (pushExprs_take_extends s _ 4) hR) hH

end RotW

/-! ## Words, chains of cups and contents -/

/-- **The words of the program are on the listed letters.** -/
def Record.WordsOn (letters : List ℕ) (s : Record) : Prop :=
  ∀ p < s.program.length, MagicBlocks.OnWord letters (s.program.word p)

theorem Record.WordsOn.of_extends {letters : List ℕ} {s s' : Record} (h : s.Extends s') (h' : Record.WordsOn letters s') :
    Record.WordsOn letters s := by
  intro p hp
  have := h' p (lt_of_lt_of_le hp h.programLength_le)
  rwa [extends_word h hp] at this

theorem at_app {Rf : Record} {E L : List ENode} (h : ∃ new, Rf.exprs = E ++ L ++ new) {k : ℕ} (hk : k < L.length) :
    Rf.exprs[E.length + k]? = some L[k] := by
  obtain ⟨new, hn⟩ := h
  rw [hn, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- The contents of the faces of a record with the invariants between the stages are earlier nodes. -/
theorem contents_lt_of_stageInv {K : RecordKit} {letters : List ℕ} {r : Record} (hS : StageInv K letters r) :
    ∀ f ∈ r.faces, f.2.2 < r.exprs.length := by
  intro f hf
  obtain ⟨its, hl, -⟩ := hS.contentItems f hf
  exact Record.exprLegs_lt hl

theorem find_face_or (r : Record) (k : ℕ) :
    (r.faces.find? fun f => decide (k ∈ f.1)).getD ([], [], 0) ∈ r.faces ∨
      (r.faces.find? fun f => decide (k ∈ f.1)).getD ([], [], 0) = ([], [], 0) := by
  rcases h : r.faces.find? (fun f => decide (k ∈ f.1)) with _ | f
  · right; simp only [h, Option.getD_none]
  · left; simp only [h, Option.getD_some]; exact List.mem_of_find?_eq_some h

theorem find_form_or (r : Record) (c : ℕ) :
    (r.forms.find? fun fm => fm.node == c).getD ⟨c, none, none, c⟩ ∈ r.forms ∨
      (r.forms.find? fun fm => fm.node == c).getD ⟨c, none, none, c⟩ = ⟨c, none, none, c⟩ := by
  rcases h : r.forms.find? (fun fm => fm.node == c) with _ | f
  · right; simp only [h, Option.getD_none]
  · left; simp only [h, Option.getD_some]; exact List.mem_of_find?_eq_some h

theorem wrapOldForm_or (r : Record) (fi : ℕ) :
    r.wrapOldForm fi ∈ r.forms ∨ r.wrapOldForm fi = ⟨0, none, none, 0⟩ := by
  unfold Record.wrapOldForm
  rcases h : r.formOfNode (r.faceGet fi).2.2 with _ | f
  · right; simp only [h, Option.getD_none]
  · left; simp only [h, Option.getD_some]; exact (Record.formOfNode_mem_node h).1

/-- The program with the node for the dual of the items read first extends the program and has that node. -/
theorem frontDual_grow_lt (ws : WordProgram) (w : ℕ) (xs : List (ℕ × Bool)) :
    (∃ more, (frontDual ws w xs).1 = ws ++ more) ∧ (frontDual ws w xs).2 < (frontDual ws w xs).1.length := by
  cases xs with
  | nil => exact ⟨⟨_, rfl⟩, by simp [frontDual]⟩
  | cons x xs =>
    obtain ⟨m₁, h₁⟩ := writePieces_grow ws (x :: xs)
    refine ⟨⟨m₁ ++ [.dual w, .cat (writePieces ws (x :: xs)).2 (writePieces ws (x :: xs)).1.length], ?_⟩,
      by simp [frontDual]⟩
    simp only [frontDual]
    rw [h₁, List.append_assoc]

/-! ## Steps that keep the expressions -/

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {bank : Bool → ℕ → Prop}

/-- A step that keeps the expressions and the forms, keeps the contents of the faces, and extends the program. -/
theorem dGrow_of_contents {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more) (he : s'.exprs = s.exprs)
    (hf : s'.forms = s.forms) (hfa : ∀ f ∈ s'.faces, ∃ g ∈ s.faces, g.2.2 = f.2.2) :
    Record.DGrow Cat dimE K wk m leg bank s s' := by
  refine ⟨⟨hp, ⟨[], by simp [he]⟩⟩, fun hb fm hfm => hb fm (by rw [← hf]; exact hfm),
    fun _ Rf _ _ hF => ⟨⟨fun fm hfm => ?_, fun f hf' => ?_, hF.zero⟩, ?_⟩⟩
  · rw [hf] at hfm; rw [he]; exact hF.maps fm hfm
  · obtain ⟨g, hg, e⟩ := hfa f hf'; rw [← e]; exact hF.faces g hg
  · intro j h1 h2; rw [he] at h2; omega

theorem dGrow_pushWords (s : Record) (more : WordProgram) :
    Record.DGrow Cat dimE K wk m leg bank s (s.pushWords more) :=
  dGrow_of_same ⟨more, rfl⟩ rfl rfl (fun _ h => h)

theorem dGrow_relistKeep (r : Record) (fi j : ℕ) : Record.DGrow Cat dimE K wk m leg bank r (r.relistKeep fi j) := by
  refine ⟨⟨⟨[], by simp [Record.relistKeep]⟩, ⟨[], by simp [Record.relistKeep]⟩⟩, fun hb => hb,
    fun _ Rf _ _ hF => ⟨⟨fun fm hfm => hF.maps fm hfm, fun f hf => ?_, hF.zero⟩, ?_⟩⟩
  · rcases List.mem_or_eq_of_mem_set hf with h | h
    · exact hF.faces f h
    · rw [h]; exact hF.content fi
  · intro j h1 h2; simp only [Record.relistKeep] at h2; omega

theorem dGrow_flipStem (r : Record) (j : ℕ) : Record.DGrow Cat dimE K wk m leg bank r (r.flipStem j) := by
  unfold Record.flipStem
  split
  · refine dGrow_of_contents ⟨_, rfl⟩ rfl rfl fun f hf => ?_
    simp only [Record.flipCrossing, Record.renameKey, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨g, hg, rfl⟩
  · exact Record.DGrow.refl r

/-! ## A pass and a change of listing -/

/-- **A pass grows the record**, when the contents of its faces are earlier nodes and it has a node. -/
theorem dGrow_passRec {r : Record} (hc : ∀ f ∈ r.faces, f.2.2 < r.exprs.length) (h0 : 0 < r.exprs.length) (k : ℕ) :
    Record.DGrow Cat dimE K wk m leg bank r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact Record.DGrow.refl r
  obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.stretchOf (r.graph.L k)))
  obtain ⟨m₂, h₂⟩ := Record.passCrossing_grow (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).1
    (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).2 r.keyBound
    ((r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id)
  have hcf0 := find_face_or r k
  generalize hcf : (r.faces.find? fun f => decide (k ∈ f.1)).getD ([], [], 0) = cupFace at hcf0 ⊢
  have hfm0 := find_form_or r cupFace.2.2
  generalize hfm : (r.forms.find? fun fm => fm.node == cupFace.2.2).getD ⟨cupFace.2.2, none, none, cupFace.2.2⟩ =
    form at hfm0 ⊢
  generalize hws : (passCrossing (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).1
    (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).2 r.keyBound
    ((r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id)).1 = ws at h₂
  generalize hpn : pieceNodes r.program (intervalPieces (r.stretchOf (r.graph.L k))) = pn
  set C₁ := cupChain ws pn cupFace.2.2 _ r.exprs.length
  set C₂ := cupChain ws pn form.map _ (r.exprs.length + pn.length)
  have hl₁ : C₁.length = pn.length := cupChain_length _ _ _ _ _
  have hl₂ : C₂.length = pn.length := cupChain_length _ _ _ _ _
  have hcupl : cupFace.2.2 < r.exprs.length := by
    rcases hcf0 with h | h
    · exact hc _ h
    · rw [h]; exact h0
  have hcupc : ∀ Rf, DF Rf r → ¬ Record.Loose Rf cupFace.2.2 := by
    intro Rf hF
    rcases hcf0 with h | h
    · exact hF.faces _ h
    · rw [h]; exact hF.zero
  have hformB : Banked bank r → form.Banked bank := by
    intro hb
    rcases hfm0 with h | h
    · exact hb _ h
    · rw [h]; exact banked_none bank _ _
  have hformM : ∀ Rf, DF Rf r → form.map < r.exprs.length ∧ ¬ Record.Loose Rf form.map := by
    intro Rf hF
    rcases hfm0 with h | h
    · exact hF.maps _ h
    · rw [h]; exact ⟨hcupl, hcupc Rf hF⟩
  refine ⟨⟨⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩, ⟨C₁ ++ C₂, List.append_assoc _ _ _⟩⟩, ?_, ?_⟩
  · intro hb g hg
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hg
    rcases hg with ⟨hg, -⟩ | rfl
    · exact hb g hg
    · exact ⟨(hformB hb).1, (hformB hb).2⟩
  · intro _ Rf hR _ hF
    obtain ⟨new, hnew⟩ := hR.exprs
    have hnew' : Rf.exprs = r.exprs ++ C₁ ++ C₂ ++ new := hnew
    have hc₁ : ∀ j (hj : j < pn.length), Rf.exprs[r.exprs.length + j]? = some (C₁[j]'(by rw [hl₁]; exact hj)) :=
      fun j hj => at_app ⟨C₂ ++ new, by rw [hnew']; simp⟩ (by rw [hl₁]; exact hj)
    have hc₂ : ∀ j (hj : j < pn.length),
        Rf.exprs[r.exprs.length + pn.length + j]? = some (C₂[j]'(by rw [hl₂]; exact hj)) := by
      intro j hj
      have := at_app (E := r.exprs ++ C₁) ⟨new, hnew'⟩ (show j < C₂.length by rw [hl₂]; exact hj)
      rwa [List.length_append, hl₁] at this
    have nl₁ : ¬ Record.Loose Rf (cupChainTop pn cupFace.2.2 r.exprs.length) :=
      cupChainTop_not_loose _ _ _ _ _ hc₁ (hcupc Rf hF)
    have nl₂ : ¬ Record.Loose Rf (cupChainTop pn form.map (r.exprs.length + pn.length)) :=
      cupChainTop_not_loose _ _ _ _ _ hc₂ (hformM Rf hF).2
    have hlen : (r.exprs ++ C₁ ++ C₂).length = r.exprs.length + 2 * pn.length := by
      simp only [List.length_append, hl₁, hl₂]; omega
    refine ⟨⟨fun g hg => ?_, fun f hf => ?_, hF.zero⟩, ?_⟩
    · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hg
      rcases hg with ⟨hg, -⟩ | rfl
      · exact hF.old (by show r.exprs.length ≤ (r.exprs ++ C₁ ++ C₂).length; simp) hg
      · refine ⟨?_, nl₂⟩
        show cupChainTop pn form.map (r.exprs.length + pn.length) < (r.exprs ++ C₁ ++ C₂).length
        rw [hlen]
        have := (hformM Rf hF).1
        unfold cupChainTop
        split_ifs with hp0
        · omega
        · have : 0 < pn.length := List.length_pos_iff.mpr hp0
          omega
    · simp only [List.mem_map] at hf
      obtain ⟨f₀, hf₀, rfl⟩ := hf
      show ¬ Record.Loose Rf (if k ∈ f₀.1 then cupChainTop pn f₀.2.2 r.exprs.length else f₀.2.2)
      split_ifs
      · by_cases hp0 : pn = []
        · simp only [cupChainTop, hp0, ite_true]; exact hF.faces f₀ hf₀
        · have e : cupChainTop pn f₀.2.2 r.exprs.length = cupChainTop pn cupFace.2.2 r.exprs.length := by
            simp [cupChainTop, hp0]
          rw [e]; exact nl₁
      · exact hF.faces f₀ hf₀
    · refine dCrit_of_none (L := C₁ ++ C₂) (List.append_assoc _ _ _) hR fun e he => ?_
      rcases List.mem_append.mp he with he | he
      · exact cupChain_not_discCritical _ _ _ _ _ e he
      · exact cupChain_not_discCritical _ _ _ _ _ e he

theorem dGrow_relistPlain (r : Record) (fi j : ℕ) : Record.DGrow Cat dimE K wk m leg bank r (r.relistPlain fi j) := by
  have hn : (r.relistPlain fi j).exprs = r.exprs ++ [r.relistNode fi j] := rfl
  have hx : r.Extends (r.relistPlain fi j) := ⟨⟨[], by simp [Record.relistPlain]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, fun hb g hg => hb g (List.mem_of_mem_filter hg),
    fun _ Rf hR _ hF => ⟨⟨fun g hg => ?_, fun f hf => ?_, hF.zero⟩, dCrit_of_none hn hR fun e he => ?_⟩⟩
  · exact hF.old (by rw [hn]; simp) (List.mem_of_mem_filter hg)
  · rw [relistPlain_faces] at hf
    rcases List.mem_or_eq_of_mem_set hf with h | h
    · exact hF.faces f h
    · rw [h]
      have a0 := at_new hn hR (i := 0) (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at a0
      exact not_loose_of_kind a0 (by unfold Record.relistNode; trivial)
  · simp only [List.mem_singleton] at he; subst he; simp [Record.relistNode, ENode.DiscCritical]

/-! ## The rotated content set aside -/

section Ops

variable {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotated content set aside gets its form**: the record grows when the form set aside is banked and its map
is an earlier node that is not loose, and the sides of the rotations are read. -/
theorem wrapFix_step (hRW : RotReadSpecW Cat dimE wk m leg ops) (s : Record) (fm : BVForm) (n p : ℕ)
    (hp : p < s.program.length) (hon : MagicBlocks.OnWord letters (s.program.word p)) :
    s.Extends (s.wrapFix ops fm n p) ∧
      (Banked (fun s b => K.bank s (K.wire b)) s → fm.Banked (fun s b => K.bank s (K.wire b)) →
        Banked (fun s b => K.bank s (K.wire b)) (s.wrapFix ops fm n p)) ∧
      ∀ Rf, (s.wrapFix ops fm n p).Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf s →
        fm.map < s.exprs.length → ¬ Record.Loose Rf fm.map → fm.Banked (fun s b => K.bank s (K.wire b)) →
        DF Rf (s.wrapFix ops fm n p) ∧ DCrit Cat K leg Rf s (s.wrapFix ops fm n p) := by
  have hn : (s.wrapFix ops fm n p).exprs = s.exprs ++ [rotSideNode ops true (s.program.word p) p fm.right,
      rotSideNode ops false (s.program.word p) p fm.left, .rotMap s.exprs.length (s.exprs.length + 1) fm.map
        (s.program.word p).length,
      .scalar (ops.rotConst fm.right fm.left (s.program.word p)) (s.exprs.length + 2)] := rfl
  have hl : (s.wrapFix ops fm n p).exprs.length = s.exprs.length + 4 := by rw [hn]; simp
  have hx : s.Extends (s.wrapFix ops fm n p) := ⟨⟨[], by simp [Record.wrapFix]⟩, ⟨_, hn⟩⟩
  have hpush : (s.pushExprs ((rotateNodes ops s fm p (s.program.word p).length).take 4)).Extends
      (s.wrapFix ops fm n p) :=
    ⟨⟨[], by simp [Record.pushExprs_program, Record.wrapFix]⟩,
      ⟨[], by simp [Record.pushExprs_exprs, Record.wrapFix, wrapNodes]⟩⟩
  refine ⟨hx, fun hb hfb g hg => ?_, fun Rf hR hH hF hfl hfn hfb => ⟨⟨fun g hg => ?_, fun f hf => hF.faces f hf,
    hF.zero⟩, ?_⟩⟩
  · simp only [Record.wrapFix, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hb g hg
    · have h := rotateForm_banked' (ops := ops) s fm p hon hfb
      exact ⟨h.1, h.2⟩
  · simp only [Record.wrapFix, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hF.old (by rw [hl]; omega) hg
    · have a2 := at_new hn hR (i := 2) (by simp)
      have a3 := at_new hn hR (i := 3) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
      refine ⟨by rw [hl]; show s.exprs.length + 3 < s.exprs.length + 4; omega, ?_⟩
      exact not_loose_scalar a3 (not_loose_of_kind a2 trivial)
  · intro j hj1 hj2 hlt e he hce
    obtain ⟨i, hi, rfl, hie⟩ := new_mem hn hR hj1 hj2 he
    simp only [List.length_cons, List.length_nil] at hi
    have a2 := at_new hn hR (i := 2) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a2
    match i, hi, hie with
    | 0, _, hie =>
        simp only [List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 1, _, hie =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (rotSideNode_not_discCritical _ _ _ _)
    | 2, _, _ =>
        have hJ := (hlt fm.map (by omega)).1 hfn
        exact nodeDisc_rotMap hH.run.typed hH.run.exprLinear hH.shape a2 hJ
          (hRW s fm p _ hp rfl hfb hon Rf (extends_trans hpush hR) hH)
    | 3, _, hie =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hie
        exact absurd (hie ▸ hce) (by simp [ENode.DiscCritical])

/-- **A step followed by the rotated content set aside grows the record**, when the step grows the record, the form
set aside is a stored form of the record or the form of node `0`, and the node of the rotation is a node of the
program on the listed letters. -/
theorem dGrow_then_wrapFix (hRW : RotReadSpecW Cat dimE wk m leg ops) {r s : Record}
    (g : Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r s) (fm : BVForm)
    (hfm : fm ∈ r.forms ∨ fm = ⟨0, none, none, 0⟩) (hs0 : 0 < s.exprs.length) (n p : ℕ)
    (hp : p < s.program.length) (hon : MagicBlocks.OnWord letters (s.program.word p)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (s.wrapFix ops fm n p) := by
  obtain ⟨wx, wb, ws⟩ := wrapFix_step ops hRW s fm n p hp hon
  have hfb : Banked (fun s b => K.bank s (K.wire b)) r → fm.Banked (fun s b => K.bank s (K.wire b)) := by
    intro hb
    rcases hfm with h | h
    · exact hb fm h
    · rw [h]; exact banked_none _ _ _
  refine ⟨extends_trans g.ext wx, fun hb => wb (g.banked hb) (hfb hb), fun hb Rf hR hH hF => ?_⟩
  obtain ⟨hF', hc⟩ := g.step hb Rf (extends_trans wx hR) hH hF
  have hml : fm.map < s.exprs.length ∧ ¬ Record.Loose Rf fm.map := by
    rcases hfm with h | h
    · exact hF.old g.ext.length_le h
    · rw [h]; exact ⟨hs0, hF.zero⟩
  obtain ⟨hF'', hc'⟩ := ws Rf hR hH hF' hml.1 hml.2 (hfb hb)
  refine ⟨hF'', fun j hj1 hj2 hlt e he hce => ?_⟩
  by_cases hj : j < s.exprs.length
  · exact hc j hj1 hj hlt e he hce
  · exact hc' j (by omega) hj2 hlt e he hce

/-- **The wrapped pass grows the record**, from a record with the invariants between the stages, when the words of
the program after it are on the listed letters. -/
theorem dGrow_wrapPassRec (hRW : RotReadSpecW Cat dimE wk m leg ops) {r : Record} (hS : StageInv K letters r)
    (k fi : ℕ) (hon : Record.WordsOn letters (r.wrapPassRec k fi ops)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (r.wrapPassRec k fi ops) := by
  unfold Record.wrapPassRec
  unfold Record.wrapPassRec at hon
  have hc := contents_lt_of_stageInv hS
  have g₁ := dGrow_relistPlain (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
    (bank := fun s b => K.bank s (K.wire b)) r fi (r.wrapJ fi)
  have hc₁ : ∀ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces, f.2.2 < (r.relistPlain fi (r.wrapJ fi)).exprs.length := by
    intro f hf
    rw [relistPlain_faces] at hf
    rw [relistPlain_exprs, List.length_append]
    rcases List.mem_or_eq_of_mem_set hf with h | h
    · have := hc f h; simp; omega
    · rw [h]; simp [Record.relistFace]
  have h0₁ : 0 < (r.relistPlain fi (r.wrapJ fi)).exprs.length := by rw [relistPlain_exprs]; simp
  have gp := dGrow_passRec (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
    (bank := fun s b => K.bank s (K.wire b)) hc₁ h0₁ k
  have g₂ : Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (r.wrapMid k fi) := g₁.trans gp
  set mo := (r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length with hmo
  have g₃ := g₂.trans (dGrow_pushWords (r.wrapMid k fi) mo)
  obtain ⟨⟨more, hmore⟩, hlt⟩ := frontDual_grow_lt (r.wrapMid k fi).program (r.passWy k).2 (r.wrapXs k fi)
  have e : (r.wrapFd k fi).1 = (r.wrapMid k fi).program ++ more := hmore
  have hprog : ((r.wrapMid k fi).pushWords mo).program = (r.wrapFd k fi).1 := by
    show (r.wrapMid k fi).program ++ mo = (r.wrapFd k fi).1
    rw [hmo, e, List.drop_left]
  have hp : (r.wrapFd k fi).2 < ((r.wrapMid k fi).pushWords mo).program.length := by rw [hprog]; exact hlt
  have hs0 : 0 < ((r.wrapMid k fi).pushWords mo).exprs.length := lt_of_lt_of_le h0₁ gp.ext.length_le
  exact dGrow_then_wrapFix ops hRW g₃ (r.wrapOldForm fi) (wrapOldForm_or r fi) hs0 r.exprs.length _ hp (hon _ hp)

/-- **The face listed from its `j`-th dart, its rotated content with its form, grows the record**, from a record with
the invariants between the stages whose face `fi` is a face, when the words of the program after it are on the listed
letters. -/
theorem dGrow_relistAuto (hRW : RotReadSpecW Cat dimE wk m leg ops) {r : Record} (hS : StageInv K letters r)
    {fi : ℕ} (hfi : fi < r.faces.length) (j : ℕ) (hon : Record.WordsOn letters (r.relistAuto ops fi j)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  unfold Record.relistAuto at hon
  split
  · exact dGrow_relistKeep r fi j
  next hA =>
  rw [if_neg hA] at hon
  unfold Record.relistFix
  unfold Record.relistFix at hon
  have hfront : ∀ it ∈ r.relistFront fi j, it ∈ r.allItems := by
    intro it hit
    unfold Record.relistFront at hit
    obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hit
    exact List.mem_flatMap.mpr ⟨r.faceGet fi, faceGet_mem hfi,
      List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hitl⟩⟩
  have hxs : ∀ x ∈ r.relistXs fi j, x.1 < r.program.length := by
    intro x hx
    simp only [Record.relistXs, wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, ⟨it, hit, rfl⟩, rfl⟩ := hx
    simpa [Record.wlpItemPair] using stage_item_node_lt hS it (hfront it hit)
  have hxne : r.relistXs fi j ≠ [] := by
    simp only [Record.relistXs, wlpDualPairs, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact hA
  obtain ⟨⟨m₁, hm₁⟩, -, hY, -, -⟩ := writePieces_spec hS.backward _ hxne hxs
  set mo := (writePieces r.program (r.relistXs fi j)).1.drop r.program.length with hmo
  have g := (dGrow_relistPlain (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
    (bank := fun s b => K.bank s (K.wire b)) r fi j).trans (dGrow_pushWords _ mo)
  have hprog : ((r.relistPlain fi j).pushWords mo).program = (writePieces r.program (r.relistXs fi j)).1 := by
    show r.program ++ mo = _
    rw [hmo, hm₁, List.drop_left]
  have hp : (writePieces r.program (r.relistXs fi j)).2 < ((r.relistPlain fi j).pushWords mo).program.length := by
    rw [hprog]; exact hY
  have hs0 : 0 < ((r.relistPlain fi j).pushWords mo).exprs.length := by
    show 0 < (r.relistPlain fi j).exprs.length
    rw [relistPlain_exprs]; simp
  exact dGrow_then_wrapFix ops hRW g (r.wrapOldForm fi) (wrapOldForm_or r fi) hs0 r.exprs.length _ hp (hon _ hp)

/-- **A pass at the face of `i` grows the record**, from a record with the invariants between the stages whose disk
face is a face, when the words of the program after it are on the listed letters. -/
theorem dGrow_passAuto (hRW : RotReadSpecW Cat dimE wk m leg ops) {r : Record} (hS : StageInv K letters r) {i : ℕ}
    (hfi : r.diskIdx i < r.faces.length) (k : ℕ) (hon : Record.WordsOn letters (r.passAuto ops k i)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (r.passAuto ops k i) := by
  unfold Record.passAuto
  unfold Record.passAuto at hon
  split
  · have hc := contents_lt_of_stageInv hS
    exact dGrow_passRec hc (lt_of_le_of_lt (Nat.zero_le _) (hc _ (List.getElem_mem hfi))) k
  · next h => rw [if_neg h] at hon; exact dGrow_wrapPassRec ops hRW hS k _ hon

theorem dGrow_wbPassFirst (hRW : RotReadSpecW Cat dimE wk m leg ops) {s : Record} (hS : StageInv K letters s)
    {i : ℕ} (hfi : s.diskIdx i < s.faces.length) (k : ℕ) (hon : Record.WordsOn letters (s.wbPassFirst ops k i)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) s (s.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  unfold Record.wbPassFirst at hon
  split
  · exact Record.DGrow.refl s
  · next h => rw [if_neg h] at hon; exact dGrow_passAuto ops hRW hS hfi k hon

theorem dGrow_wbPassLast (hRW : RotReadSpecW Cat dimE wk m leg ops) {s : Record} (hS : StageInv K letters s)
    {i : ℕ} (hfi : s.diskIdx i < s.faces.length) (k : ℕ) (hon : Record.WordsOn letters (s.wbPassLast ops k i)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) s (s.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  unfold Record.wbPassLast at hon
  split
  · next h =>
    rw [if_pos h] at hon
    split
    · exact Record.DGrow.refl s
    · next h' => rw [if_neg h'] at hon; exact dGrow_relistAuto ops hRW hS hfi _ hon
  · next h => rw [if_neg h] at hon; exact dGrow_passAuto ops hRW hS hfi k hon

/-- **The clearing of the unshaded bigon grows the record**, when the record after the two clearings of vertices and
the record after the first pass keep the invariants between the stages and their disk faces are faces, and the words
of the program after the clearing are on the listed letters. -/
theorem dGrow_wbClearRec (hRW : RotReadSpecW Cat dimE wk m leg ops) {r : Record} {i : ℕ}
    (hS₂ : StageInv K letters ((r.clearVertex i).clearVertex (r.graph.F i)))
    (hfi₂ : ((r.clearVertex i).clearVertex (r.graph.F i)).diskIdx i <
      ((r.clearVertex i).clearVertex (r.graph.F i)).faces.length)
    (hS₃ : StageInv K letters (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i))
    (hfi₃ : (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).diskIdx i <
      (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).faces.length)
    (hon : Record.WordsOn letters (Record.wbClearRec ops r i)) :
    Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r (Record.wbClearRec ops r i) := by
  unfold Record.wbClearRec
  unfold Record.wbClearRec at hon
  have g₂ : Record.DGrow Cat dimE K wk m leg (fun s b => K.bank s (K.wire b)) r
      ((r.clearVertex i).clearVertex (r.graph.F i)) :=
    (dGrow_clearVertex r i).trans (dGrow_clearVertex _ _)
  have gf := dGrow_flipStem (Cat := Cat) (dimE := dimE) (K := K) (wk := wk) (m := m) (leg := leg)
    (bank := fun s b => K.bank s (K.wire b))
    ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).wbPassLast ops
      (r.graph.Linv (r.graph.Linv i)) i) (r.graph.F i)
  have hon₄ := hon.of_extends gf.ext
  have gl := dGrow_wbPassLast ops hRW hS₃ hfi₃ (r.graph.Linv (r.graph.Linv i)) hon₄
  have hon₃ := hon₄.of_extends gl.ext
  have g₃ := g₂.trans (dGrow_wbPassFirst ops hRW hS₂ hfi₂ (r.graph.Linv (r.graph.R i)) hon₃)
  exact (g₃.trans gl).trans gf

end Ops

end SymPlGH.Paper.Section14Composite
