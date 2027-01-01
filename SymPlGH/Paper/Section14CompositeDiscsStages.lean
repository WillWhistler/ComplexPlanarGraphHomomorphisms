module

public import SymPlGH.Paper.Section14CompositeDiscsRun
public import SymPlGH.Paper.Section14CompositeSourcesStages
public import SymPlGH.Paper.Section14RecordProgramOpsM2Tokens

/-!
# The discs along the steps of a move (Section 14.10, Lemma 14.43, the proof)

A move is a sequence of steps on records with stored forms. Read in a final record `Rf`, a step **grows** a record
(`Record.DGrow`) when it extends it, keeps the stored forms banked, and, whenever the maps of the stored forms are
earlier nodes that are not loose (`DF`), so are the maps of the forms after the step, and the new critical nodes are
checked (`DCrit`). Steps that grow compose (`Record.DGrow.trans`). A node is not loose when it is a map applied to a
node, a composite, a rotation, the map of a rotation, a cup, a local tensor or the map of a detached tree, or a placed
cup, a closing or a fixed scalar of a node that is not loose (`not_loose_of_kind`, `not_loose_scalar` and the like).
A cup placed in the content of a face and the steps that keep the expressions grow the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

/-! ## Nodes that are not loose -/

/-- The kinds of nodes that are never loose. -/
def ENode.Firm : ENode → Prop
  | .apply _ _ => True
  | .mcomp _ _ => True
  | .rotate _ _ => True
  | .rotMap _ _ _ _ => True
  | .cup _ => True
  | .fixed _ _ _ => True
  | .fixedMap _ _ _ => True
  | .detached _ _ => True
  | _ => False

theorem not_loose_of_kind {R : Record} {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e) (hf : ENode.Firm e) :
    ¬ Record.Loose R j := by
  cases e <;> simp only [ENode.Firm] at hf <;> (intro hl; cases hl <;> simp_all)

theorem not_loose_scalar {R : Record} {j c a : ℕ} (he : R.exprs[j]? = some (.scalar c a)) (ha : ¬ Record.Loose R a) :
    ¬ Record.Loose R j := by
  intro hl
  cases hl with
  | scalar e h => rw [he] at e; cases e; exact ha h
  | _ => simp_all

theorem not_loose_placeCup {R : Record} {j p a i : ℕ} (he : R.exprs[j]? = some (.placeCup p a i))
    (ha : ¬ Record.Loose R a) : ¬ Record.Loose R j := by
  intro hl
  cases hl with
  | placeCup e h => rw [he] at e; cases e; exact ha h
  | _ => simp_all

theorem not_loose_close {R : Record} {j a i p : ℕ} (he : R.exprs[j]? = some (.close a i p))
    (ha : ¬ Record.Loose R a) : ¬ Record.Loose R j := by
  intro hl
  cases hl with
  | close e h => rw [he] at e; cases e; exact ha h
  | _ => simp_all

theorem not_loose_juxt {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.juxt a b))
    (ha : ¬ Record.Loose R a) (hb : ¬ Record.Loose R b) : ¬ Record.Loose R j := by
  intro hl
  cases hl with
  | juxtLeft e h => rw [he] at e; cases e; exact ha h
  | juxtRight e h => rw [he] at e; cases e; exact hb h
  | _ => simp_all

theorem not_loose_mtensor {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.mtensor a b))
    (ha : ¬ Record.Loose R a) (hb : ¬ Record.Loose R b) : ¬ Record.Loose R j := by
  intro hl
  cases hl with
  | left e h => rw [he] at e; cases e; exact ha h
  | right e h => rw [he] at e; cases e; exact hb h
  | _ => simp_all

/-- **A node of a record that is loose in an extension is loose in the record**, when the nodes of the record refer
to earlier nodes. -/
theorem Record.Loose.of_extend {r R : Record} (hB : r.ExprsBackward) (h : r.Extends R) {j : ℕ}
    (hl : Record.Loose R j) : j < r.exprs.length → Record.Loose r j := by
  have get : ∀ {i : ℕ} {e : ENode}, i < r.exprs.length → R.exprs[i]? = some e → r.exprs[i]? = some e :=
    fun hi he => by rw [← extends_getElem? h hi]; exact he
  have below : ∀ {i : ℕ} {e : ENode} (hi : i < r.exprs.length), r.exprs[i]? = some e → ∀ c ∈ e.refs, c < i :=
    fun hi he c hc => hB _ hi c (by rw [getElem_of_getElem?_some he]; exact hc)
  induction hl with
  | transport e => intro hj; exact .transport (get hj e)
  | ident e => intro hj; exact .ident (get hj e)
  | @left j a b e _ ih =>
      intro hj; have e' := get hj e
      exact .left e' (ih (by have := below hj e' a (by simp [ENode.refs]); omega))
  | @right j a b e _ ih =>
      intro hj; have e' := get hj e
      exact .right e' (ih (by have := below hj e' b (by simp [ENode.refs]); omega))
  | @juxtLeft j a b e _ ih =>
      intro hj; have e' := get hj e
      exact .juxtLeft e' (ih (by have := below hj e' a (by simp [ENode.refs]); omega))
  | @juxtRight j a b e _ ih =>
      intro hj; have e' := get hj e
      exact .juxtRight e' (ih (by have := below hj e' b (by simp [ENode.refs]); omega))
  | @placeCup j p a i e _ ih =>
      intro hj; have e' := get hj e
      exact .placeCup e' (ih (by have := below hj e' a (by simp [ENode.refs]); omega))
  | @close j a i p e _ ih =>
      intro hj; have e' := get hj e
      exact .close e' (ih (by have := below hj e' a (by simp [ENode.refs]); omega))
  | @scalar j c a e _ ih =>
      intro hj; have e' := get hj e
      exact .scalar e' (ih (by have := below hj e' a (by simp [ENode.refs]); omega))
  | @bend j a k e _ ih =>
      intro hj; have e' := get hj e
      exact .bend e' (ih (by have := below hj e' a (by simp [ENode.refs]); omega))

/-- **The contents of the faces of a record of the run are not loose** in every extension without bent nodes. -/
theorem content_not_loose {K : RecordKit} {r R : Record} (hI : RunInv K r) (h : r.Extends R)
    (hnb : ∀ a k, ENode.bend a k ∉ R.exprs) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ¬ Record.Loose R f.2.2 := by
  obtain ⟨its, hl, -⟩ := hI.contentItems f hf
  have hj : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  have hnb' : ∀ a k, ENode.bend a k ∉ r.exprs := fun a k hm => hnb a k (by
    obtain ⟨new, hn⟩ := h.exprs; rw [hn]; exact List.mem_append_left _ hm)
  exact fun hlR => Record.not_loose_of_src_nil hnb' hl (hlR.of_extend hI.exprBackward h hj)

/-! ## Steps that grow a record -/

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit) (wk : ℕ → Word) (m : ℕ)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (bank : Bool → ℕ → Prop)

/-- **The maps of the stored forms of `s` are earlier nodes that are not loose, and so are the contents of its faces
and its first node**, read in `Rf`. -/
structure DF (Rf s : Record) : Prop where
  maps : ∀ fm ∈ s.forms, fm.map < s.exprs.length ∧ ¬ Record.Loose Rf fm.map
  faces : ∀ f ∈ s.faces, ¬ Record.Loose Rf f.2.2
  zero : ¬ Record.Loose Rf 0

/-- **The new critical nodes of a step are checked**, read in `Rf`. -/
def DCrit (Rf s s' : Record) : Prop :=
  ∀ j, s.exprs.length ≤ j → j < s'.exprs.length → (∀ i, i < j → Record.NodeDisc Cat leg K Rf i) →
    ∀ e, Rf.exprs[j]? = some e → ENode.DiscCritical e → Record.NodeDisc Cat leg K Rf j

/-- **The stored forms of a record are banked.** -/
def Banked (s : Record) : Prop := ∀ fm ∈ s.forms, fm.Banked bank

/-- **A step grows a record**, read in every final record. -/
structure Record.DGrow (s s' : Record) : Prop where
  ext : s.Extends s'
  banked : Banked bank s → Banked bank s'
  step : Banked bank s → ∀ Rf, s'.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf s →
    DF Rf s' ∧ DCrit Cat K leg Rf s s'

variable {Cat dimE K wk m leg bank}

theorem Record.DGrow.refl (s : Record) : Record.DGrow Cat dimE K wk m leg bank s s :=
  ⟨extends_refl s, id, fun _ _ _ _ h => ⟨h, fun _ h1 h2 => absurd h2 (by omega)⟩⟩

theorem Record.DGrow.trans {s s' s'' : Record} (h : Record.DGrow Cat dimE K wk m leg bank s s')
    (h' : Record.DGrow Cat dimE K wk m leg bank s' s'') : Record.DGrow Cat dimE K wk m leg bank s s'' := by
  refine ⟨extends_trans h.ext h'.ext, fun hb => h'.banked (h.banked hb), fun hb Rf hR hH hF => ?_⟩
  have hR' := extends_trans h'.ext hR
  obtain ⟨hF', hc⟩ := h.step hb Rf hR' hH hF
  obtain ⟨hF'', hc'⟩ := h'.step (h.banked hb) Rf hR hH hF'
  refine ⟨hF'', fun j hj1 hj2 hlt e he hce => ?_⟩
  by_cases hj : j < s'.exprs.length
  · exact hc j hj1 hj hlt e he hce
  · exact hc' j (by omega) hj2 hlt e he hce

theorem Record.DGrow.of_eq {s s' s'' : Record} (h : Record.DGrow Cat dimE K wk m leg bank s s') (e : s'' = s') :
    Record.DGrow Cat dimE K wk m leg bank s s'' := by
  subst e; exact h

/-- A step that keeps the expressions and the forms, keeps or drops faces, and extends the program. -/
theorem dGrow_of_same {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more) (he : s'.exprs = s.exprs)
    (hf : s'.forms = s.forms) (hfa : ∀ f ∈ s'.faces, f ∈ s.faces) : Record.DGrow Cat dimE K wk m leg bank s s' := by
  refine ⟨⟨hp, ⟨[], by simp [he]⟩⟩, fun hb fm hfm => hb fm (by rw [← hf]; exact hfm),
    fun _ Rf _ _ hF => ⟨⟨fun fm hfm => ?_, fun f hf' => hF.faces f (hfa f hf'), hF.zero⟩, ?_⟩⟩
  · rw [hf] at hfm; rw [he]; exact hF.maps fm hfm
  · intro j h1 h2; rw [he] at h2; omega

/-- **The content of a face is not loose**: a content of a face, or the first node. -/
theorem DF.content {Rf s : Record} (hF : DF Rf s) (fi : ℕ) : ¬ Record.Loose Rf (s.contentOf fi) := by
  unfold Record.contentOf
  by_cases h : fi < s.faces.length
  · rw [List.getD_eq_getElem _ _ h]; exact hF.faces _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hF.zero

/-- The faces after a content is set: the old faces and the face with the new content. -/
theorem faces_setContent {s : Record} {fi c : ℕ} {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ (s.setContent fi c).faces) : f ∈ s.faces ∨ f.2.2 = c := by
  rcases mem_modify_or _ s.faces fi f hf with h | ⟨y, -, rfl⟩
  · exact Or.inl h
  · exact Or.inr rfl

/-- No critical new node. -/
theorem dCrit_of_none {Rf s s' : Record} {L : List ENode} (hn : s'.exprs = s.exprs ++ L) (h : s'.Extends Rf)
    (hc : ∀ e ∈ L, ¬ ENode.DiscCritical e) : DCrit Cat K leg Rf s s' := by
  intro j h1 h2 _ e he hce
  obtain ⟨i, hi, -, rfl⟩ := new_mem hn h h1 h2 he
  exact absurd hce (hc _ (List.getElem_mem hi))

theorem dGrow_pushWord (s : Record) (n : WordNode ℕ ℕ) : Record.DGrow Cat dimE K wk m leg bank s (s.pushWord n) :=
  dGrow_of_same ⟨[n], rfl⟩ rfl rfl (fun _ h => h)

/-- **Setting the content of a face grows the record** when the new content is not loose. -/
theorem dGrow_setContent (s : Record) (fi c : ℕ)
    (hc : ∀ Rf, s.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf s → ¬ Record.Loose Rf c) :
    Record.DGrow Cat dimE K wk m leg bank s (s.setContent fi c) := by
  refine ⟨⟨⟨[], by simp [Record.setContent]⟩, ⟨[], by simp [Record.setContent]⟩⟩, fun hb => hb,
    fun _ Rf hR hH hF => ⟨⟨fun fm hfm => hF.maps fm hfm, fun f hf => ?_, hF.zero⟩, ?_⟩⟩
  · rcases faces_setContent hf with h | h
    · exact hF.faces f h
    · rw [h]; exact hc Rf (extends_trans ⟨⟨[], by simp [Record.setContent]⟩, ⟨[], by simp [Record.setContent]⟩⟩ hR) hH hF
  · intro j h1 h2; simp [Record.setContent] at h2; omega

theorem dGrow_dropFace (s : Record) (fi : ℕ) : Record.DGrow Cat dimE K wk m leg bank s (s.dropFace fi) :=
  dGrow_of_same ⟨[], by simp [Record.dropFace]⟩ rfl rfl (fun _ h => List.mem_of_mem_eraseIdx h)

/-- An old map that is not loose stays an earlier node of a longer record. -/
theorem DF.old {Rf s s' : Record} (hF : DF Rf s) (hl : s.exprs.length ≤ s'.exprs.length) {fm : BVForm}
    (hfm : fm ∈ s.forms) : fm.map < s'.exprs.length ∧ ¬ Record.Loose Rf fm.map :=
  ⟨by have := (hF.maps fm hfm).1; omega, (hF.maps fm hfm).2⟩

/-! ## A cup placed in a content -/

/-- **A cup placed in the content of a face grows the record.** -/
theorem dGrow_cupFace (s : Record) (Pc fi pos : ℕ) : Record.DGrow Cat dimE K wk m leg bank s (s.cupFace Pc fi pos) := by
  unfold Record.cupFace
  split
  · exact Record.DGrow.refl s
  next fm hfo =>
  set s' := ((s.pushExprs [.placeCup Pc fm.map pos, .placeCup Pc fm.node pos]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ with hs'
  have hn : s'.exprs = s.exprs ++ [.placeCup Pc fm.map pos, .placeCup Pc fm.node pos] := by
    simp [hs', Record.setForm, Record.setContent, Record.pushExprs_exprs]
  have hl : s.exprs.length + 2 = s'.exprs.length := by rw [hn]; simp
  obtain ⟨hfm, hnode⟩ := Record.formOfNode_mem_node hfo
  refine ⟨⟨⟨[], by simp [hs', Record.setForm, Record.setContent, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, ?_,
    fun _ Rf hR _ hF => ⟨⟨?_, ?_, hF.zero⟩, dCrit_of_none hn hR (fun e he => ?_)⟩⟩
  · intro hb g hg
    simp only [hs', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · exact hb fm hfm
    · exact hb h hh
  · intro g hg
    simp only [hs', Record.setForm, Record.setContent, Record.pushExprs_forms, List.mem_map] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    split_ifs
    · have a0 := at_new hn hR (i := 0) (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at a0
      exact ⟨by rw [← hl]; show s.exprs.length < s.exprs.length + 2; omega,
        not_loose_placeCup a0 (hF.maps fm hfm).2⟩
    · exact hF.old (by rw [← hl]; omega) hh
  · intro f hf
    have hf' : f ∈ ((s.pushExprs [.placeCup Pc fm.map pos, .placeCup Pc fm.node pos]).setContent fi
        (s.exprs.length + 1)).faces := hf
    rcases faces_setContent hf' with h | h
    · rw [Record.pushExprs_faces] at h; exact hF.faces f h
    · have a1 := at_new hn hR (i := 1) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a1
      rw [h]
      refine not_loose_placeCup a1 ?_
      rw [hnode]; exact hF.content fi
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

theorem dGrow_cupsAt (Pc fi : ℕ) : ∀ (ps : List ℕ) (s : Record),
    Record.DGrow Cat dimE K wk m leg bank s (Record.cupsAt Pc fi ps s)
  | [], s => Record.DGrow.refl s
  | pos :: ps, s => (dGrow_cupFace s Pc fi pos).trans (dGrow_cupsAt Pc fi ps _)

/-! ## From the steps to the move -/

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A move checks the discs** when its result has the expressions, the program and the forms of a record that
grows from the record. -/
theorem moveSpecDisc_of_dGrow {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
      op r d = some r' → Holds D K Kt letters decs PM x r' → ∃ s', Record.DGrow Cat dimE K wk m leg bank r s' ∧
        r'.exprs = s'.exprs ∧ r'.program = s'.program ∧ r'.forms = s'.forms) :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind op := by
  intro x r r' d hH hA hF hop hH'
  obtain ⟨s', hG, he, hp, hf⟩ := h x r r' d hH hA hop hH'
  have hb : Banked bank r := fun fm hfm => (hF.1 fm hfm).1
  have hFS := hH.2.2.2.2.2.2.2.2.2
  obtain ⟨nm, Dt, _, _, st, -, -, -, -, hFs, -⟩ := hFS
  have e' : ∀ Rf, r'.Extends Rf → s'.Extends Rf := fun Rf hR =>
    ⟨by obtain ⟨m', hm'⟩ := hR.program; exact ⟨m', by rw [hm', hp]⟩,
      by obtain ⟨n', hn'⟩ := hR.exprs; exact ⟨n', by rw [hn', he]⟩⟩
  have hext : r.Extends r' := ⟨by obtain ⟨m', hm'⟩ := hG.ext.program; exact ⟨m', by rw [hp, hm']⟩,
    by obtain ⟨n', hn'⟩ := hG.ext.exprs; exact ⟨n', by rw [he, hn']⟩⟩
  have hDF : ∀ Rf, r'.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf r := fun Rf hR hDH =>
    ⟨fun g hg => ⟨(hFs.1 g hg).2.1, (hF.1 g hg).2 Rf (extends_trans hext hR) hDH⟩,
      fun f hf => content_not_loose hH.1 (extends_trans hext hR) hDH.shape.noBend hf,
      hF.2 Rf (extends_trans hext hR) hDH⟩
  refine ⟨hext, ⟨fun fm hfm => ⟨hG.banked hb fm (hf ▸ hfm), fun R hR hDH => ?_⟩,
    fun R hR hDH => hF.2 R (extends_trans hext hR) hDH⟩, ?_⟩
  · exact ((hG.step hb R (e' R hR) hDH (hDF R hR hDH)).1.maps fm (hf ▸ hfm)).2
  · intro Rf hR hDH j hj1 hj2 hlt e hej hce
    exact (hG.step hb Rf (e' Rf hR) hDH (hDF Rf hR hDH)).2 j hj1 (by rw [← he]; exact hj2) hlt e hej hce

/-- **A move whose result grows the record checks the discs.** -/
theorem moveSpecDisc_of_dGrow' {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
      op r d = some r' → Holds D K Kt letters decs PM x r' → Record.DGrow Cat dimE K wk m leg bank r r') :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind op :=
  moveSpecDisc_of_dGrow D fun x r r' d hH hA hop hH' => ⟨r', h x r r' d hH hA hop hH', rfl, rfl, rfl⟩

end SymPlGH.Paper.Section14Composite
