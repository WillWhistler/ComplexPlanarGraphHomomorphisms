module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTypedLayout
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTurns
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit
public import SymPlGH.Even.Direct.DecoProgramDepth

/-!
# The typed data of the turn slots at an ordinary word node (Section 14.10, Lemma 14.47; Lemma 14.37)

At a word node of the evaluation expression related to a word node of `D⁺` (same word node, the label of the leaf of
its own the public label relabelled), the oracle table of the evaluation expression has the shape of the oracle table
of `D⁺` with references to related nodes (`privTurnAt_shapeT`): the leaf of its own of the node, a letter node whose
letter is the public letter and whose label is the public label relabelled, or the node of its port, among the first
nodes of the decorated programs, where the private program is the public one relabelled node by node. So the typed
decorated words of the related references are the public typed words relabelled letter by letter, decorations
included (`TypedCorr`).

Terms of the same shape, with related references, have related data of their selected letters, datum by datum
(`forall₂_selDataL_shape`), read at the same lifts, as soon as the relation holds between every reference datum of the
public term and the relabelled datum under the related member, and between every explicit datum and itself. Hence the
data of the turn slots of the two word nodes are related (`nodeData_rel_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-! ## Terms of the same shape under renamed members -/

theorem selShape_map {Rj : ℕ → ℕ → ℕ → ℕ → Prop} (f f' : ℕ → ℕ) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ →
      SelShape (fun j' m' j m => ∃ a b, Rj j' a j b ∧ m' = f' a ∧ m = f b) (σ'.map f') (σ.map f)
  | _, _, .lit s => .lit s
  | _, _, .ref b hr => .ref b ⟨_, _, hr, rfl, rfl⟩
  | _, _, .cat hx hy => .cat (selShape_map f f' hx) (selShape_map f f' hy)

theorem selShape_mono {Rj Rj' : ℕ → ℕ → ℕ → ℕ → Prop} (h : ∀ j' m' j m, Rj j' m' j m → Rj' j' m' j m) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → SelShape Rj' σ' σ
  | _, _, .lit s => .lit s
  | _, _, .ref b hr => .ref b (h _ _ _ _ hr)
  | _, _, .cat hx hy => .cat (selShape_mono h hx) (selShape_mono h hy)

/-! ## The data of terms of the same shape -/

section Data

variable {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (lo lo' : Letter → Fin R₀.letters) (tl tl' : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P P' : DecoProgram)

theorem length_decoSelLetters_shape {Rj : ℕ → ℕ → ℕ → ℕ → Prop}
    (hlen : ∀ j' m' j m b, Rj j' m' j m → (decoWordAt P' j' b).length = (decoWordAt P j b).length) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ →
      (decoSelLetters lo' P' σ').length = (decoSelLetters lo P σ).length
  | _, _, .lit s => rfl
  | _, _, .ref b hr => by simp only [decoSelLetters, List.length_map]; exact hlen _ _ _ _ b hr
  | _, _, .cat hx hy => by
      simp only [decoSelLetters, List.length_append, length_decoSelLetters_shape hlen hx,
        length_decoSelLetters_shape hlen hy]

/-- **Terms of the same shape have related data of their selected letters**, read at the same lifts, when the
references related by `Rj` have ports of the same length and related data, and every explicit datum is related to
itself. -/
theorem forall₂_selDataL_shape {Rj : ℕ → ℕ → ℕ → ℕ → Prop} (Rel : SlotDatum RT → SlotDatum RT → Prop)
    (hlen : ∀ j' m' j m b, Rj j' m' j m → (decoWordAt P' j' b).length = (decoWordAt P j b).length)
    (href : ∀ j' m' j m b (l : H), Rj j' m' j m →
      List.Forall₂ Rel ((typedDecoPortWord T lo tl P j b l).map fun t => Sum.inl (m, t))
        ((typedDecoPortWord T lo' tl' P' j' b l).map fun t => Sum.inl (m', t)))
    (hlit : ∀ x, Rel (Sum.inr x) (Sum.inr x)) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → ∀ ls : List H,
      List.Forall₂ Rel (selDataL T lo tl hreaders₀ P σ ls) (selDataL T lo' tl' hreaders₀ P' σ' ls)
  | _, _, .lit s, ls => by
      simp only [selDataL]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ => hlit x
  | _, _, .ref b hr, ls => by
      simp only [selDataL]
      exact href _ _ _ _ b _ hr
  | _, _, .cat hx hy, ls => by
      simp only [selDataL]
      refine List.rel_append (forall₂_selDataL_shape Rel hlen href hlit hx ls) ?_
      rw [length_decoSelLetters_shape lo lo' P P' hlen hx]
      exact forall₂_selDataL_shape Rel hlen href hlit hy _

/-- **Related references have related data** when the relation holds between every datum and its relabelled datum
under the two members. -/
theorem forall₂_portData_corr (Rel : SlotDatum RT → SlotDatum RT → Prop) (fl : ℕ × ℕ → ℕ × ℕ) {j j' m m' : ℕ}
    (hc : TypedCorr T lo tl fl P' P j' j) (b : Bool) (l : H)
    (hR : ∀ t ∈ typedDecoPortWord T lo tl P j b l, Rel (Sum.inl (m, t)) (Sum.inl (m', relabelLetterD fl t))) :
    List.Forall₂ Rel ((typedDecoPortWord T lo tl P j b l).map fun t => Sum.inl (m, t))
      ((typedDecoPortWord T lo tl P' j' b l).map fun t => Sum.inl (m', t)) := by
  rw [hc.portWord b l, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun t ht => hR t ht

end Data

/-! ## The typed shape at an ordinary word node -/

section Shape

variable {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)

/-- **The node of the leaf of its own of a word node**, in a decorated program followed by any nodes. -/
theorem node_extra_at (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (Q : DecoProgram) {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) :
    (Pd ++ wordExtras ws lab c ++ Q).node (Pd.length + e.1) = .letter (wordExtraLetter ws e.2.2, lab e) := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  have hlen : (wordExtras ws lab c).length = (wordNodesFrom c 0 0).length := by simp [wordExtras]
  rw [DecoProgram.node_append _ _ (by rw [List.length_append, hlen]; omega)]
  unfold DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show Pd.length + e.1 - Pd.length = e.1 by omega]
  unfold wordExtras
  rw [List.getElem?_map, List.getElem?_eq_getElem hl, hg]
  rfl

/-- **The first nodes of the two decorated programs followed by the leaves and any nodes**, when the first nodes of
`Pd'` are those of `Pd` relabelled. -/
theorem node_relabel_prefix_extras (ws more : WordProgram) (Pd Pd' : DecoProgram) (hPd : Pd.length = ws.length)
    (hPd' : Pd'.length = (ws ++ more).length) (fl : ℕ × ℕ → ℕ × ℕ)
    (hnode : ∀ j < ws.length, Pd'.node j = relabelDeco fl (Pd.node j)) (lab lab' : NodeLab R₀)
    (c c' : CExpr R₀.signature) (Q Q' : DecoProgram) :
    ∀ j < ws.length, (Pd' ++ wordExtras (ws ++ more) lab' c' ++ Q').node j =
      relabelDeco fl ((Pd ++ wordExtras ws lab c ++ Q).node j) := by
  intro j hj
  have h1 : j < Pd'.length := by rw [hPd']; simp; omega
  rw [DecoProgram.node_append _ _ (by simp; omega), DecoProgram.node_append _ _ h1,
    DecoProgram.node_append _ _ (by simp; omega), DecoProgram.node_append _ _ (by omega), hnode j hj]

/-- **The oracle table of the evaluation expression at an ordinary word node has the typed shape of the oracle table
of `D⁺`**: its references are related to those of the public table (`TypedCorr`) under the members of the two
offsets, when the first nodes of the private decorated program are those of the public one relabelled, the ports of
the node are in `ws`, every table of the node is a transport, and no cap of the node is on a rail word. -/
theorem privTurnAt_shapeT (ws more : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool)
    (cb : ℕ → ℕ) (Pd Pd' : DecoProgram) (hPd : Pd.length = ws.length)
    (hPd' : Pd'.length = (ws ++ more).length) (fl : ℕ × ℕ → ℕ × ℕ)
    (hnode : ∀ j < ws.length, Pd'.node j = relabelDeco fl (Pd.node j))
    (lab lab' : NodeLab R₀) (c c' : CExpr R₀.signature) (Q Q' : DecoProgram) {e e' : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) (he' : e' ∈ wordNodesFrom c' 0 0) (hN : e'.2.2 = e.2.2)
    (hlab : lab' e' = fl (lab e))
    (hports : (∀ q, e.2.2 = .cup q → q.1 < ws.length) ∧ (∀ q, e.2.2 = .cap q → q.1 < ws.length) ∧
      ∀ l s t, e.2.2 = .table l s t → t.1 < ws.length)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = trL)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (ws ++ more) q) = false) :
    SelShape (fun j' m' j m => TypedCorr T lo tl fl (Pd' ++ wordExtras (ws ++ more) lab' c' ++ Q')
        (Pd ++ wordExtras ws lab c ++ Q) j' j ∧ (j < ws.length ∨ j = Pd.length + e.1) ∧ m' = e'.1 ∧ m = e.1)
      (privTurnAt (ws ++ more) rail trL slL dlL cb Pd'.length e'.1 e'.2.2)
      (wordTurnAt ws trL Pd.length e.1 e.2.2) := by
  have hleaf : TypedCorr T lo tl fl (Pd' ++ wordExtras (ws ++ more) lab' c' ++ Q') (Pd ++ wordExtras ws lab c ++ Q)
      (Pd'.length + e'.1) (Pd.length + e.1) := by
    refine typedCorr_of_letter T lo tl fl (node_extra_at Pd ws lab c Q he) ?_
    rw [node_extra_at Pd' (ws ++ more) lab' c' Q' he', hN, wordExtraLetter_append ws more hports, hlab]
  have hport : ∀ n, n < ws.length → TypedCorr T lo tl fl (Pd' ++ wordExtras (ws ++ more) lab' c' ++ Q')
      (Pd ++ wordExtras ws lab c ++ Q) n n := fun n hn =>
    typedCorr_of_prefix T lo tl fl _ _ ws.length
      (node_relabel_prefix_extras ws more Pd Pd' hPd hPd' fl hnode lab lab' c c' Q Q') hn
  have hseg : ∀ q : ℕ × Bool, q.1 < ws.length →
      TypedCorr T lo tl fl (Pd' ++ wordExtras (ws ++ more) lab' c' ++ Q') (Pd ++ wordExtras ws lab c ++ Q)
        (segNode (ws ++ more) Pd'.length e'.1 q) (segNode ws Pd.length e.1 q) ∧
        (segNode ws Pd.length e.1 q < ws.length ∨ segNode ws Pd.length e.1 q = Pd.length + e.1) := by
    intro q hq
    rcases segNode_append ws more Pd.length Pd'.length e.1 e'.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hleaf, Or.inr rfl⟩
    · rw [h1, h2]; exact ⟨hport q.1 hq, Or.inl hq⟩
  rw [hN]
  obtain ⟨h1, h2, -⟩ := hports
  cases hc : e.2.2 with
  | cup q =>
      have hq := h1 q hc
      simp only [privTurnAt, wordTurnAt, cupSegs, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
      exact selShape_catAll (.cons (.ref _ ⟨(hseg q hq).1, (hseg q hq).2, rfl, rfl⟩)
        (.cons (.ref _ ⟨(hseg q hq).1, (hseg q hq).2, rfl, rfl⟩) .nil))
  | cap q =>
      have hq := h2 q hc
      simp only [privTurnAt, hrail q hc, Bool.false_eq_true, ↓reduceIte, wordTurnAt, cupSegs, List.map_cons,
        List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      exact selShape_catAll (.cons (.ref _ ⟨(hseg q hq).1, (hseg q hq).2, rfl, rfl⟩)
        (.cons (.ref _ ⟨(hseg q hq).1, (hseg q hq).2, rfl, rfl⟩) .nil))
  | table l s t =>
      have hl := hT l s t hc
      subst hl
      simp only [privTurnAt, wordTurnAt, ↓reduceIte]
      exact .ref true ⟨hleaf, Or.inr rfl, rfl, rfl⟩
  | occ _ => exact .lit []
  | read _ => exact .lit []
  | select _ => exact .lit []
  | identity _ => exact .lit []
  | comp _ _ => exact .lit []
  | tensor _ _ => exact .lit []

/-- **The data of the turn slots of an ordinary word node of the evaluation expression are related to those of the
word node of `D⁺`**, datum by datum, under renamed members and at the same lifts, when the relation holds between every
reference datum of the public node under its member and the relabelled datum under the private member, and between
every explicit datum and itself. -/
theorem nodeData_rel_shape (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (ws more : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool)
    (cb : ℕ → ℕ) (Pd Pd' : DecoProgram) (hPd : Pd.length = ws.length)
    (hPd' : Pd'.length = (ws ++ more).length) (fl : ℕ × ℕ → ℕ × ℕ)
    (hnode : ∀ j < ws.length, Pd'.node j = relabelDeco fl (Pd.node j))
    (lab lab' : NodeLab R₀) (c c' : CExpr R₀.signature) (Q Q' : DecoProgram) {e e' : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) (he' : e' ∈ wordNodesFrom c' 0 0) (hN : e'.2.2 = e.2.2)
    (hlab : lab' e' = fl (lab e))
    (hports : (∀ q, e.2.2 = .cup q → q.1 < ws.length) ∧ (∀ q, e.2.2 = .cap q → q.1 < ws.length) ∧
      ∀ l s t, e.2.2 = .table l s t → t.1 < ws.length)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = trL)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (ws ++ more) q) = false)
    (f f' : ℕ → ℕ) (lifts lifts' : List (List H)) (hlifts : lifts'.getD e'.1 [] = lifts.getD e.1 [])
    (Rel : SlotDatum RT → SlotDatum RT → Prop)
    (hR : ∀ (j : ℕ) (b : Bool) (l : H) (t : DecoLetter), (j < ws.length ∨ j = Pd.length + e.1) →
      t ∈ typedDecoPortWord T lo tl (Pd ++ wordExtras ws lab c ++ Q) j b l →
      Rel (Sum.inl (f e.1, t)) (Sum.inl (f' e'.1, relabelLetterD fl t)))
    (hlit : ∀ x, Rel (Sum.inr x) (Sum.inr x)) :
    List.Forall₂ Rel
      (nodeData T lo tl hreaders₀ (renameMembers f (wordTurns ws trL Pd.length c)) lifts
        (Pd ++ wordExtras ws lab c ++ Q) e)
      (nodeData T lo tl hreaders₀ (renameMembers f' (privTurns (ws ++ more) rail trL slL dlL cb Pd'.length c')) lifts'
        (Pd' ++ wordExtras (ws ++ more) lab' c' ++ Q') e') := by
  have H0 := selShape_map f f' (privTurnAt_shapeT T lo tl ws more rail trL slL dlL cb Pd Pd' hPd hPd' fl hnode
    lab lab' c c' Q Q' he he' hN hlab hports hT hrail)
  unfold nodeData
  rw [lookup_renameMembers, lookup_renameMembers, lookup_wordTurns ws trL Pd.length c he,
    lookup_privTurns (ws ++ more) rail trL slL dlL cb Pd'.length c' he', Option.map_some, Option.map_some,
    Option.getD_some, Option.getD_some, hlifts]
  refine forall₂_selDataL_shape T lo lo tl tl hreaders₀ _ _ Rel ?_ ?_ hlit H0 _
  · rintro j' m' j m b ⟨a, a', ⟨hc, -, -, -⟩, -, -⟩
    rw [hc.decoWordAt b, List.length_map]
  · rintro j' m' j m b l ⟨a, a', ⟨hc, hj, ha, ha'⟩, hm', hm⟩
    subst hm' hm ha ha'
    exact forall₂_portData_corr T lo tl _ _ Rel fl hc b l fun t ht => hR j b l t hj ht

end Shape

end SymPlGH.Paper.Section14Record
