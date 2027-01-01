module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeContent
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvProgram

/-!
# The unshaded bigon on records: one rotation of a content by the letters of items (Theorem 14.10)

The content of a face rotated by the letters of a list of items in one rotation (`Record.rotBy`, proof of
Lemma 14.23, `Boxes`): the string of the items is written to the program, dual and backwards (`pushAll`), and the
content is rotated across that node (`Record.rotFace`). The new content has a sound form with bank wires, its value is
the old one rotated by the letters of the items, the earlier nodes keep their values, at most five expression nodes and
two program nodes for each item are written, and the strings of the program stay nonempty words of the listed
letters.

* `itemsString_itemPair`: the string of the items of a reading is the string of their pairs `Record.itemPair`.
* `Record.rotBy_spec`: the rotation with its form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Strings of items -/

/-- **The string of the pair of an item is the string the item reads.** -/
theorem crossWord_itemPair (r : Record) (it : RItem) :
    crossWord r.program (r.itemPair it).1 (r.itemPair it).2 = r.itemWord it := by
  rcases it with ⟨κ, side, p⟩
  rcases side with _ | _ | _
  · simp [Record.itemPair, Record.itemWord, crossWord]
  · simp only [Record.itemPair, Record.itemWord, Record.itemInv]
    exact crossWord_not' _ _ _
  · rfl

/-- **The string of the pairs of the items of a reading** is the string of the reading. -/
theorem itemsString_itemPair (r : Record) (l : List RItem) :
    itemsString r.program (l.map r.itemPair) = l.flatMap r.itemWord := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [List.map_cons, List.flatMap_cons, itemsString] at ih ⊢
    rw [ih, crossWord_itemPair]

theorem itemsString_append_mg (ws : WordProgram) (l₁ l₂ : List (ℕ × Bool)) :
    itemsString ws (l₁ ++ l₂) = itemsString ws l₁ ++ itemsString ws l₂ := by
  simp [itemsString, List.flatMap_append]

/-- **The string of the turned items read backwards is the dual of the string.** -/
theorem itemsString_dualPairs_mg (ws : WordProgram) (l : List (ℕ × Bool)) :
    itemsString ws (Record.dualPairs l) = WordNode.dualWord (itemsString ws l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : Record.dualPairs (x :: l) = Record.dualPairs l ++ [(x.1, !x.2)] := by simp [Record.dualPairs]
    rw [e, itemsString_append_mg, ih]
    simp only [itemsString, List.flatMap_cons, List.flatMap_nil, List.append_nil, WordNode.dualWord_append]
    rw [crossWord_not']

theorem mem_dualPairs {l : List (ℕ × Bool)} {x : ℕ × Bool} (h : x ∈ Record.dualPairs l) : ∃ y ∈ l, y.1 = x.1 := by
  simp only [Record.dualPairs, List.mem_map, List.mem_reverse] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

/-- The string of items read on a longer program. -/
theorem itemsString_append_prog (ws more : WordProgram) (l : List (ℕ × Bool)) (h : ∀ x ∈ l, x.1 < ws.length) :
    itemsString (ws ++ more) l = itemsString ws l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [itemsString, List.flatMap_cons] at ih ⊢
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [crossWord]
    rw [WordProgram.word_append ws more (h x List.mem_cons_self)]

/-! ## The program after writing a string -/

/-- Every string of a program has a property. -/
def ProgAll (P : Word → Prop) (ws : WordProgram) : Prop := ∀ p < ws.length, P (ws.word p)

theorem ProgAll.snoc {P : Word → Prop} {ws : WordProgram} (h : ProgAll P ws) {n : WordNode ℕ ℕ}
    (hn : P (n.read ws.word)) : ProgAll P (ws ++ [n]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
  · rw [WordProgram.word_append _ _ hp]; exact h p hp
  · rw [word_snoc_read]; exact hn

/-- **Writing one more crossing below a stack keeps a property of the strings** closed under duals and
concatenation. -/
theorem ProgAll.ofPushNodeS {P : Word → Prop} (hd : ∀ W, P W → P (WordNode.dualWord W))
    (ha : ∀ U V, P U → P V → P (U ++ V)) {ws : WordProgram} (h : ProgAll P ws) (acc : Option ℕ) {p : ℕ} (inv : Bool)
    (hp : p < ws.length) (hacc : ∀ Q, acc = some Q → Q < ws.length) : ProgAll P (pushNodeS ws acc p inv).2 := by
  rcases acc with _ | Q <;> cases inv
  · exact h
  · exact h.snoc (hd _ (h p hp))
  · exact h.snoc (ha _ _ (h p hp) (h Q (hacc Q rfl)))
  · have h₁ : ProgAll P (ws ++ [.dual p]) := h.snoc (hd _ (h p hp))
    have hQ : Q < ws.length := hacc Q rfl
    have h₂ : ProgAll P ((ws ++ [.dual p]) ++ [.cat ws.length Q]) := by
      refine h₁.snoc ?_
      show P ((ws ++ [WordNode.dual p]).word ws.length ++ (ws ++ [WordNode.dual p]).word Q)
      have l₁ : ws.length < (ws ++ [WordNode.dual p]).length := by simp
      exact ha _ _ (h₁ _ l₁) (h₁ Q (by simp; omega))
    simpa [pushNodeS] using h₂

/-- **Writing a string keeps a property of the strings** closed under duals and concatenation. -/
theorem ProgAll.ofPushAll {P : Word → Prop} (hd : ∀ W, P W → P (WordNode.dualWord W))
    (ha : ∀ U V, P U → P V → P (U ++ V)) {ws : WordProgram} (hB : Backward ws) (h : ProgAll P ws) :
    ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) → ProgAll P (pushAll ws l).2
  | [], _ => h
  | x :: xs, hl => by
    have ih := ProgAll.ofPushAll hd ha hB h xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨more, hm⟩, -, hacc, -, -⟩ := pushAll_spec hB xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < (pushAll ws xs).2.length := by
      rw [hm, List.length_append]; have := hl x List.mem_cons_self; omega
    exact ih.ofPushNodeS hd ha _ x.2 hx hacc

theorem progAll_onWord_pushAll {ws : WordProgram} (hB : Backward ws) (h : ProgAll (MagicBlocks.OnWord letters) ws)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < ws.length) : ProgAll (MagicBlocks.OnWord letters) (pushAll ws l).2 :=
  ProgAll.ofPushAll (fun _ hW => onWord_dualWord hW)
    (fun _ _ hU hV a ha => (List.mem_append.mp ha).elim (hU a) (hV a)) hB h l hl

theorem progAll_ne_pushAll {ws : WordProgram} (hB : Backward ws) (h : ProgAll (fun W => W ≠ []) ws)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 < ws.length) : ProgAll (fun W => W ≠ []) (pushAll ws l).2 :=
  ProgAll.ofPushAll (P := fun W => W ≠ []) (fun W hW => by simpa [WordNode.dualWord] using hW)
    (fun U V hU _ => by simp [hU]) hB h l hl

/-! ## The rotation -/

/-- Nodes appended to the expressions change only the expressions. -/
theorem pushExprs_eq_with (r : Record) : ∀ es : List ENode, r.pushExprs es = { r with exprs := r.exprs ++ es }
  | [] => by simp [Record.pushExprs]
  | e :: es => by
    rw [Record.pushExprs, pushExprs_eq_with (r.pushExpr e) es]
    simp [Record.pushExpr]

theorem Record.FormSoundAt.extend_mg (hK : K.DetachedLocal) {r r' : Record} (h : r.Extends r')
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) {f : BVForm}
    (hf : r.FormSoundAt K Kt f) : r'.FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hb, hfo⟩ := hf
  refine ⟨lt_of_lt_of_le hn h.length_le, lt_of_lt_of_le hm h.length_le, ?_⟩
  rw [nodeValue_extend hK h hB hbelow _ hn, nodeValue_extend hK h hB hbelow _ hm]
  exact ⟨hb, hfo⟩

/-- A list of forms with distinct nodes is kept by the replacement of the form of the node of one of them by itself. -/
theorem forms_map_self {fs : List BVForm} (hnd : (fs.map BVForm.node).Nodup) {fm : BVForm} (hfm : fm ∈ fs) :
    fs.map (fun h => if h.node = fm.node then fm else h) = fs := by
  conv_rhs => rw [← List.map_id fs]
  refine List.map_congr_left fun h hh => ?_
  split
  · next e => exact (List.inj_on_of_nodup_map hnd hh hfm e).symm
  · rfl

/-- The faces are kept by setting the content of a face to its content. -/
theorem faces_modify_self (faces : List (List ℕ × List (List RItem) × ℕ)) (fi : ℕ) (c : ℕ)
    (hc : (faces.getD fi ([], [], 0)).2.2 = c) : faces.modify fi (fun f => (f.1, f.2.1, c)) = faces := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  rw [List.getElem_modify]
  split
  · next e =>
    subst e
    rw [List.getD_eq_getElem _ _ h₂] at hc
    exact Prod.ext rfl (Prod.ext rfl hc.symm)
  · rfl

/-- **The content of a face rotated by the letters of the items `l`** (`Record.rotBy`), with its form: the new content
has a sound form `fm'` found for it, with bank wires and the target of its map; its value is the old content rotated
by the letters of the items, at every output of the length of its target; the earlier nodes keep their values; the
record changes only in the program (at most two nodes for each item, nonempty words of the listed letters), the
expressions (at most five nodes), the content of the face and the form of the old content. -/
theorem Record.rotBy_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {r : Record} {fi : ℕ}
    {fm : BVForm} (hr : FaceRot K Kt letters bank r fi fm) (hnd : (r.forms.map BVForm.node).Nodup)
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) {l : List (ℕ × Bool)}
    (hl : ∀ x ∈ l, x.1 < r.program.length) {R : Word}
    (hv : (nodeValue K r fm.node).tgt = itemsString r.program l ++ R) :
    ∃ fm' : BVForm, ∃ more : WordProgram, ∃ es : List ENode,
      r.rotBy ops fi l = { r with
        program := r.program ++ more
        exprs := r.exprs ++ es
        faces := r.faces.modify fi (fun f => (f.1, f.2.1, fm'.node))
        forms := r.forms.map (fun h => if h.node = fm.node then fm' else h) } ∧
      FaceRot K Kt letters bank (r.rotBy ops fi l) fi fm' ∧
      fm'.node = (r.rotBy ops fi l).contentOf fi ∧
      (nodeValue K (r.rotBy ops fi l) fm'.node).src = (nodeValue K r fm.node).src ∧
      (nodeValue K (r.rotBy ops fi l) fm'.node).tgt = R ++ itemsString r.program l ∧
      (∀ o i, o.length = (nodeValue K r fm.node).tgt.length →
        (nodeValue K (r.rotBy ops fi l) fm'.node).f o i =
          (NVal.rotateOut (itemsString r.program l).length (nodeValue K r fm.node)).f o i) ∧
      (∀ i < r.exprs.length, nodeValue K (r.rotBy ops fi l) i = nodeValue K r i) ∧
      more.length ≤ 2 * l.length ∧ es.length ≤ 5 ∧
      (∀ p < (r.program ++ more).length, (r.program ++ more).word p ≠ []) ∧
      ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r fm.map) →
        Gen (nodeValue K (r.rotBy ops fi l) fm'.map)) ∧
      (fm'.node = fm.node ∨ r.exprs.length ≤ fm'.node) ∧
      (∀ e ∈ es, e.NodesBelow (r.program ++ more).length) := by
  have hnode : fm.node = r.contentOf fi := by have := List.find?_some hr.form; simpa using this
  cases hpa : pushAll r.program (Record.dualPairs l) with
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
    have hrw : r.rotBy ops fi [] = r := by
      unfold Record.rotBy; rw [hpa]
    rw [hrw]
    refine ⟨fm, [], [], ?_, hr, hnode, rfl, ?_, fun o i ho => ?_, fun _ _ => rfl, by simp, by simp,
      by simpa using hne, fun _ g => g, Or.inl rfl, by simp⟩
    · rw [faces_modify_self _ _ _ (by rw [hnode]; rfl), forms_map_self hnd hr.mem]
      simp
    · simpa [itemsString] using hv
    · simp only [NVal.rotateOut, itemsString, List.flatMap_nil, List.length_nil, Nat.sub_zero]
      rw [← ho, List.drop_length, List.take_length, List.nil_append]
  | some p =>
    have hdl : ∀ x ∈ Record.dualPairs l, x.1 < r.program.length := fun x hx => by
      obtain ⟨y, hy, e⟩ := mem_dualPairs hx; rw [← e]; exact hl y hy
    obtain ⟨⟨more, hm⟩, hB', hlt, hacc, hlen⟩ := pushAll_spec hr.backward (Record.dualPairs l) hdl
    rw [hpa] at hm hB' hlt hacc hlen
    simp only at hm hB' hlt hacc hlen
    subst hm
    have hp : p < (r.program ++ more).length := hlt p rfl
    set P := itemsString r.program l with hP
    have hwp : (r.program ++ more).word p = WordNode.dualWord P := by
      rw [show (r.program ++ more).word p = accWordS (r.program ++ more) (some p) from rfl, hacc,
        itemsString_dualPairs_mg]
    have hon' : ProgAll (MagicBlocks.OnWord letters) (r.program ++ more) := by
      have := progAll_onWord_pushAll hr.backward hr.on (Record.dualPairs l) hdl
      rwa [hpa] at this
    have hne' : ProgAll (fun W => W ≠ []) (r.program ++ more) := by
      have := progAll_ne_pushAll hr.backward hne (Record.dualPairs l) hdl
      rwa [hpa] at this
    set r' : Record := { r with program := r.program ++ more } with hr'
    have hnode' : fm.node = r'.contentOf fi := hnode
    have hl' : r'.exprs.length = r.exprs.length := rfl
    have hext : r.Extends r' := ⟨⟨more, rfl⟩, ⟨[], by simp [hr']⟩⟩
    have hval : ∀ i < r.exprs.length, nodeValue K r' i = nodeValue K r i := fun i hi =>
      nodeValue_extend hK hext hr.backward hr.below i hi
    have hrw : r.rotBy ops fi l = r'.rotFace ops fi p P.length := by
      unfold Record.rotBy; rw [hpa]
    have hfo' : r'.formOfNode (r'.contentOf fi) = some fm := hr.form
    have hf' : r'.FormSoundAt K Kt fm := hr.sound.extend_mg hK hext hr.backward hr.below
    have hv' : (nodeValue K r' fm.node).tgt = P ++ R := by rw [hval _ hr.sound.1, hv]
    have hJ' : (nodeValue K r' fm.map).tgt = P ++ R := by rw [hval _ hr.sound.2.1, hr.mapTgt, hv]
    have hQ : MagicBlocks.OnWord letters (r'.program.word p) := hon' p hp
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀⟩ :=
      Record.rotFace_spec hdim PL ops M (r := r') hr.face hfo' hr.mem hr.nodes hf' hr.right hr.left hwp hQ hv' hJ'
    set fm' := rotateForm ops r' fm p with hfm'
    have hlenP : (r'.program.word p).length = P.length := by
      show ((r.program ++ more).word p).length = _; rw [hwp, length_dualWord']
    have hctgt : (nodeValue K (r'.rotFace ops fi p P.length) (r'.exprs.length + 4)).tgt = R ++ P := by
      rw [c₄, ← hnode']
      simp only [NVal.rotateOut]
      rw [hv', List.drop_left, List.take_left]
    have hmtgt : (nodeValue K (r'.rotFace ops fi p P.length) (r'.exprs.length + 3)).tgt = R ++ P := by
      have hm₀ : fm.map < r'.exprs.length := hf'.2.1
      have e1 : r'.rotFace ops fi p P.length = ((r'.pushExprs (rotateNodes ops r' fm p P.length)).setContent fi
          (r'.exprs.length + 4)).setForm fm.node fm' := by
        unfold Record.rotFace; rw [hfo']
      rw [e1]
      show (nodeValue K (r'.pushExprs (rotateNodes ops r' fm p P.length)) (r'.exprs.length + 3)).tgt = R ++ P
      rw [← hlenP,
        rotateNodes_map_tgt ops M hm₀ hr.right hQ, hJ', hlenP, List.drop_left]
      show R ++ WordNode.dualWord ((r.program ++ more).word p) = R ++ P
      rw [hwp, dualWord_dualWord]
    have hlen5 : (rotateNodes ops r' fm p P.length).length = 5 := rfl
    have e2 : r'.rotFace ops fi p P.length = ((r'.pushExprs (rotateNodes ops r' fm p P.length)).setContent fi
        (r'.exprs.length + 4)).setForm fm.node fm' := by
      unfold Record.rotFace; rw [hfo']
    have hshape : r'.rotFace ops fi p P.length = { r with
        program := r.program ++ more
        exprs := r.exprs ++ rotateNodes ops r' fm p P.length
        faces := r.faces.modify fi (fun f => (f.1, f.2.1, fm'.node))
        forms := r.forms.map (fun h => if h.node = fm.node then fm' else h) } := by
      rw [e2, pushExprs_eq_with]; rfl
    have hfnodes : ∀ h ∈ (r'.rotFace ops fi p P.length).forms, h.node < (r'.rotFace ops fi p P.length).exprs.length := by
      intro h hh
      rw [c₈] at hh
      rw [c₆, List.length_append, hlen5]
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
      have := hr.nodes h' hh'
      split
      · show r'.exprs.length + 4 < _; omega
      · show h'.node < _; rw [hl']; omega
    have hrot' : FaceRot K Kt letters bank (r'.rotFace ops fi p P.length) fi fm' := by
      refine ⟨by rw [c₇]; exact hB', fun e he => ?_, by rw [c₇]; exact hon', by rw [c₉, List.length_modify]; exact hr.face,
        by rw [c₁]; exact c₂, by rw [c₈]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩, hfnodes, c₃,
        optBank_rotWire ops hQ hr.right, optBank_rotWire ops hQ hr.left, ?_⟩
      · rw [c₇]
        rw [c₆] at he
        rcases List.mem_append.mp he with he | he
        · exact ENode.nodesBelow_mono (show r.program.length ≤ (r.program ++ more).length by simp) e (hr.below e he)
        · exact rotateNodes_below ops r' fm hp e he
      · show (nodeValue K _ (r'.exprs.length + 3)).tgt = (nodeValue K _ (r'.exprs.length + 4)).tgt
        rw [hmtgt, hctgt]
    rw [hrw]
    refine ⟨fm', more, rotateNodes ops r' fm p P.length, hshape, hrot', c₁.symm, ?_, hctgt, fun o i ho => ?_,
      fun i hi => ?_, ?_, by rw [hlen5], fun q hq => hne' q hq, fun hb g => ?_, Or.inr ?_, ?_⟩
    · rw [show fm'.node = r'.exprs.length + 4 from rfl, c₄]
      show (nodeValue K r' (r'.contentOf fi)).src = _; rw [← hnode', hval _ hr.sound.1]
    · rw [show fm'.node = r'.exprs.length + 4 from rfl, c₄, ← hnode', hval _ hr.sound.1]
    · rw [c₅ i (by simpa [hr'] using hi), hval i hi]
    · have : (Record.dualPairs l).length = l.length := by simp [Record.dualPairs]
      simp only [List.length_append] at hlen; omega
    · exact c₁₀ hb (by rw [hval _ hr.sound.2.1]; exact g)
    · show r.exprs.length ≤ r'.exprs.length + 4; simp [hr']
    · exact rotateNodes_below ops r' fm hp
