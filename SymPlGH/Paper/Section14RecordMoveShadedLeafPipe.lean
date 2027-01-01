module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsJuxt

/-!
# The pipeline of the shaded doubled leaf with its forms (proof of Lemma 14.23, `Boxes`)

The operation of the shaded doubled leaf carries a node with its form through rotations by items, a box with the
cups of the removed crossings, a juxtaposition, closings of items against their duals and closings of removed
crossings. `PipeOK` collects what each step keeps: the program refers backwards and has listed letters, the nodes
refer below the program, the form is sound with bank wires, its map has the string of its node and is generated.
Each step keeps it, extends the record, keeps the values of the earlier nodes and gives the value of the new node:

* a node with the string of the near side of a crossing (`slNear_spec`);
* a rotation by the letters of one item (`slRotItem_spec`) and of a list of items (`slRotItems_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A node with its form in the pipeline**: the program refers backwards and has listed letters and nonempty
words, the nodes refer below the program, the form is sound with bank wires, and its map has the string of its node
and is generated. -/
structure PipeOK (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (bank : Bool → ℕ → Prop) (Gen : NVal → Prop)
    (rf : Record × BVForm) : Prop where
  backward : Backward rf.1.program
  below : ∀ e ∈ rf.1.exprs, e.NodesBelow rf.1.program.length
  on : ∀ p < rf.1.program.length, MagicBlocks.OnWord letters (rf.1.program.word p)
  ne : ∀ p < rf.1.program.length, rf.1.program.word p ≠ []
  sound : rf.1.FormSoundAt K Kt rf.2
  right : OptBank bank true rf.2.right
  left : OptBank bank false rf.2.left
  mapTgt : (nodeValue K rf.1 rf.2.map).tgt = (nodeValue K rf.1 rf.2.node).tgt
  gen : Gen (nodeValue K rf.1 rf.2.map)

/-- The value of the node of a form. -/
abbrev rfVal (K : RecordKit) (rf : Record × BVForm) : NVal := nodeValue K rf.1 rf.2.node

theorem Record.Extends.refl' (r : Record) : r.Extends r := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Record.Extends.trans' {r r' r'' : Record} (h : r.Extends r') (h' : r'.Extends r'') : r.Extends r'' := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  obtain ⟨⟨m', hm'⟩, ⟨n', hn'⟩⟩ := h'
  exact ⟨⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, ⟨n ++ n', by rw [hn', hn, List.append_assoc]⟩⟩

/-- **The earlier nodes keep their values** in an extension of a record whose program refers backwards. -/
theorem keep_of_extends (hK : K.DetachedLocal) {r r' : Record} (h : r.Extends r') (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) :
    ∀ i < r.exprs.length, nodeValue K r' i = nodeValue K r i :=
  fun i hi => nodeValue_extend hK h hB hbelow i hi

/-! ## The node of the near side -/

theorem dualWord_crossWord (ws : WordProgram) (p : ℕ) (inv : Bool) :
    WordNode.dualWord (crossWord ws p inv) = if inv then ws.word p else WordNode.dualWord (ws.word p) := by
  unfold crossWord; split
  · exact dualWord_dualWord _
  · rfl

/-- **The node of the near side of a crossing**: its string is the dual of the string of the crossing; the program
grows by at most one node, a dual, and the record keeps the invariants of the program and the values. -/
theorem slNear_spec (hK : K.DetachedLocal) {r : Record} (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) {p : ℕ} (hp : p < r.program.length) (inv : Bool) :
    let q := slNearNode r.program p inv
    Backward q.2 ∧ (∀ e ∈ r.exprs, e.NodesBelow q.2.length) ∧
      (∀ i < q.2.length, MagicBlocks.OnWord letters (q.2.word i)) ∧ (∀ i < q.2.length, q.2.word i ≠ []) ∧
      q.1 < q.2.length ∧ q.2.word q.1 = WordNode.dualWord (crossWord r.program p inv) ∧
      (∃ more, q.2 = r.program ++ more) ∧
      ∀ i, nodeValue K { r with program := q.2 } i = nodeValue K r i := by
  intro q
  rw [dualWord_crossWord]
  unfold q slNearNode
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hv := nodeValue_pushWord (K := K) hK hB hbelow (.dual p)
    refine ⟨backward_snoc_dual hB hp, fun e he => ENode.nodesBelow_mono (by simp) e (hbelow e he), ?_, ?_,
      by simp, by rw [word_snoc]; rfl, ⟨_, rfl⟩, fun i => hv i⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [WordProgram.word_append _ _ hi]; exact hon i hi
      · rw [word_snoc]; exact MapClosure.onWord_dual (hon p hp)
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [WordProgram.word_append _ _ hi]; exact hne i hi
      · rw [word_snoc]
        show WordNode.dualWord (r.program.word p) ≠ []
        intro h
        apply hne p hp
        have := congrArg List.length h
        rw [length_dualWord'] at this
        exact List.eq_nil_of_length_eq_zero this
  · simp only [↓reduceIte]
    refine ⟨hB, hbelow, hon, hne, hp, ?_, ⟨[], by simp⟩, fun i => ?_⟩ <;> simp

/-! ## A rotation by one item -/

/-- **A rotation by the letters of one item** (`slRotItem`): for a node with its form in the pipeline whose string
starts with the string `P` of the item `x` (a node of the program with a passage), the pipeline goes on with the node
rotated by `|P|` letters, whose string is the rest followed by `P`; the record extends and the earlier nodes keep their
values. -/
theorem slRotItem_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen rf) {x : ℕ × Bool} (hx : x.1 < rf.1.program.length) {R : Word}
    (hv : (rfVal K rf).tgt = crossWord rf.1.program x.1 x.2 ++ R) :
    PipeOK K Kt letters bank Gen (slRotItem ops x rf) ∧ rf.1.Extends (slRotItem ops x rf).1 ∧
      rfVal K (slRotItem ops x rf) = NVal.rotateOut (crossWord rf.1.program x.1 x.2).length (rfVal K rf) ∧
      (rfVal K (slRotItem ops x rf)).tgt = R ++ crossWord rf.1.program x.1 x.2 := by
  obtain ⟨qB, qbelow, qon, qne, qlt, qw, ⟨more, hmore⟩, qv⟩ :=
    slNear_spec (letters := letters) hK h.backward h.below h.on h.ne hx x.2
  set P := crossWord rf.1.program x.1 x.2 with hP
  set q := slNearNode rf.1.program x.1 x.2 with hq
  set r₁ : Record := { rf.1 with program := q.2 } with hr₁
  have hf₁ : r₁.FormSoundAt K Kt rf.2 := by
    obtain ⟨hn, hm, hs, hf⟩ := h.sound
    exact ⟨hn, hm, by rw [qv, qv]; exact ⟨hs, hf⟩⟩
  have hw₁ : r₁.program.word q.1 = WordNode.dualWord P := qw
  have hQ : MagicBlocks.OnWord letters (r₁.program.word q.1) := qon q.1 qlt
  have hv₁ : (nodeValue K r₁ rf.2.node).tgt = P ++ R := by rw [qv]; exact hv
  have hJ₁ : (nodeValue K r₁ rf.2.map).tgt = P ++ R := by rw [qv, h.mapTgt]; exact hv
  have hk : (r₁.program.word q.1).length = P.length := by rw [hw₁, length_dualWord']
  obtain ⟨hsnd, hval, hgen⟩ := formSound_rotateNodes hdim PL ops M hf₁ h.right h.left hw₁ hQ hv₁ hJ₁
  have hmt := rotateNodes_map_tgt ops M (r := r₁) (fm := rf.2) hf₁.2.1 h.right hQ
  rw [hk] at hmt
  have hrf : slRotItem ops x rf = (r₁.pushExprs (rotateNodes ops r₁ rf.2 q.1 P.length), rotateForm ops r₁ rf.2 q.1) := by
    unfold slRotItem; rw [← hk]
  have hlen₁ : r₁.exprs.length = rf.1.exprs.length := rfl
  have hnode : (rotateForm ops r₁ rf.2 q.1).node = r₁.exprs.length + 4 := rfl
  have hmap : (rotateForm ops r₁ rf.2 q.1).map = r₁.exprs.length + 3 := rfl
  have hrot : (NVal.rotateOut P.length (nodeValue K r₁ rf.2.node)).tgt = R ++ P := by
    simp only [NVal.rotateOut]; rw [hv₁, List.drop_left, List.take_left]
  rw [hrf]
  refine ⟨⟨?_, ?_, ?_, ?_, hsnd, ?_, ?_, ?_, ?_⟩, ⟨⟨more, by rw [Record.pushExprs_program]; exact hmore⟩,
    ⟨_, Record.pushExprs_exprs _ _⟩⟩, ?_, ?_⟩
  · rw [Record.pushExprs_program]; exact qB
  · intro e he
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact qbelow e he
    · exact rotateNodes_below ops r₁ rf.2 qlt e he
  · rw [Record.pushExprs_program]; exact qon
  · rw [Record.pushExprs_program]; exact qne
  · exact optBank_rotWire ops hQ h.right
  · exact optBank_rotWire ops hQ h.left
  · show (nodeValue K _ (rotateForm ops r₁ rf.2 q.1).map).tgt = (nodeValue K _ (rotateForm ops r₁ rf.2 q.1).node).tgt
    rw [hmap, hmt, hnode, hval, hrot, hJ₁, List.drop_left, hw₁, dualWord_dualWord]
  · exact hgen hbl (by rw [qv]; exact h.gen)
  · show nodeValue K _ (rotateForm ops r₁ rf.2 q.1).node = _
    rw [hnode, hval, qv]
  · show (nodeValue K _ (rotateForm ops r₁ rf.2 q.1).node).tgt = _
    rw [hnode, hval, hrot]

/-! ## Rotations by a list of items -/

theorem rotateOut_f_append_sl (k : ℕ) (x : NVal) (u v i : List ℕ) (hu : u.length = k)
    (hl : x.tgt.length = u.length + v.length) : (NVal.rotateOut k x).f (v ++ u) i = x.f (u ++ v) i := by
  simp only [NVal.rotateOut]
  rw [show x.tgt.length - k = v.length by omega, List.drop_left, List.take_left]

theorem crossWord_grow_sl (ws more : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    crossWord (ws ++ more) p inv = crossWord ws p inv := by
  simp only [crossWord, WordProgram.word_append ws more hp]

theorem itemsString_grow_sl (ws more : WordProgram) : ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) →
    itemsString (ws ++ more) l = itemsString ws l
  | [], _ => rfl
  | x :: l, h => by
    simp only [itemsString, List.flatMap_cons] at itemsString_grow_sl ⊢
    rw [crossWord_grow_sl ws more (h x List.mem_cons_self), itemsString_grow_sl ws more l
      fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **A rotation by the letters of a list of items** (`slRotItems`): for a node with its form in the pipeline whose
string starts with the string `S` of the items, the pipeline goes on with a node whose string is the rest `R`
followed by `S`, and which reads at `v u` (`u` on `S`, `v` on `R`) the old node at `u v`; the record extends. -/
theorem slRotItems_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) :
    ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, PipeOK K Kt letters bank Gen rf →
      (∀ x ∈ l, x.1 < rf.1.program.length) → ∀ {R : Word},
      (rfVal K rf).tgt = itemsString rf.1.program l ++ R →
      PipeOK K Kt letters bank Gen (slRotItems ops l rf) ∧ rf.1.Extends (slRotItems ops l rf).1 ∧
        (rfVal K (slRotItems ops l rf)).tgt = R ++ itemsString rf.1.program l ∧
        ∀ u v i, u.length = (itemsString rf.1.program l).length → v.length = R.length →
          (rfVal K (slRotItems ops l rf)).f (v ++ u) i = (rfVal K rf).f (u ++ v) i
  | [], rf, h, _, R, hv => by
    refine ⟨h, Record.Extends.refl' _, by simp [itemsString] at hv ⊢; exact hv, fun u v i hu hv' => ?_⟩
    simp only [itemsString, List.flatMap_nil, List.length_nil] at hu
    rw [List.length_eq_zero_iff.mp hu]
    simp [slRotItems]
  | x :: xs, rf, h, hl, R, hv => by
    have hx : x.1 < rf.1.program.length := hl x List.mem_cons_self
    have hv₁ : (rfVal K rf).tgt = crossWord rf.1.program x.1 x.2 ++ (itemsString rf.1.program xs ++ R) := by
      rw [hv]; simp [itemsString, List.append_assoc]
    obtain ⟨h₁, he₁, hval₁, ht₁⟩ := slRotItem_spec hK hdim PL ops M hbl h hx hv₁
    obtain ⟨⟨more, hmore⟩, -⟩ := id he₁
    have hl' : ∀ y ∈ xs, y.1 < (slRotItem ops x rf).1.program.length := fun y hy => by
      rw [hmore, List.length_append]; have := hl y (List.mem_cons_of_mem _ hy); omega
    have hxs : itemsString (slRotItem ops x rf).1.program xs = itemsString rf.1.program xs := by
      rw [hmore]; exact itemsString_grow_sl _ _ xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have ht₁' : (rfVal K (slRotItem ops x rf)).tgt =
        itemsString (slRotItem ops x rf).1.program xs ++ (R ++ crossWord rf.1.program x.1 x.2) := by
      rw [ht₁, hxs, List.append_assoc]
    obtain ⟨h₂, he₂, ht₂, hval₂⟩ := slRotItems_spec hK hdim PL ops M hbl xs h₁ hl' ht₁'
    simp only [slRotItems]
    refine ⟨h₂, (Record.Extends.trans' he₁ he₂), ?_, fun u v i hu hv' => ?_⟩
    · rw [ht₂, hxs]; simp [itemsString, List.append_assoc]
    · have hsplit : (itemsString rf.1.program (x :: xs)).length =
          (crossWord rf.1.program x.1 x.2).length + (itemsString rf.1.program xs).length := by
        simp [itemsString]
      set u₁ := u.take (crossWord rf.1.program x.1 x.2).length
      set u₂ := u.drop (crossWord rf.1.program x.1 x.2).length
      have hu₁ : u₁.length = (crossWord rf.1.program x.1 x.2).length := by
        simp only [u₁, List.length_take]; omega
      have hu₂ : u₂.length = (itemsString rf.1.program xs).length := by
        simp only [u₂, List.length_drop]; omega
      have hu : u = u₁ ++ u₂ := (List.take_append_drop _ u).symm
      rw [hu, ← List.append_assoc, hval₂ u₂ (v ++ u₁) i (by rw [hxs]; exact hu₂) (by simp [hv', hu₁]),
        hval₁]
      have hlen : (rfVal K rf).tgt.length = u₁.length + (u₂ ++ v).length := by
        rw [hv₁]; simp [hu₁, hu₂, hv']
      rw [← List.append_assoc, rotateOut_f_append_sl _ _ u₁ (u₂ ++ v) i hu₁ hlen, List.append_assoc]

/-! ## Closings of items against their duals -/

/-- The value after the closings of the items `l` against their duals, from the letter `i₀` on. -/
def slCloseVal (dim : ℕ → ℕ) (ws : WordProgram) (i₀ : ℕ) : List (ℕ × Bool) → NVal → NVal
  | [], V => V
  | x :: xs, V => slCloseVal dim ws i₀ xs
      (NVal.closeOut dim (i₀ + (itemsString ws xs).length) (crossWord ws x.1 x.2).length V)

theorem slCloseVal_grow (dim : ℕ → ℕ) (ws more : WordProgram) (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) (V : NVal), (∀ x ∈ l, x.1 < ws.length) →
      slCloseVal dim (ws ++ more) i₀ l V = slCloseVal dim ws i₀ l V
  | [], _, _ => rfl
  | x :: xs, V, h => by
    simp only [slCloseVal]
    rw [itemsString_grow_sl ws more xs fun y hy => h y (List.mem_cons_of_mem _ hy),
      crossWord_grow_sl ws more (h x List.mem_cons_self)]
    exact slCloseVal_grow dim ws more i₀ xs _ fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem dualWord_append_sl (A B : Word) : WordNode.dualWord (A ++ B) = WordNode.dualWord B ++ WordNode.dualWord A := by
  simp [WordNode.dualWord, List.map_append, List.reverse_append]

theorem length_crossWord_sl (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (crossWord ws p inv).length = (ws.word p).length := by
  unfold crossWord; split <;> simp [length_dualWord']

/-- **The closings of a list of items against their duals** (`slCloseItems`): for a node with its form in the
pipeline whose string reads, from the letter `i₀` on, the dual of the string `S` of the items and then `S`, the
pipeline goes on with the node closed there (`slCloseVal`), whose string has `S^∨ S` removed; the record extends. -/
theorem slCloseItems_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, PipeOK K Kt letters bank Gen rf →
      (∀ x ∈ l, x.1 < rf.1.program.length) → ∀ {Y₁ Y₂ : Word}, Y₁.length = i₀ →
      (rfVal K rf).tgt = Y₁ ++ (WordNode.dualWord (itemsString rf.1.program l) ++ itemsString rf.1.program l) ++ Y₂ →
      PipeOK K Kt letters bank Gen (slCloseItems i₀ l rf) ∧ rf.1.Extends (slCloseItems i₀ l rf).1 ∧
        (rfVal K (slCloseItems i₀ l rf)).tgt = Y₁ ++ Y₂ ∧
        rfVal K (slCloseItems i₀ l rf) = slCloseVal K.A.dim rf.1.program i₀ l (rfVal K rf)
  | [], rf, h, _, Y₁, Y₂, _, hv => by
    refine ⟨h, Record.Extends.refl' _, ?_, rfl⟩
    show (rfVal K rf).tgt = _
    rw [hv]; simp [itemsString, WordNode.dualWord]
  | x :: xs, rf, h, hl, Y₁, Y₂, hY, hv => by
    have hx : x.1 < rf.1.program.length := hl x List.mem_cons_self
    obtain ⟨qB, qbelow, qon, qne, qlt, qw, ⟨more, hmore⟩, qv⟩ :=
      slNear_spec (letters := letters) hK h.backward h.below h.on h.ne hx x.2
    set q := slNearNode rf.1.program x.1 x.2 with hq
    set r₁ : Record := { rf.1 with program := q.2 } with hr₁
    set C := crossWord rf.1.program x.1 x.2 with hC
    set S := itemsString rf.1.program xs with hS
    have hf₁ : r₁.FormSoundAt K Kt rf.2 := by
      obtain ⟨hn, hm, hs, hf⟩ := h.sound
      exact ⟨hn, hm, by rw [qv, qv]; exact ⟨hs, hf⟩⟩
    have hw₁ : r₁.program.word q.1 = WordNode.dualWord C := qw
    have hv₁ : (nodeValue K r₁ rf.2.node).tgt = (Y₁ ++ WordNode.dualWord S) ++
        ((r₁.program.word q.1 ++ WordNode.dualWord (r₁.program.word q.1)) ++ (S ++ Y₂)) := by
      rw [qv, hv, hw₁, dualWord_dualWord]
      simp only [hS, hC, itemsString, List.flatMap_cons, dualWord_append_sl, List.append_assoc]
    have hk : (Y₁ ++ WordNode.dualWord S).length = i₀ + slLetters rf.1.program xs := by
      simp [hY, length_dualWord', slLetters, hS]
    obtain ⟨hcs, hsnd, hvn, hvm, htn, htm, hgen⟩ := formSound_closeStep hdim PL hf₁ hk (qon q.1 qlt) hv₁
      (by rw [qv, qv]; exact h.mapTgt)
    set rf₂ := closeStep (i₀ + slLetters rf.1.program xs) q.1 (r₁, rf.2) with hrf₂
    have hp₂ : rf₂.1.program = q.2 := by rw [hcs, Record.pushExprs_program]
    have h₂ : PipeOK K Kt letters bank Gen rf₂ := by
      refine ⟨by rw [hp₂]; exact qB, ?_, by rw [hp₂]; exact qon, by rw [hp₂]; exact qne, hsnd, h.right, h.left,
        htm, hgen M (by rw [qv]; exact h.gen)⟩
      intro e he
      rw [hp₂]
      rw [hcs, Record.pushExprs_exprs] at he
      rcases List.mem_append.mp he with he | he
      · exact qbelow e he
      · simp only [closeNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact qlt
    have he₂ : rf.1.Extends rf₂.1 := ⟨⟨more, by rw [hp₂, hmore]⟩, ⟨_, by rw [hcs, Record.pushExprs_exprs]⟩⟩
    have hl₂ : ∀ y ∈ xs, y.1 < rf₂.1.program.length := fun y hy => by
      rw [hp₂, hmore, List.length_append]; have := hl y (List.mem_cons_of_mem _ hy); omega
    have hS₂ : itemsString rf₂.1.program xs = S := by
      rw [hp₂, hmore]; exact itemsString_grow_sl _ _ xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have ht₂ : (rfVal K rf₂).tgt = Y₁ ++ (WordNode.dualWord (itemsString rf₂.1.program xs) ++
        itemsString rf₂.1.program xs) ++ Y₂ := by
      show (nodeValue K rf₂.1 rf₂.2.node).tgt = _
      rw [htn, hS₂]; simp [List.append_assoc]
    obtain ⟨h₃, he₃, ht₃, hval₃⟩ := slCloseItems_spec hK hdim PL M i₀ xs h₂ hl₂ hY ht₂
    simp only [slCloseItems]
    refine ⟨h₃, Record.Extends.trans' he₂ he₃, ht₃, ?_⟩
    rw [hval₃, hp₂, hmore]
    show slCloseVal K.A.dim (rf.1.program ++ more) i₀ xs (nodeValue K rf₂.1 rf₂.2.node) = _
    rw [hvn, qv]
    simp only [slCloseVal]
    rw [show (r₁.program.word q.1).length = C.length by rw [hw₁, length_dualWord'],
      slCloseVal_grow _ _ _ _ _ _ fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    rfl

/-! ## Cups of removed crossings -/

/-- The string of the near side of a crossing and its far side, as a cup writes it. -/
def slCupWord (ws : WordProgram) (p : ℕ) (inv : Bool) : Word :=
  WordNode.dualWord (crossWord ws p inv) ++ crossWord ws p inv

/-- The value after the cups `cs` (each with its letter `k`, node `p` and passage). -/
def slCupVal (dim : ℕ → ℕ) (ws : WordProgram) : List (ℕ × ℕ × ℕ × Bool) → NVal → NVal
  | [], V => V
  | (_, k, p, inv) :: rest, V =>
    slCupVal dim ws rest (NVal.insertOut k (NVal.cupOf (WordNode.dualWord (crossWord ws p inv))) V)

/-- The string after the cups `cs`. -/
def slCupTgt (ws : WordProgram) : List (ℕ × ℕ × ℕ × Bool) → Word → Word
  | [], W => W
  | (_, k, p, inv) :: rest, W => slCupTgt ws rest (W.take k ++ slCupWord ws p inv ++ W.drop k)

/-- The cups fit the string: each at a letter of the current string, on a node of the program. -/
def SlCupsFit (ws : WordProgram) : List (ℕ × ℕ × ℕ × Bool) → Word → Prop
  | [], _ => True
  | (_, k, p, inv) :: rest, W =>
    p < ws.length ∧ k ≤ W.length ∧ SlCupsFit ws rest (W.take k ++ slCupWord ws p inv ++ W.drop k)

theorem slCupVal_grow (dim : ℕ → ℕ) (ws more : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (V : NVal), (∀ c ∈ cs, c.2.2.1 < ws.length) →
      slCupVal dim (ws ++ more) cs V = slCupVal dim ws cs V
  | [], _, _ => rfl
  | (a, k, p, inv) :: rest, V, h => by
    simp only [slCupVal]
    rw [crossWord_grow_sl ws more (h _ List.mem_cons_self)]
    exact slCupVal_grow dim ws more rest _ fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem slCupTgt_grow (ws more : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (W : Word), (∀ c ∈ cs, c.2.2.1 < ws.length) →
      slCupTgt (ws ++ more) cs W = slCupTgt ws cs W
  | [], _, _ => rfl
  | (a, k, p, inv) :: rest, W, h => by
    simp only [slCupTgt, slCupWord]
    rw [crossWord_grow_sl ws more (h _ List.mem_cons_self)]
    exact slCupTgt_grow ws more rest _ fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem slCupsFit_grow (ws more : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (W : Word), SlCupsFit ws cs W → SlCupsFit (ws ++ more) cs W
  | [], _, _ => trivial
  | (a, k, p, inv) :: rest, W, ⟨hp, hk, hr⟩ => by
    refine ⟨by simp; omega, hk, ?_⟩
    simp only [slCupWord] at hr ⊢
    rw [crossWord_grow_sl ws more hp]
    exact slCupsFit_grow ws more rest _ hr

theorem slCupsFit_nodes (ws : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (W : Word), SlCupsFit ws cs W → ∀ c ∈ cs, c.2.2.1 < ws.length
  | [], _, _ => by simp
  | (a, k, p, inv) :: rest, W, ⟨hp, hk, hr⟩ => by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp
    · exact slCupsFit_nodes ws rest _ hr c hc

/-- **The cups of the removed crossings** (`slCupChain`): each cup writes, at its letter, the near side of its
crossing and then its far side (`slCupWord`); the pipeline goes on, with the value `slCupVal` and the string
`slCupTgt`; the record extends. -/
theorem slCupChain_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) (ws₀ : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm}, PipeOK K Kt letters bank Gen rf →
      SlCupsFit rf.1.program cs (rfVal K rf).tgt →
      PipeOK K Kt letters bank Gen (slCupChain ws₀ cs rf) ∧ rf.1.Extends (slCupChain ws₀ cs rf).1 ∧
        (rfVal K (slCupChain ws₀ cs rf)).tgt = slCupTgt rf.1.program cs (rfVal K rf).tgt ∧
        rfVal K (slCupChain ws₀ cs rf) = slCupVal K.A.dim rf.1.program cs (rfVal K rf)
  | [], rf, h, _ => ⟨h, Record.Extends.refl' _, rfl, rfl⟩
  | (a, k, p, inv) :: rest, rf, h, ⟨hp, hk, hfit⟩ => by
    obtain ⟨qB, qbelow, qon, qne, qlt, qw, ⟨more, hmore⟩, qv⟩ :=
      slNear_spec (letters := letters) hK h.backward h.below h.on h.ne hp inv
    set q := slNearNode rf.1.program p inv with hq
    set r₁ : Record := { rf.1 with program := q.2 } with hr₁
    set W := (rfVal K rf).tgt with hW
    have hf₁ : r₁.FormSoundAt K Kt rf.2 := by
      obtain ⟨hn, hm, hs, hf⟩ := h.sound
      exact ⟨hn, hm, by rw [qv, qv]; exact ⟨hs, hf⟩⟩
    have hw₁ : r₁.program.word q.1 = WordNode.dualWord (crossWord rf.1.program p inv) := qw
    have hv₁ : (nodeValue K r₁ rf.2.node).tgt = W.take k ++ W.drop k := by
      rw [qv, List.take_append_drop]
    have hk' : (W.take k).length = k := by rw [List.length_take]; omega
    obtain ⟨hcs, hsnd, hvn, hvm, htn, htm, hgen⟩ := formSound_cupAtStep hdim PL hf₁ hk' (qon q.1 qlt) hv₁
      (by rw [qv, qv]; exact h.mapTgt)
    set rf₂ := cupAtStep k q.1 (r₁, rf.2) with hrf₂
    have hp₂ : rf₂.1.program = q.2 := by rw [hcs, Record.pushExprs_program]
    have h₂ : PipeOK K Kt letters bank Gen rf₂ := by
      refine ⟨by rw [hp₂]; exact qB, ?_, by rw [hp₂]; exact qon, by rw [hp₂]; exact qne, hsnd, h.right, h.left,
        htm, hgen M (by rw [qv]; exact h.gen)⟩
      intro e he
      rw [hp₂]
      rw [hcs, Record.pushExprs_exprs] at he
      rcases List.mem_append.mp he with he | he
      · exact qbelow e he
      · simp only [cupNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact qlt
    have he₂ : rf.1.Extends rf₂.1 := ⟨⟨more, by rw [hp₂, hmore]⟩, ⟨_, by rw [hcs, Record.pushExprs_exprs]⟩⟩
    have ht₂ : (rfVal K rf₂).tgt = W.take k ++ slCupWord rf.1.program p inv ++ W.drop k := by
      show (nodeValue K rf₂.1 rf₂.2.node).tgt = _
      rw [htn, hw₁, dualWord_dualWord]; simp [slCupWord, List.append_assoc]
    have hnodes := slCupsFit_nodes _ rest _ hfit
    have hfit₂ : SlCupsFit rf₂.1.program rest (rfVal K rf₂).tgt := by
      rw [ht₂, hp₂, hmore]; exact slCupsFit_grow _ _ rest _ hfit
    obtain ⟨h₃, he₃, ht₃, hval₃⟩ := slCupChain_spec hK hdim PL M ws₀ rest h₂ hfit₂
    simp only [slCupChain]
    refine ⟨h₃, Record.Extends.trans' he₂ he₃, ?_, ?_⟩
    · rw [ht₃, ht₂, hp₂, hmore, slCupTgt_grow _ _ rest _ hnodes]; rfl
    · rw [hval₃, hp₂, hmore, slCupVal_grow _ _ _ rest _ hnodes]
      show slCupVal K.A.dim rf.1.program rest (nodeValue K rf₂.1 rf₂.2.node) = _
      rw [hvn, qv, hw₁]
      rfl

/-! ## The box of a closed tree -/

/-- The value of the box of the closed tree `t` on the wire `N`: the scaled map `φ_ψ` applied to the base vector. -/
def slBoxVal (K : RecordKit) (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (t : RTree)
    (ws : WordProgram) (N : ℕ) : NVal :=
  NVal.comp K.A.dim (K.fixedVal (ops.baseTag N) [] [K.wire N]) (NVal.smul (K.const (scale N)) (K.detached t ws N))

/-- **The box of a closed tree** (`slBoxStep`, Lemma 14.22): on a record whose program refers backwards, with listed
letters and nonempty words, for a tree on its nodes and a bank wire `N` of the side `s` that is the source of the map
`φ_ψ` of the tree, scaled natural and generated, the box is a node with a form in the pipeline; its value is the
scaled map applied to the base vector (`slBoxVal`), on the string of the map; the record extends. -/
theorem slBoxStep_spec (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    {r : Record} (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) (ht : t.NodesBelow r.program.length)
    (hN : bank s N) (hsrc : (K.detached t r.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t r.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t r.program N))) :
    PipeOK K Kt letters bank Gen (slBoxStep ops scale s t N r) ∧ r.Extends (slBoxStep ops scale s t N r).1 ∧
      rfVal K (slBoxStep ops scale s t N r) = slBoxVal K ops scale t r.program N ∧
      (rfVal K (slBoxStep ops scale s t N r)).tgt = (K.detached t r.program N).tgt := by
  set n := r.exprs.length with hn
  set pw := r.program.length with hpw
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set e₀ : ENode := .fixed (ops.baseTag N) [] [pw]
  set e₁ : ENode := .detached t N
  set e₂ : ENode := .scalar (scale N) (n + 1)
  set e₃ : ENode := .apply (n + 2) n
  have hrf : slBoxStep ops scale s t N r = (r₁.pushExprs [e₀, e₁, e₂, e₃],
      ⟨n + 3, if s then some N else none, if s then none else some N, n + 2⟩) := rfl
  have hl₁ : r₁.exprs.length = n := rfl
  have hwN : r₁.program.word pw = [K.wire N] := by
    show (r.program ++ [_]).word r.program.length = _
    rw [word_snoc]; rfl
  have hdet : K.detached t r₁.program N = K.detached t r.program N := hK t r.program _ N hB ht
  set r₂ := r₁.pushExprs [e₀, e₁, e₂, e₃] with hr₂
  have v₀ : nodeValue K r₂ n = K.fixedVal (ops.baseTag N) [] [K.wire N] := by
    have := nodeValue_pushExprs_mid K r₁ [] e₀ [e₁, e₂, e₃]
    simp only [List.nil_append, List.length_nil, Nat.add_zero, hl₁] at this
    rw [hr₂, this]
    simp [e₀, ENode.value, legWord, hwN, RecordKit.fixedVal]
  have v₁ : nodeValue K r₂ (n + 1) = K.detached t r.program N := by
    have := nodeValue_pushExprs_mid K r₁ [e₀] e₁ [e₂, e₃]
    simp only [List.singleton_append, List.length_singleton, hl₁] at this
    rw [hr₂, this]
    simp only [e₁, ENode.value]; exact hdet
  have v₂ : nodeValue K r₂ (n + 2) = NVal.smul (K.const (scale N)) (K.detached t r.program N) := by
    have := nodeValue_pushExprs_mid K r₁ [e₀, e₁] e₂ [e₃]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hl₁] at this
    rw [hr₂, show n + 2 = n + (0 + 1 + 1) by omega, this]
    simp only [e₂, ENode.value]
    congr 1
    exact (nodeValue_pushExprs_prefix K r₁ [e₀, e₁] [e₂, e₃] (i := n + 1) (by simp [hl₁])).symm.trans v₁
  have v₃ : nodeValue K r₂ (n + 3) = slBoxVal K ops scale t r.program N := by
    have := nodeValue_pushExprs_mid K r₁ [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hl₁] at this
    rw [hr₂, show n + 3 = n + (0 + 1 + 1 + 1) by omega, this]
    simp only [e₃, ENode.value, slBoxVal]
    have a := nodeValue_pushExprs_prefix K r₁ [e₀, e₁, e₂] [e₃] (i := n) (by simp [hl₁])
    have b := nodeValue_pushExprs_prefix K r₁ [e₀, e₁, e₂] [e₃] (i := n + 2) (by simp [hl₁])
    rw [← a, ← b]
    exact congrArg₂ _ v₀ v₂
  have hR : OptBank bank true (if s then some N else none) := by
    intro b hb; cases s <;> simp at hb; subst hb; exact hN
  have hL : OptBank bank false (if s then none else some N) := by
    intro b hb; cases s <;> simp at hb; subst hb; exact hN
  have a2 : (K.base N).tgt = [K.wire N] := ops.base_tgt s N hN
  have a1 : (K.base N).src = [] := ops.base_src s N hN
  have bt : (K.baseOf (if s then some N else none) (if s then none else some N)).tgt = [K.wire N] := by
    cases s <;> simp [RecordKit.baseOf, NVal.tensor, NVal.unit, optBase, a2]
  have bf : ∀ o, Valid K.A.dim [K.wire N] o →
      (K.baseOf (if s then some N else none) (if s then none else some N)).f o [] = (K.base N).f o [] := by
    intro o ho
    have hl : o.length = 1 := by have := ho.length_eq; simpa using this.symm
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    cases s
    · simp [RecordKit.baseOf, NVal.tensor, NVal.unit, optBase, a1]
    · simp [RecordKit.baseOf, NVal.tensor, NVal.unit, a1, a2]
  rw [hrf]
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hR, hL, ?_, ?_⟩, ⟨⟨_, rfl⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩, v₃, ?_⟩
  · rw [Record.pushExprs_program]
    exact backward_snoc hB (fun _ _ h => by cases h) (fun _ h => by cases h)
  · intro e he
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    have hlt : pw < r₁.program.length := by simp [hr₁, hpw]
    rcases List.mem_append.mp he with he | he
    · exact ENode.nodesBelow_mono (by simp [hr₁]; omega) e (hbelow e he)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine ⟨by simp, ?_⟩
        intro p hp; simp at hp; subst hp; exact hlt
      · exact RTree.nodesBelow_le (by simp [hr₁]; omega) t ht
      · trivial
      · trivial
  · intro i hi
    rw [Record.pushExprs_program] at hi ⊢
    simp only [hr₁, List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [WordProgram.word_append _ _ hi]; exact hon i hi
    · rw [hwN]; intro x hx; simp at hx; subst hx; exact hbl s N hN
  · intro i hi
    rw [Record.pushExprs_program] at hi ⊢
    simp only [hr₁, List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [WordProgram.word_append _ _ hi]; exact hne i hi
    · rw [hwN]; simp
  · show n + 3 < r₂.exprs.length
    rw [hr₂, Record.pushExprs_length, hl₁]; simp
  · show n + 2 < r₂.exprs.length
    rw [hr₂, Record.pushExprs_length, hl₁]; simp
  · show (nodeValue K r₂ (n + 2)).src = _
    rw [v₂, bt]; exact hsrc
  · show ∀ o, Valid K.A.dim (nodeValue K r₂ (n + 3)).tgt o →
      (nodeValue K r₂ (n + 3)).f o [] = (NVal.comp K.A.dim (K.baseOf _ _) (nodeValue K r₂ (n + 2))).f o []
    intro o _
    rw [v₃, v₂]
    unfold slBoxVal
    have hs' : (NVal.smul (K.const (scale N)) (K.detached t r.program N)).src = [K.wire N] := hsrc
    rw [NVal.comp_f (by rw [hs']; rfl), NVal.comp_f (by rw [bt, hs'])]
    rw [show (K.fixedVal (ops.baseTag N) [] [K.wire N]).tgt = [K.wire N] from rfl, bt]
    refine sumOver_congr K.A.dim [K.wire N] fun m hm => ?_
    rw [bf m hm, ← ops.base_fixed s N hN m [] hm List.Forall₂.nil]
  · intro s'
    rw [v₂]; exact hnat s'
  · show (nodeValue K r₂ (n + 2)).tgt = (nodeValue K r₂ (n + 3)).tgt
    rw [v₂, v₃]; rfl
  · show Gen (nodeValue K r₂ (n + 2)); rw [v₂]; exact hgen
  · show (nodeValue K r₂ (n + 3)).tgt = _
    rw [v₃]; rfl

/-- The value of the box of a closed tree with no legs: the number `n` on the empty string. -/
def slUnitVal (K : RecordKit) (ops : KitFormOps K Kt letters bank Gen) : NVal :=
  NVal.smul (K.const ops.qConst) (K.fixedVal ops.unitTag [] [])

/-- The value of the box of a closed tree (`slBoxOf`). -/
def slBoxOfVal (K : RecordKit) (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (t : RTree)
    (ws : WordProgram) (N : ℕ) : NVal :=
  if t.isEmptyEquality then slUnitVal K ops else slBoxVal K ops scale t ws N

/-- **The box of a closed tree with no legs** (`slUnitBox`): the number `n` with its form on no wires is in the
pipeline; the record extends. -/
theorem slUnitBox_spec (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    {r : Record} (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) :
    PipeOK K Kt letters bank Gen (slUnitBox ops r) ∧ r.Extends (slUnitBox ops r).1 ∧
      rfVal K (slUnitBox ops r) = slUnitVal K ops ∧ (rfVal K (slUnitBox ops r)).tgt = [] := by
  set n := r.exprs.length with hn
  set e₀ : ENode := .fixed ops.unitTag [] []
  set e₁ : ENode := .scalar ops.qConst n
  set e₂ : ENode := .fixed ops.unitTag [] []
  set e₃ : ENode := .scalar ops.qConst (n + 2)
  have hrf : slUnitBox ops r = (r.pushExprs [e₀, e₁, e₂, e₃], ⟨n + 3, none, none, n + 1⟩) := rfl
  set r₂ := r.pushExprs [e₀, e₁, e₂, e₃] with hr₂
  have vf : ∀ j, j = 0 ∨ j = 2 → nodeValue K r₂ (n + j) = K.fixedVal ops.unitTag [] [] := by
    intro j hj
    rcases hj with rfl | rfl
    · have := nodeValue_pushExprs_mid K r [] e₀ [e₁, e₂, e₃]
      simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
      rw [Nat.add_zero, hr₂, this]; rfl
    · have := nodeValue_pushExprs_mid K r [e₀, e₁] e₂ [e₃]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
      rw [hr₂, show n + 2 = n + (0 + 1 + 1) by omega, this]; rfl
  have v₁ : nodeValue K r₂ (n + 1) = slUnitVal K ops := by
    have := nodeValue_pushExprs_mid K r [e₀] e₁ [e₂, e₃]
    simp only [List.singleton_append, List.length_singleton] at this
    rw [hr₂, this]
    simp only [e₁, ENode.value, slUnitVal]
    congr 1
    have := (nodeValue_pushExprs_prefix K r [e₀] [e₁, e₂, e₃] (i := n) (by simp [hn])).symm.trans (vf 0 (.inl rfl))
    simpa using this
  have v₃ : nodeValue K r₂ (n + 3) = slUnitVal K ops := by
    have := nodeValue_pushExprs_mid K r [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [hr₂, show n + 3 = n + (0 + 1 + 1 + 1) by omega, this]
    simp only [e₃, ENode.value, slUnitVal]
    congr 1
    have := (nodeValue_pushExprs_prefix K r [e₀, e₁, e₂] [e₃] (i := n + 2) (by simp [hn])).symm.trans (vf 2 (.inr rfl))
    simpa using this
  have uf : (K.fixedVal ops.unitTag [] []).f [] [] = 1 := ops.unit_fixed
  have hval : ∀ (dim : ℕ → ℕ) (o i : List ℕ), Valid dim [] o → Valid dim [] i →
      (slUnitVal K ops).f o i = (NVal.smul (K.const ops.qConst) (identVal [])).f o i := by
    intro dim o i ho hi
    cases ho; cases hi
    simp [slUnitVal, NVal.smul, identVal, uf]
  rw [hrf]
  have hR₀ : OptBank bank true none := fun b hb => by simp at hb
  have hL₀ : OptBank bank false none := fun b hb => by simp at hb
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hR₀, hL₀, ?_, ?_⟩,
    ⟨⟨[], by simp [hr₂, Record.pushExprs_program]⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩, v₃,
    by show (nodeValue K r₂ (n + 3)).tgt = []; rw [v₃]; rfl⟩
  · rw [Record.pushExprs_program]; exact hB
  · intro e he
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact hbelow e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [ENode.NodesBelow, e₀, e₁, e₂, e₃]
  · rw [Record.pushExprs_program]; exact hon
  · rw [Record.pushExprs_program]; exact hne
  · show n + 3 < r₂.exprs.length
    rw [hr₂, Record.pushExprs_length]; simp [hn]
  · show n + 1 < r₂.exprs.length
    rw [hr₂, Record.pushExprs_length]; simp [hn]
  · show (nodeValue K r₂ (n + 1)).src = _
    rw [v₁]; simp [slUnitVal, NVal.smul, RecordKit.fixedVal, RecordKit.baseOf, NVal.tensor, NVal.unit]
  · show ∀ o, Valid K.A.dim (nodeValue K r₂ (n + 3)).tgt o →
      (nodeValue K r₂ (n + 3)).f o [] = (NVal.comp K.A.dim (K.baseOf none none) (nodeValue K r₂ (n + 1))).f o []
    intro o ho
    rw [v₃, v₁] at *
    have ho' : o = [] := by cases ho; rfl
    subst ho'
    rw [NVal.comp_f (by simp [slUnitVal, NVal.smul, RecordKit.fixedVal, RecordKit.baseOf, NVal.tensor, NVal.unit])]
    simp [sumOver, RecordKit.baseOf, NVal.tensor, NVal.unit]
  · intro s'
    rw [v₁]
    have hn₀ : NaturalVal Kt (NVal.smul (K.const ops.qConst) (identVal [])) := natural_smul _ (natural_ident [])
    exact IsNaturalMap.congr_valid (fun y x hy hx => (hval _ y x hy hx).symm) (hn₀ s')
  · show (nodeValue K r₂ (n + 1)).tgt = (nodeValue K r₂ (n + 3)).tgt
    rw [v₁, v₃]
  · show Gen (nodeValue K r₂ (n + 1))
    rw [v₁]
    have g₀ : Gen (K.fixedVal ops.unitTag [] []) :=
      M.congr (A := identVal []) rfl rfl (fun o i ho hi => by cases ho; cases hi; simp [identVal, uf])
        (M.ident [] (fun _ h => by cases h))
    exact M.smul _ g₀

/-- **The box of a closed tree** (`slBoxOf`): the number `n` when its normal form has no legs, otherwise the box of
`slBoxStep_spec`; it is in the pipeline on the string of the map `φ_ψ` of the tree, with the value `slBoxOfVal`. -/
theorem slBoxOf_spec (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    {r : Record} (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hne : ∀ p < r.program.length, r.program.word p ≠ []) (ht : t.NodesBelow r.program.length)
    (hN : bank s N) (hsrc : (K.detached t r.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t r.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t r.program N)))
    (hU : t.isEmptyEquality = true → (K.detached t r.program N).tgt = []) :
    PipeOK K Kt letters bank Gen (slBoxOf ops scale s t N r) ∧ r.Extends (slBoxOf ops scale s t N r).1 ∧
      rfVal K (slBoxOf ops scale s t N r) = slBoxOfVal K ops scale t r.program N ∧
      (rfVal K (slBoxOf ops scale s t N r)).tgt = (K.detached t r.program N).tgt := by
  unfold slBoxOf slBoxOfVal
  by_cases hu : t.isEmptyEquality = true
  · rw [if_pos hu, if_pos hu]
    obtain ⟨a, b, c, d⟩ := slUnitBox_spec ops M hB hbelow hon hne
    exact ⟨a, b, c, by rw [d, hU hu]⟩
  · rw [if_neg hu, if_neg hu]
    exact slBoxStep_spec hK ops hbl scale s t N hB hbelow hon hne ht hN hsrc hnat hgen

/-! ## The juxtaposition with the box -/

theorem slWireNodes_eq (K : RecordKit) (ws : List ℕ) : slWireNodes K ws = mgWireNodes K ws := rfl
theorem slOptWires_eq (R L : Option ℕ) : slOptWires R L = optWires R L := rfl

/-- **The juxtaposition of a node with a box** (`slJuxtStep`): two nodes with their forms in the pipeline on one
record give the node of their tensor product with its form in the pipeline, on the two strings one after the other;
the record extends. -/
theorem slJuxtStep_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record}
    {f₁ f₂ : BVForm} (h₁ : PipeOK K Kt letters bank Gen (r, f₁)) (h₂ : PipeOK K Kt letters bank Gen (r, f₂)) :
    PipeOK K Kt letters bank Gen (slJuxtStep ops f₂ (r, f₁)) ∧ r.Extends (slJuxtStep ops f₂ (r, f₁)).1 ∧
      rfVal K (slJuxtStep ops f₂ (r, f₁)) = (nodeValue K r f₁.node).tensor (nodeValue K r f₂.node) := by
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left with hR
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left with hL
  set tag := ops.gatherTag f₁.right f₁.left f₂.right f₂.left with htag
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left with hci
  set src := optWires R L with hsrc
  set tgt := optWires f₁.right f₁.left ++ optWires f₂.right f₂.left with htgt
  set n₀ := r.program.length with hn₀
  set g := r.exprs.length with hg
  set eF : ENode := .fixedMap tag ((List.range src.length).map (n₀ + ·))
    ((List.range tgt.length).map (n₀ + src.length + ·)) with heF
  set r₁ : Record := { r with program := r.program ++ mgWireNodes K (src ++ tgt) } with hr₁
  set r₁' := r₁.pushExpr eF with hr₁'
  set es := juxtNodes (g + 1) f₁ f₂ g ci with hes
  set r₂ := r₁'.pushExprs es with hr₂
  have hrf : slJuxtStep ops f₂ (r, f₁) = (r₂, ⟨g + 4, R, L, g + 3⟩) := rfl
  have hR₁ := h₁.right
  have hL₁ := h₁.left
  have hR₂ := h₂.right
  have hL₂ := h₂.left
  simp only at hR₁ hL₁ hR₂ hL₂
  have bR := ops.gather_bankR _ _ _ _ hR₁ hL₁ hR₂ hL₂
  have bL := ops.gather_bankL _ _ _ _ hR₁ hL₁ hR₂ hL₂
  have hwires : ∀ b ∈ src ++ tgt, ∃ s, bank s b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases mem_optWires hb with hb | hb
      · exact ⟨true, bR b hb⟩
      · exact ⟨false, bL b hb⟩
    · rcases List.mem_append.mp hb with hb | hb
      · rcases mem_optWires hb with hb | hb
        · exact ⟨true, hR₁ b hb⟩
        · exact ⟨false, hL₁ b hb⟩
      · rcases mem_optWires hb with hb | hb
        · exact ⟨true, hR₂ b hb⟩
        · exact ⟨false, hL₂ b hb⟩
  have hB : Backward r.program := h₁.backward
  have hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length := h₁.below
  have hext₁ : r.Extends r₁ := ⟨⟨_, rfl⟩, ⟨[], by simp [hr₁]⟩⟩
  have keep₁ : ∀ i < g, nodeValue K r₁ i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hext₁ hB hbelow i hi
  have l₁ : r₁.exprs.length = g := rfl
  have l₁' : r₁'.exprs.length = g + 1 := by simp [hr₁', l₁]
  have keep₁' : ∀ i < g, nodeValue K r₁' i = nodeValue K r i := fun i hi => by
    rw [hr₁', nodeValue_pushExpr_lt K r₁ eF (by rw [l₁]; exact hi), keep₁ i hi]
  have hsw : legWord r₁.program ((List.range src.length).map (n₀ + ·)) = K.baseWordOf R L := by
    have := legWord_range_wireNodes K src r.program (mgWireNodes K tgt)
    rw [baseWordOf_optWires_mg, ← this]
    simp [hr₁, mgWireNodes, hn₀]
  have htw : legWord r₁.program ((List.range tgt.length).map (n₀ + src.length + ·)) =
      K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left := by
    have := legWord_range_wireNodes K tgt (r.program ++ mgWireNodes K src) []
    rw [baseWordOf_optWires_mg, baseWordOf_optWires_mg, ← List.map_append]
    rw [← this]
    simp [hr₁, mgWireNodes, hn₀]
  have vg : nodeValue K r₁' g = K.fixedVal tag (K.baseWordOf R L)
      (K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left) := by
    rw [show g = r₁.exprs.length from rfl, hr₁', nodeValue_pushExpr_last]
    simp only [heF, ENode.value, hsw, htw, RecordKit.fixedVal]
  have hn₁ : f₁.node < g := h₁.sound.1
  have hm₁ : f₁.map < g := h₁.sound.2.1
  have hn₂ : f₂.node < g := h₂.sound.1
  have hm₂ : f₂.map < g := h₂.sound.2.1
  have hf₁' : r₁'.FormSoundAt K Kt f₁ := by
    refine ⟨by rw [l₁']; omega, by rw [l₁']; omega, ?_⟩
    rw [keep₁' _ hn₁, keep₁' _ hm₁]; exact h₁.sound.2.2
  have hf₂' : r₁'.FormSoundAt K Kt f₂ := by
    refine ⟨by rw [l₁']; omega, by rw [l₁']; omega, ?_⟩
    rw [keep₁' _ hn₂, keep₁' _ hm₂]; exact h₂.sound.2.2
  have bshape := baseOf_shape_mg ops bR bL
  have b₁shape := baseOf_shape_mg ops hR₁ hL₁
  have b₂shape := baseOf_shape_mg ops hR₂ hL₂
  have mt₁ : (nodeValue K r f₁.map).tgt = (nodeValue K r f₁.node).tgt := h₁.mapTgt
  have mt₂ : (nodeValue K r f₂.map).tgt = (nodeValue K r f₂.node).tgt := h₂.mapTgt
  have key := formSound_juxt hdim hf₁' hf₂' (g := g) (ci := ci) (by rw [l₁']; omega) (R := R) (L := L)
    (ops.gatherC_ne _ _ _ _ hR₁ hL₁ hR₂ hL₂)
    (ops.gather_const _ _ _ _ hR₁ hL₁ hR₂ hL₂)
    (by rw [keep₁' _ hn₁, keep₁' _ hm₁]; exact mt₁.symm)
    (by rw [keep₁' _ hn₂, keep₁' _ hm₂]; exact mt₂.symm)
    (by rw [vg, keep₁' _ hm₁, keep₁' _ hm₂, h₁.sound.2.2.1, h₂.sound.2.2.1, b₁shape.2, b₂shape.2]; rfl)
    (by rw [vg, bshape.2]; rfl) bshape.1
    (by rw [vg]; exact ops.gather_sends _ _ _ _ hR₁ hL₁ hR₂ hL₂)
    (by rw [vg]; exact ops.gather_natural _ _ _ _ hR₁ hL₁ hR₂ hL₂)
  rw [l₁'] at key
  set e₀ : ENode := .mtensor f₁.map f₂.map
  set e₁ : ENode := .mcomp g (g + 1)
  set e₂ : ENode := .scalar ci (g + 1 + 1)
  set e₃ : ENode := .juxt f₁.node f₂.node
  have hesl : es = [e₀, e₁, e₂, e₃] := rfl
  have v₃ : nodeValue K r₂ (g + 4) = (nodeValue K r f₁.node).tensor (nodeValue K r f₂.node) := by
    have := nodeValue_pushExprs_mid K r₁' [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, l₁'] at this
    rw [hr₂, hesl, show g + 4 = g + 1 + (0 + 1 + 1 + 1) by omega, this]
    show (nodeValue K (r₁'.pushExprs [e₀, e₁, e₂]) f₁.node).tensor (nodeValue K (r₁'.pushExprs [e₀, e₁, e₂]) f₂.node) = _
    rw [nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega), nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega),
      keep₁' _ hn₁, keep₁' _ hn₂]
  have v₂ : nodeValue K r₂ (g + 3) = NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K r₁' g)
      ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map))) := by
    have p₂ : nodeValue K r₂ (g + 3) = nodeValue K (r₁'.pushExprs [e₀, e₁, e₂]) (g + 3) := by
      rw [hr₂, hesl, show [e₀, e₁, e₂, e₃] = [e₀, e₁, e₂] ++ [e₃] from rfl]
      exact nodeValue_pushExprs_prefix K r₁' _ _ (by rw [l₁']; simp)
    have m₂ := nodeValue_pushExprs_mid K r₁' [e₀, e₁] e₂ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, l₁'] at m₂
    rw [p₂, show g + 3 = g + 1 + (0 + 1 + 1) by omega, m₂]
    show NVal.smul (K.const ci) (nodeValue K (r₁'.pushExprs [e₀, e₁]) (g + 1 + 1)) = _
    have m₁ := nodeValue_pushExprs_mid K r₁' [e₀] e₁ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, l₁'] at m₁
    rw [show g + 1 + 1 = g + 1 + (0 + 1) by omega, m₁]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K (r₁'.pushExprs [e₀]) g)
      (nodeValue K (r₁'.pushExprs [e₀]) (g + 1))) = _
    have m₀ := nodeValue_pushExprs_mid K r₁' [] e₀ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero, l₁'] at m₀
    rw [m₀, nodeValue_pushExprs_lt K r₁' _ (by rw [l₁']; omega)]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K r₁' g)
      ((nodeValue K r₁' f₁.map).tensor (nodeValue K r₁' f₂.map))) = _
    rw [keep₁' _ hm₁, keep₁' _ hm₂]
  have hp₂ : r₂.program = r.program ++ mgWireNodes K (src ++ tgt) := by
    rw [hr₂, Record.pushExprs_program]; rfl
  have he₂ : r₂.exprs = r.exprs ++ (eF :: es) := by
    rw [hr₂, Record.pushExprs_exprs]; simp [hr₁', Record.pushExpr, hr₁]
  have hon₂ : ProgAll (MagicBlocks.OnWord letters) (r.program ++ mgWireNodes K (src ++ tgt)) :=
    progAll_wireNodes h₁.on K _ fun b hb => by
      obtain ⟨s, hs⟩ := hwires b hb
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hbl s b hs
  have hne₂ : ProgAll (fun W => W ≠ []) (r.program ++ mgWireNodes K (src ++ tgt)) :=
    progAll_wireNodes (P := fun W => W ≠ []) h₁.ne K _ fun _ _ => by simp
  have hbelowF : eF.NodesBelow (r.program ++ mgWireNodes K (src ++ tgt)).length := by
    have hl : (r.program ++ mgWireNodes K (src ++ tgt)).length = n₀ + src.length + tgt.length := by
      simp [mgWireNodes, hn₀]; omega
    rw [hl]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨a, ha, rfl⟩ := hp; omega
    · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨a, ha, rfl⟩ := hp; omega
  rw [hrf]
  refine ⟨⟨?_, fun e he => ?_, ?_, ?_, key, bR, bL, ?_, ?_⟩, ⟨⟨_, hp₂⟩, ⟨_, he₂⟩⟩, v₃⟩
  · rw [hp₂]; exact backward_append_wireNodes hB K _
  · show e.NodesBelow r₂.program.length
    rw [hp₂]
    have he' : e ∈ r.exprs ++ (eF :: es) := by rw [← he₂]; exact he
    rcases List.mem_append.mp he' with he | he
    · exact ENode.nodesBelow_mono (by simp) e (hbelow e he)
    · simp only [List.mem_cons, hesl, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hbelowF
      all_goals trivial
  · show ∀ p < r₂.program.length, _; rw [hp₂]; exact hon₂
  · show ∀ p < r₂.program.length, _; rw [hp₂]; exact hne₂
  · show (nodeValue K r₂ (g + 3)).tgt = (nodeValue K r₂ (g + 4)).tgt
    rw [v₂, v₃]
    simp only [NVal.smul, NVal.comp, NVal.tensor, mt₁, mt₂]
  · show Gen (nodeValue K r₂ (g + 3))
    rw [v₂, vg]
    refine M.juxt _ ?_ ?_ h₁.gen h₂.gen
    · show K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left =
        (nodeValue K r f₁.map).src ++ (nodeValue K r f₂.map).src
      rw [h₁.sound.2.2.1, h₂.sound.2.2.1, b₁shape.2, b₂shape.2]
    · exact ops.gather_gen _ _ _ _ hR₁ hL₁ hR₂ hL₂

/-! ## The closings of the removed crossings -/

theorem Record.slItemFlag_pushExprs (r : Record) : ∀ es : List ENode, (r.pushExprs es).slItemFlag = r.slItemFlag
  | [] => rfl
  | e :: es => (Record.slItemFlag_pushExprs (r.pushExpr e) es).trans rfl

/-- The items before the first item of the key `key`, as nodes with passages. -/
def slBefore (fl : RItem → ℕ × Bool) (key : ℕ) (its : List RItem) : List (ℕ × Bool) :=
  (its.takeWhile fun it => decide (it.key ≠ key)).map fl

/-- The value after the closings of the removed crossings `cs` in a reading `its`. -/
def slStubVal (dim : ℕ → ℕ) (ws : WordProgram) (fl : RItem → ℕ × Bool) :
    List (ℕ × ℕ × Bool) → List RItem → NVal → NVal
  | [], _, V => V
  | (key, p, inv) :: rest, its, V =>
    slStubVal dim ws fl rest (its.filter fun it => decide (it.key ≠ key))
      (NVal.closeOut dim (itemsString ws (slBefore fl key its)).length (crossWord ws p inv).length V)

/-- **The removed crossings fit the string**: each finds, after the strings of the items before its key, the near
side of its crossing and then its far side. -/
def SlStubFit (ws : WordProgram) (fl : RItem → ℕ × Bool) : List (ℕ × ℕ × Bool) → List RItem → Word → Prop
  | [], _, _ => True
  | (key, p, inv) :: rest, its, W => p < ws.length ∧ ∃ Y₂, W = itemsString ws (slBefore fl key its) ++
      (slCupWord ws p inv ++ Y₂) ∧
      SlStubFit ws fl rest (its.filter fun it => decide (it.key ≠ key)) (itemsString ws (slBefore fl key its) ++ Y₂)

theorem slStubVal_grow (dim : ℕ → ℕ) (ws more : WordProgram) (fl : RItem → ℕ × Bool) :
    ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (V : NVal), (∀ c ∈ cs, c.2.1 < ws.length) →
      (∀ it ∈ its, (fl it).1 < ws.length) →
      slStubVal dim (ws ++ more) fl cs its V = slStubVal dim ws fl cs its V
  | [], _, _, _, _ => rfl
  | (key, p, inv) :: rest, its, V, hc, hi => by
    simp only [slStubVal]
    have hb : ∀ x ∈ slBefore fl key its, x.1 < ws.length := by
      intro x hx
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      exact hi it (List.takeWhile_subset _ hit)
    rw [itemsString_grow_sl ws more _ hb, crossWord_grow_sl ws more (hc _ List.mem_cons_self)]
    exact slStubVal_grow dim ws more fl rest _ _ (fun c h => hc c (List.mem_cons_of_mem _ h))
      fun it h => hi it (List.mem_of_mem_filter h)

theorem slStubFit_grow (ws more : WordProgram) (fl : RItem → ℕ × Bool) :
    ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (W : Word), (∀ it ∈ its, (fl it).1 < ws.length) →
      SlStubFit ws fl cs its W → SlStubFit (ws ++ more) fl cs its W
  | [], _, _, _, _ => trivial
  | (key, p, inv) :: rest, its, W, hi, ⟨hp, Y₂, hW, hr⟩ => by
    have hb : ∀ x ∈ slBefore fl key its, x.1 < ws.length := by
      intro x hx
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      exact hi it (List.takeWhile_subset _ hit)
    refine ⟨by simp; omega, Y₂, ?_, ?_⟩
    · rw [itemsString_grow_sl ws more _ hb]; simp only [slCupWord]; rw [crossWord_grow_sl ws more hp]; exact hW
    · rw [itemsString_grow_sl ws more _ hb]
      exact slStubFit_grow ws more fl rest _ _ (fun it h => hi it (List.mem_of_mem_filter h)) hr

theorem slStubFit_nodes (ws : WordProgram) (fl : RItem → ℕ × Bool) :
    ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (W : Word), SlStubFit ws fl cs its W → ∀ c ∈ cs, c.2.1 < ws.length
  | [], _, _, _ => by simp
  | (key, p, inv) :: rest, its, W, ⟨hp, Y₂, _, hr⟩ => by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp
    · exact slStubFit_nodes ws fl rest _ _ hr c hc

/-- **The closings of the removed crossings** (`slStubCloses`): when each removed crossing finds its two sides next
to each other after the strings of the items before its key, the pipeline goes on with the closed node
(`slStubVal`), the items of the closed crossings dropped from the reading; the record extends. -/
theorem slStubCloses_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) :
    ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm}, PipeOK K Kt letters bank Gen rf →
      (∀ it ∈ its, (rf.1.slItemFlag it).1 < rf.1.program.length) →
      SlStubFit rf.1.program rf.1.slItemFlag cs its (rfVal K rf).tgt →
      PipeOK K Kt letters bank Gen ((slStubCloses cs its rf).1, (slStubCloses cs its rf).2.1) ∧
        rf.1.Extends (slStubCloses cs its rf).1 ∧
        nodeValue K (slStubCloses cs its rf).1 (slStubCloses cs its rf).2.1.node =
          slStubVal K.A.dim rf.1.program rf.1.slItemFlag cs its (rfVal K rf) ∧
        (slStubCloses cs its rf).2.2 = its.filter (fun it => decide (it.key ∉ cs.map Prod.fst)) ∧
        (slStubCloses cs its rf).1.slItemFlag = rf.1.slItemFlag
  | [], its, rf, h, _, _ => by
    refine ⟨h, Record.Extends.refl' _, rfl, ?_, rfl⟩
    simp [slStubCloses]
  | (key, p, inv) :: rest, its, rf, h, hits, ⟨hp, Y₂, hW, hfit⟩ => by
    obtain ⟨qB, qbelow, qon, qne, qlt, qw, ⟨more, hmore⟩, qv⟩ :=
      slNear_spec (letters := letters) hK h.backward h.below h.on h.ne hp inv
    set q := slNearNode rf.1.program p inv with hq
    set r₁ : Record := { rf.1 with program := q.2 } with hr₁
    set fl := rf.1.slItemFlag with hfl
    set B := itemsString rf.1.program (slBefore fl key its) with hBdef
    have hf₁ : r₁.FormSoundAt K Kt rf.2 := by
      obtain ⟨hn, hm, hs, hf⟩ := h.sound
      exact ⟨hn, hm, by rw [qv, qv]; exact ⟨hs, hf⟩⟩
    have hw₁ : r₁.program.word q.1 = WordNode.dualWord (crossWord rf.1.program p inv) := qw
    have hv₁ : (nodeValue K r₁ rf.2.node).tgt = B ++
        ((r₁.program.word q.1 ++ WordNode.dualWord (r₁.program.word q.1)) ++ Y₂) := by
      rw [qv, hw₁, dualWord_dualWord]; exact hW
    have hk : B.length = slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it) := rfl
    obtain ⟨hcs, hsnd, hvn, hvm, htn, htm, hgen⟩ := formSound_closeStep hdim PL hf₁ hk (qon q.1 qlt) hv₁
      (by rw [qv, qv]; exact h.mapTgt)
    set rf₂ := closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) q.1 (r₁, rf.2) with hrf₂
    have hp₂ : rf₂.1.program = q.2 := by rw [hcs, Record.pushExprs_program]
    have hfl₂ : rf₂.1.slItemFlag = fl := by rw [hcs, Record.slItemFlag_pushExprs]; rfl
    have h₂ : PipeOK K Kt letters bank Gen rf₂ := by
      refine ⟨by rw [hp₂]; exact qB, ?_, by rw [hp₂]; exact qon, by rw [hp₂]; exact qne, hsnd, h.right, h.left,
        htm, hgen M (by rw [qv]; exact h.gen)⟩
      intro e he
      rw [hp₂]
      rw [hcs, Record.pushExprs_exprs] at he
      rcases List.mem_append.mp he with he | he
      · exact qbelow e he
      · simp only [closeNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact qlt
    have he₂ : rf.1.Extends rf₂.1 := ⟨⟨more, by rw [hp₂, hmore]⟩, ⟨_, by rw [hcs, Record.pushExprs_exprs]⟩⟩
    have hits₂ : ∀ it ∈ its.filter (fun it => decide (it.key ≠ key)), (rf₂.1.slItemFlag it).1 < rf₂.1.program.length := by
      intro it hit
      rw [hfl₂, hp₂, hmore, List.length_append]
      have := hits it (List.mem_of_mem_filter hit); omega
    have ht₂ : (rfVal K rf₂).tgt = B ++ Y₂ := by
      show (nodeValue K rf₂.1 rf₂.2.node).tgt = _
      exact htn
    have hfit₂ : SlStubFit rf₂.1.program rf₂.1.slItemFlag rest (its.filter fun it => decide (it.key ≠ key))
        (rfVal K rf₂).tgt := by
      rw [ht₂, hfl₂, hp₂, hmore]
      exact slStubFit_grow _ _ _ rest _ _ (fun it hit => hits it (List.mem_of_mem_filter hit)) hfit
    obtain ⟨h₃, he₃, hval₃, hits₃, hfl₃⟩ := slStubCloses_spec hK hdim PL M rest _ h₂ hits₂ hfit₂
    simp only [slStubCloses]
    refine ⟨h₃, Record.Extends.trans' he₂ he₃, ?_, ?_, hfl₃.trans hfl₂⟩
    · rw [hval₃, hfl₂, hp₂, hmore, slStubVal_grow _ _ _ _ rest _ _ (fun c hc => slStubFit_nodes _ _ rest _ _ hfit c hc)
        (fun it hit => hits it (List.mem_of_mem_filter hit))]
      show slStubVal K.A.dim rf.1.program fl rest _ (nodeValue K rf₂.1 rf₂.2.node) = _
      rw [hvn, qv, show (r₁.program.word q.1).length = (crossWord rf.1.program p inv).length by
        rw [hw₁, length_dualWord']]
      rfl
    · rw [hits₃, List.filter_filter]
      congr 1
      funext it
      by_cases h1 : it.key = key <;> simp [h1]

/-! ## The retirement of a closed tree -/

/-- A node with a form in the pipeline stays so in an extension of its record that is in the pipeline. -/
theorem PipeOK.lift (hK : K.DetachedLocal) {r r' : Record} {f g : BVForm} (h : PipeOK K Kt letters bank Gen (r, f))
    (h' : PipeOK K Kt letters bank Gen (r', g)) (he : r.Extends r') : PipeOK K Kt letters bank Gen (r', f) := by
  have keep := keep_of_extends (K := K) hK he h.backward h.below
  obtain ⟨hn, hm, hs, hf⟩ := h.sound
  have hl : r.exprs.length ≤ r'.exprs.length := by
    obtain ⟨new, hnew⟩ := he.exprs; rw [hnew, List.length_append]; omega
  refine ⟨h'.backward, h'.below, h'.on, h'.ne, ⟨by simp at hn ⊢; omega, by simp at hm ⊢; omega, ?_⟩, h.right,
    h.left, ?_, ?_⟩
  · show (nodeValue K r' f.map).src = _ ∧ FormOf K.A.dim Kt (nodeValue K r' f.node) _ (nodeValue K r' f.map)
    rw [keep _ hn, keep _ hm]; exact ⟨hs, hf⟩
  · show (nodeValue K r' f.map).tgt = (nodeValue K r' f.node).tgt
    rw [keep _ hn, keep _ hm]; exact h.mapTgt
  · show Gen (nodeValue K r' f.map)
    rw [keep _ hm]; exact h.gen

/-! ## The regrouping of a box -/

theorem nodeValue_pushExprs_old (K : RecordKit) (r : Record) (es : List ENode) {i : ℕ} (hi : i < r.exprs.length) :
    nodeValue K (r.pushExprs es) i = nodeValue K r i := by
  have := nodeValue_pushExprs_prefix K r [] es (i := i) (by simpa using hi)
  rw [List.nil_append] at this
  exact this

/-- **A value that is the identity on the word `W`**, at index lists of the length of `W`. -/
def IdentOn (X : NVal) (W : Word) : Prop :=
  X.src = W ∧ X.tgt = W ∧ ∀ o i : List ℕ, o.length = W.length → i.length = W.length →
    X.f o i = if o = i then 1 else 0

theorem IdentOn.tensor {X Y : NVal} {W U : Word} (hX : IdentOn X W) (hY : IdentOn Y U) :
    IdentOn (X.tensor Y) (W ++ U) := by
  obtain ⟨xs, xt, xf⟩ := hX
  obtain ⟨ys, yt, yf⟩ := hY
  refine ⟨by simp [NVal.tensor, xs, ys], by simp [NVal.tensor, xt, yt], fun o i ho hi => ?_⟩
  simp only [NVal.tensor, xt, xs]
  rw [List.length_append] at ho hi
  rw [xf _ _ (by simp; omega) (by simp; omega), yf _ _ (by simp; omega) (by simp; omega)]
  have key : o = i ↔ o.take W.length = i.take W.length ∧ o.drop W.length = i.drop W.length := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩
      rw [← List.take_append_drop W.length o, ← List.take_append_drop W.length i, a, b]
  by_cases h₁ : o.take W.length = i.take W.length <;> by_cases h₂ : o.drop W.length = i.drop W.length <;>
    simp [h₁, h₂, key]

/-- **A map composed with an identity on its target** has its values at the valid index lists of its target. -/
theorem IdentOn.comp_f {dim : ℕ → ℕ} {A X : NVal} {W : Word} (hX : IdentOn X W) (hA : A.tgt = W) (o i : List ℕ)
    (ho : Valid dim W o) : (NVal.comp dim A X).f o i = A.f o i := by
  rw [NVal.comp_f (by rw [hA, hX.1]), hA]
  rw [← MagicBlocks.sumOver_delta dim W o ho (fun k => A.f k i)]
  refine sumOver_congr dim W fun k hk => ?_
  rw [hX.2.2 o k (valid_length ho) (valid_length hk)]

theorem nodesBelow_slIdents (b : ℕ) : ∀ (g : ℕ) (qs : List ℕ), (∀ q ∈ qs, q < b) → ∀ e ∈ slIdents g qs, e.NodesBelow b
  | _, [], _, e, he => by simp [slIdents] at he
  | _, [q], h, e, he => by
    simp only [slIdents, List.mem_singleton] at he
    subst he; exact h q (by simp)
  | g, q :: q' :: qs, h, e, he => by
    simp only [slIdents, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl
    · exact h q (by simp)
    · exact nodesBelow_slIdents b (g + 1) (q' :: qs) (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he
    · trivial

/-- **The identity chain written from the nodes `qs`** is the identity on the strings of the nodes. -/
theorem slIdents_value (K : RecordKit) (R : Record) : ∀ (qs : List ℕ) (pre post : List ENode), qs ≠ [] →
    IdentOn (nodeValue K (R.pushExprs (pre ++ slIdents (R.exprs.length + pre.length) qs ++ post))
      (R.exprs.length + pre.length + (slIdents (R.exprs.length + pre.length) qs).length - 1))
      (qs.flatMap R.program.word)
  | [], _, _, h => absurd rfl h
  | [q], pre, post, _ => by
    simp only [slIdents, List.length_singleton, Nat.add_sub_cancel]
    rw [show pre ++ [ENode.ident q] ++ post = pre ++ ENode.ident q :: post by simp, nodeValue_pushExprs_mid]
    simp only [ENode.value, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨rfl, rfl, fun o i _ _ => rfl⟩
  | q :: q' :: qs, pre, post, _ => by
    have ih := slIdents_value K R (q' :: qs) (pre ++ [ENode.ident q])
      (ENode.mtensor (R.exprs.length + pre.length) (R.exprs.length + pre.length +
        (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length) :: post) (by simp)
    have hg1 : R.exprs.length + (pre ++ [ENode.ident q]).length = R.exprs.length + pre.length + 1 := by simp; omega
    rw [hg1] at ih
    have hL : 0 < (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length := by
      rcases qs with _ | ⟨a, qs⟩ <;> simp [slIdents]
    have hlist : pre ++ slIdents (R.exprs.length + pre.length) (q :: q' :: qs) ++ post =
        (pre ++ [ENode.ident q] ++ slIdents (R.exprs.length + pre.length + 1) (q' :: qs)) ++
          ENode.mtensor (R.exprs.length + pre.length) (R.exprs.length + pre.length +
            (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length) :: post := by
      simp [slIdents]
    have hlen : (slIdents (R.exprs.length + pre.length) (q :: q' :: qs)).length =
        (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length + 2 := by
      simp [slIdents]
    rw [hlist, hlen, show R.exprs.length + pre.length + ((slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length + 2) - 1 =
      R.exprs.length + (pre ++ [ENode.ident q] ++ slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length by
        simp; omega, nodeValue_pushExprs_mid]
    simp only [ENode.value]
    have e₁ : nodeValue K (R.pushExprs (pre ++ [ENode.ident q] ++ slIdents (R.exprs.length + pre.length + 1) (q' :: qs)))
        (R.exprs.length + pre.length) = ⟨R.program.word q, R.program.word q, fun o i => if o = i then 1 else 0⟩ := by
      rw [List.append_assoc, ← List.append_assoc pre, nodeValue_pushExprs_prefix K R (pre ++ [ENode.ident q]) _ (by simp),
        nodeValue_pushExprs_mid K R pre (ENode.ident q) []]
      rfl
    have e₂ : nodeValue K (R.pushExprs (pre ++ [ENode.ident q] ++ slIdents (R.exprs.length + pre.length + 1) (q' :: qs)))
        (R.exprs.length + pre.length + (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length) =
        nodeValue K (R.pushExprs (pre ++ [ENode.ident q] ++ slIdents (R.exprs.length + pre.length + 1) (q' :: qs) ++
          ENode.mtensor (R.exprs.length + pre.length) (R.exprs.length + pre.length +
            (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length) :: post))
          (R.exprs.length + pre.length + 1 + (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length - 1) := by
      rw [show R.exprs.length + pre.length + 1 + (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length - 1 =
        R.exprs.length + pre.length + (slIdents (R.exprs.length + pre.length + 1) (q' :: qs)).length by omega]
      exact (nodeValue_pushExprs_prefix K R _ _ (by
        rw [List.length_append, List.length_append, List.length_singleton]; omega)).symm
    rw [e₁, e₂]
    have h₀ : IdentOn ⟨R.program.word q, R.program.word q, fun o i => if o = i then 1 else 0⟩ (R.program.word q) :=
      ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
    have := h₀.tensor ih
    simpa [List.flatMap_cons] using this

/-- **The nodes of the regrouping**: the program grows by the duals it needs, keeps its invariants and the values of
the expressions, and the nodes have the duals of the strings of the entries. -/
theorem slRegroupNodes_spec (hK : K.DetachedLocal) : ∀ (cs : List (ℕ × Bool)) {r : Record}, Backward r.program →
    (∀ e ∈ r.exprs, e.NodesBelow r.program.length) →
    (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
    (∀ p < r.program.length, r.program.word p ≠ []) → (∀ x ∈ cs, x.1 < r.program.length) →
    Backward (slRegroupNodes r.program cs).2 ∧
      (∀ e ∈ r.exprs, e.NodesBelow (slRegroupNodes r.program cs).2.length) ∧
      (∀ p < (slRegroupNodes r.program cs).2.length,
        MagicBlocks.OnWord letters ((slRegroupNodes r.program cs).2.word p)) ∧
      (∀ p < (slRegroupNodes r.program cs).2.length, (slRegroupNodes r.program cs).2.word p ≠ []) ∧
      (∀ q ∈ (slRegroupNodes r.program cs).1, q < (slRegroupNodes r.program cs).2.length) ∧
      (slRegroupNodes r.program cs).1.map (slRegroupNodes r.program cs).2.word =
        cs.map (fun x => WordNode.dualWord (crossWord r.program x.1 x.2)) ∧
      (∃ more, (slRegroupNodes r.program cs).2 = r.program ++ more) ∧
      ∀ i, nodeValue K { r with program := (slRegroupNodes r.program cs).2 } i = nodeValue K r i
  | [], r, hB, hb, hon, hne, _ =>
    ⟨hB, hb, hon, hne, by simp [slRegroupNodes], rfl, ⟨[], by simp [slRegroupNodes]⟩, fun i => rfl⟩
  | x :: xs, r, hB, hb, hon, hne, hcs => by
    obtain ⟨qB, qb, qon, qne, qlt, qw, ⟨m, hm⟩, qv⟩ :=
      slNear_spec (letters := letters) hK hB hb hon hne (hcs x (by simp)) x.2
    have hcs₁ : ∀ y ∈ xs, y.1 < (slNearNode r.program x.1 x.2).2.length := fun y hy => by
      rw [hm, List.length_append]; have := hcs y (List.mem_cons_of_mem _ hy); omega
    obtain ⟨B', b', on', ne', lt', w', ⟨m', hm'⟩, v'⟩ :=
      slRegroupNodes_spec hK xs (r := { r with program := (slNearNode r.program x.1 x.2).2 }) qB qb qon qne hcs₁
    have hm₂ : (slRegroupNodes (slNearNode r.program x.1 x.2).2 xs).2 = (slNearNode r.program x.1 x.2).2 ++ m' := hm'
    have w₂ : (slRegroupNodes (slNearNode r.program x.1 x.2).2 xs).1.map
        (slRegroupNodes (slNearNode r.program x.1 x.2).2 xs).2.word =
        xs.map (fun y => WordNode.dualWord (crossWord (slNearNode r.program x.1 x.2).2 y.1 y.2)) := w'
    have e : slRegroupNodes r.program (x :: xs) = ((slNearNode r.program x.1 x.2).1 ::
        (slRegroupNodes (slNearNode r.program x.1 x.2).2 xs).1,
        (slRegroupNodes (slNearNode r.program x.1 x.2).2 xs).2) := rfl
    rw [e]
    refine ⟨B', b', on', ne', ?_, ?_, ⟨m ++ m', by rw [hm₂, hm, List.append_assoc]⟩, fun i => ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hm₂, List.length_append]; omega
      · exact lt' p hp
    · simp only [List.map_cons]
      congr 1
      · rw [hm₂, WordProgram.word_append _ _ qlt, qw]
      · rw [w₂]
        refine List.map_congr_left fun y hy => ?_
        rw [hm, crossWord_grow_sl _ _ (hcs y (List.mem_cons_of_mem _ hy)) y.2]
    · exact (v' i).trans (qv i)

/-- **The regrouping of a box** (`slRegroup`): for a node with its form in the pipeline whose string is the string of
the duals of the entries `cs`, the regrouped node with its form is in the pipeline, on the same string, and it has the
values of the node at the valid index lists; the record extends. -/
theorem slRegroup_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (M : MapClosure K.A.dim letters Gen) (cs : List (ℕ × Bool))
    {rf : Record × BVForm} (h : PipeOK K Kt letters bank Gen rf) (hcs : ∀ x ∈ cs, x.1 < rf.1.program.length)
    (hT : (rfVal K rf).tgt = (cs.map fun x => WordNode.dualWord (crossWord rf.1.program x.1 x.2)).flatten) :
    PipeOK K Kt letters bank Gen (slRegroup cs rf) ∧ rf.1.Extends (slRegroup cs rf).1 ∧
      (rfVal K (slRegroup cs rf)).tgt = (rfVal K rf).tgt ∧
      ∀ o, Valid K.A.dim (rfVal K rf).tgt o → (rfVal K (slRegroup cs rf)).f o [] = (rfVal K rf).f o [] := by
  by_cases hc : cs = []
  · subst hc
    exact ⟨h, Record.Extends.refl' _, rfl, fun _ _ => rfl⟩
  obtain ⟨nB, nb, non, nne, nlt, nw, ⟨m, hm⟩, nv⟩ := slRegroupNodes_spec (letters := letters) hK cs h.backward h.below
    h.on h.ne hcs
  set nq := slRegroupNodes rf.1.program cs with hnq
  set r₁ : Record := { rf.1 with program := nq.2 } with hr₁
  set g := r₁.exprs.length with hg
  set I₁ := slIdents g nq.1 with hI₁
  set I₂ := slIdents (g + I₁.length) nq.1 with hI₂
  set e₁ : ENode := .mcomp rf.2.map (g + I₁.length - 1) with he₁
  set e₂ : ENode := .mcomp rf.2.node (g + I₁.length + I₂.length - 1) with he₂
  have hrf : slRegroup cs rf = (r₁.pushExprs (I₁ ++ I₂ ++ [e₁, e₂]),
      ⟨g + I₁.length + I₂.length + 1, rf.2.right, rf.2.left, g + I₁.length + I₂.length⟩) := by
    unfold slRegroup; rw [if_neg hc]
  set r₂ := r₁.pushExprs (I₁ ++ I₂ ++ [e₁, e₂]) with hr₂
  have hqne : nq.1 ≠ [] := by
    intro e
    have := congrArg List.length nw
    rw [e] at this; simp at this
    exact hc (List.eq_nil_of_length_eq_zero this.symm)
  -- the word of the identities
  have hW : nq.1.flatMap r₁.program.word = (rfVal K rf).tgt := by
    rw [hT, List.flatMap_def, ← nw]
  have hlg : g = rf.1.exprs.length := rfl
  have hn := h.sound.1
  have hmlt := h.sound.2.1
  -- the old nodes
  have hold : ∀ i < rf.1.exprs.length, nodeValue K r₂ i = nodeValue K rf.1 i := by
    intro i hi
    rw [hr₂, nodeValue_pushExprs_old K r₁ _ hi]
    exact nv i
  -- the identities
  have v₁ : IdentOn (nodeValue K r₂ (g + I₁.length - 1)) (rfVal K rf).tgt := by
    have := slIdents_value K r₁ nq.1 [] (I₂ ++ [e₁, e₂]) hqne
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [← hW, hr₂, show I₁ ++ I₂ ++ [e₁, e₂] = I₁ ++ (I₂ ++ [e₁, e₂]) by simp]
    exact this
  have v₂ : IdentOn (nodeValue K r₂ (g + I₁.length + I₂.length - 1)) (rfVal K rf).tgt := by
    have := slIdents_value K r₁ nq.1 I₁ [e₁, e₂] hqne
    rw [← hW, hr₂]
    exact this
  have hL₁ : 0 < I₁.length := by
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hqne
    rw [hI₁, e]; rcases l with _ | ⟨b, l⟩ <;> simp [slIdents]
  have hL₂ : 0 < I₂.length := by
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil hqne
    rw [hI₂, e]; rcases l with _ | ⟨b, l⟩ <;> simp [slIdents]
  have vm : nodeValue K r₂ (g + I₁.length + I₂.length) =
      NVal.comp K.A.dim (nodeValue K rf.1 rf.2.map) (nodeValue K r₂ (g + I₁.length - 1)) := by
    have := nodeValue_pushExprs_mid K r₁ (I₁ ++ I₂) e₁ [e₂]
    rw [show I₁ ++ I₂ ++ e₁ :: [e₂] = I₁ ++ I₂ ++ [e₁, e₂] from rfl, List.length_append] at this
    rw [hr₂, show g + I₁.length + I₂.length = r₁.exprs.length + (I₁.length + I₂.length) by omega, this]
    simp only [he₁, ENode.value]
    congr 1
    · rw [nodeValue_pushExprs_old K r₁ _ hmlt]; exact nv _
    · rw [← nodeValue_pushExprs_prefix K r₁ (I₁ ++ I₂) [e₁, e₂] (by simp; omega)]
  have vn : nodeValue K r₂ (g + I₁.length + I₂.length + 1) =
      NVal.comp K.A.dim (nodeValue K rf.1 rf.2.node) (nodeValue K r₂ (g + I₁.length + I₂.length - 1)) := by
    have := nodeValue_pushExprs_mid K r₁ (I₁ ++ I₂ ++ [e₁]) e₂ []
    rw [show I₁ ++ I₂ ++ [e₁] ++ [e₂] = I₁ ++ I₂ ++ [e₁, e₂] by simp] at this
    rw [hr₂, show g + I₁.length + I₂.length + 1 = r₁.exprs.length + (I₁ ++ I₂ ++ [e₁]).length by simp; omega, this]
    simp only [he₂, ENode.value]
    congr 1
    · rw [nodeValue_pushExprs_old K r₁ _ hn]; exact nv _
    · rw [← nodeValue_pushExprs_prefix K r₁ (I₁ ++ I₂ ++ [e₁]) [e₂] (by simp; omega),
        show I₁ ++ I₂ ++ [e₁] ++ [e₂] = I₁ ++ I₂ ++ [e₁, e₂] by simp]
  have mt : (nodeValue K rf.1 rf.2.map).tgt = (rfVal K rf).tgt := h.mapTgt
  have hext : rf.1.Extends r₂ := ⟨⟨m, by rw [hr₂, Record.pushExprs_program]; exact hm⟩,
    ⟨I₁ ++ I₂ ++ [e₁, e₂], by rw [hr₂, Record.pushExprs_exprs]⟩⟩
  have hval : ∀ o, Valid K.A.dim (rfVal K rf).tgt o →
      (nodeValue K r₂ (g + I₁.length + I₂.length + 1)).f o [] = (rfVal K rf).f o [] := by
    intro o ho
    rw [vn]; exact v₂.comp_f rfl o [] ho
  have hvm : ∀ o i, Valid K.A.dim (rfVal K rf).tgt o →
      (nodeValue K r₂ (g + I₁.length + I₂.length)).f o i = (nodeValue K rf.1 rf.2.map).f o i := by
    intro o i ho
    rw [vm]; exact v₁.comp_f mt o i ho
  rw [hrf]
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, h.right, h.left, ?_, ?_⟩, hext, ?_, hval⟩
  · rw [Record.pushExprs_program]; exact nB
  · intro e he
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact nb e he
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (he | he) | rfl | rfl
      · exact nodesBelow_slIdents _ _ _ nlt e he
      · exact nodesBelow_slIdents _ _ _ nlt e he
      · trivial
      · trivial
  · rw [Record.pushExprs_program]; exact non
  · rw [Record.pushExprs_program]; exact nne
  · show g + I₁.length + I₂.length + 1 < r₂.exprs.length
    rw [hr₂, Record.pushExprs_length]; simp; omega
  · show g + I₁.length + I₂.length < r₂.exprs.length
    rw [hr₂, Record.pushExprs_length]; simp; omega
  · show (nodeValue K r₂ (g + I₁.length + I₂.length)).src = _
    rw [vm]; exact h.sound.2.2.1
  · show ∀ o, Valid K.A.dim (nodeValue K r₂ (g + I₁.length + I₂.length + 1)).tgt o →
      (nodeValue K r₂ (g + I₁.length + I₂.length + 1)).f o [] =
        (NVal.comp K.A.dim (K.baseOf rf.2.right rf.2.left) (nodeValue K r₂ (g + I₁.length + I₂.length))).f o []
    intro o ho
    have ht : (nodeValue K r₂ (g + I₁.length + I₂.length + 1)).tgt = (rfVal K rf).tgt := by rw [vn]; exact v₂.2.1
    rw [ht] at ho
    rw [hval o ho, h.sound.2.2.2.1 o ho]
    have hs : (nodeValue K rf.1 rf.2.map).src = (K.baseOf rf.2.right rf.2.left).tgt := h.sound.2.2.1
    have hs' : (nodeValue K r₂ (g + I₁.length + I₂.length)).src = (K.baseOf rf.2.right rf.2.left).tgt := by
      rw [vm]; exact hs
    rw [NVal.comp_f hs.symm, NVal.comp_f hs'.symm]
    exact sumOver_congr _ _ fun k _ => by rw [hvm o k ho]
  · have nI : NaturalVal Kt (nodeValue K r₂ (g + I₁.length - 1)) := by
      intro s
      obtain ⟨a, b, c⟩ := v₁
      rw [a, b]
      exact IsNaturalMap.congr_valid (fun y x hy hx => (c y x (valid_length hy) (valid_length hx)).symm)
        (isNaturalMap_identity (dim := Kt.dim) (n := Kt.q) (h := Kt.pass s) _)
    have := natural_comp (Kt := Kt) (by rw [mt, v₁.1]) (fun s => h.sound.2.2.2.2 s) nI
    rw [vm, hdim]
    exact this
  · show (nodeValue K r₂ (g + I₁.length + I₂.length)).tgt = (nodeValue K r₂ (g + I₁.length + I₂.length + 1)).tgt
    rw [vm, vn]; show (nodeValue K r₂ _).tgt = (nodeValue K r₂ _).tgt; rw [v₁.2.1, v₂.2.1]
  · show Gen (nodeValue K r₂ (g + I₁.length + I₂.length))
    refine M.congr (A := nodeValue K rf.1 rf.2.map) (by rw [vm]; rfl) (by rw [vm]; show _ = (nodeValue K r₂ _).tgt; rw [v₁.2.1, mt])
      (fun o i ho _ => (hvm o i (by rwa [mt] at ho)).symm) h.gen
  · show (nodeValue K r₂ (g + I₁.length + I₂.length + 1)).tgt = _
    rw [vn]; exact v₂.2.1

theorem dualWord_itemsString_rev (ws : WordProgram) : ∀ l : List (ℕ × Bool),
    WordNode.dualWord (itemsString ws l) = (l.reverse.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).flatten
  | [] => by simp [itemsString, WordNode.dualWord]
  | x :: l => by
    rw [show itemsString ws (x :: l) = crossWord ws x.1 x.2 ++ itemsString ws l by simp [itemsString],
      dualWord_append_sl, dualWord_itemsString_rev ws l]
    simp

theorem slRegroup_program (cs : List (ℕ × Bool)) (rf : Record × BVForm) :
    (slRegroup cs rf).1.program = (slRegroupNodes rf.1.program cs).2 := by
  unfold slRegroup
  split
  · next h => subst h; rfl
  · rw [Record.pushExprs_program]

/-- **The nodes of the duals of a list of entries, read forwards**, read the strings of the entries. -/
theorem slRegroupNodes_string {ws : WordProgram} {cs : List (ℕ × Bool)} {P : WordProgram}
    (hw : (slRegroupNodes ws cs).1.map (slRegroupNodes ws cs).2.word =
      cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2))
    (hlt : ∀ q ∈ (slRegroupNodes ws cs).1, q < (slRegroupNodes ws cs).2.length)
    (hP : ∃ more, P = (slRegroupNodes ws cs).2 ++ more) :
    (∀ x ∈ (slRegroupNodes ws cs).1.map (fun q => (q, true)), x.1 < P.length) ∧
      itemsString P ((slRegroupNodes ws cs).1.map fun q => (q, true)) = itemsString ws cs := by
  obtain ⟨more, rfl⟩ := hP
  set qs := (slRegroupNodes ws cs).1
  set P₀ := (slRegroupNodes ws cs).2
  constructor
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have := hlt q hq
    simp only [List.length_append]; omega
  · unfold itemsString
    rw [List.flatMap_map]
    have : ∀ q ∈ qs, crossWord (P₀ ++ more) q true = WordNode.dualWord (P₀.word q) := by
      intro q hq
      have := hlt q hq
      simp [crossWord, WordProgram.word_append _ _ this]
    rw [List.flatMap_congr this, List.flatMap_def, List.flatMap_def]
    have e : qs.map (fun x => WordNode.dualWord (P₀.word x)) = (qs.map P₀.word).map WordNode.dualWord := by
      simp [List.map_map, Function.comp_def]
    rw [e, hw, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [dualWord_dualWord]

theorem valid_append_iff_pipe (dim : ℕ → ℕ) : ∀ {W₁ W₂ : Word} {l₁ l₂ : List ℕ}, W₁.length = l₁.length →
    (Valid dim (W₁ ++ W₂) (l₁ ++ l₂) ↔ Valid dim W₁ l₁ ∧ Valid dim W₂ l₂)
  | [], _, [], _, _ => by simp [Valid]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | a :: W₁, W₂, i :: l₁, l₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := valid_append_iff_pipe dim (W₂ := W₂) (l₂ := l₂) h
    simp only [Valid, List.cons_append, List.forall₂_cons] at ih ⊢
    rw [ih]
    tauto

/-- **Cups keep the values at the valid index lists**: two values agreeing at the valid index lists of their string
agree there after the same cups. -/
theorem slCupVal_agree (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (x y : NVal), x.tgt = y.tgt → SlCupsFit ws cs x.tgt →
      (∀ o, Valid dim x.tgt o → x.f o [] = y.f o []) →
      (slCupVal dim ws cs x).tgt = (slCupVal dim ws cs y).tgt ∧
        ∀ o, Valid dim (slCupVal dim ws cs x).tgt o → (slCupVal dim ws cs x).f o [] = (slCupVal dim ws cs y).f o []
  | [], x, y, ht, _, h => ⟨ht, h⟩
  | (_, k, p, inv) :: rest, x, y, ht, ⟨_, hk, hfit⟩, h => by
    simp only [slCupVal]
    set c := NVal.cupOf (WordNode.dualWord (crossWord ws p inv))
    have ht' : (NVal.insertOut k c x).tgt = (NVal.insertOut k c y).tgt := by simp [NVal.insertOut, ht]
    have hct : c.tgt = slCupWord ws p inv := by
      simp [c, NVal.cupOf, slCupWord, dualWord_dualWord]
    have hfit' : SlCupsFit ws rest (NVal.insertOut k c x).tgt := by
      simp only [NVal.insertOut, hct]; exact hfit
    refine slCupVal_agree dim ws rest _ _ ht' hfit' fun o ho => ?_
    simp only [NVal.insertOut] at ho ⊢
    congr 1
    apply h
    have hl := valid_length ho
    simp only [List.length_append, List.length_take, List.length_drop] at hl
    have hk' : k ≤ x.tgt.length := hk
    have hsplit : o = o.take k ++ ((o.drop k).take c.tgt.length ++ o.drop (k + c.tgt.length)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    rw [hsplit, List.append_assoc] at ho
    obtain ⟨h1, h23⟩ := (valid_append_iff_pipe dim (by simp; omega)).mp ho
    obtain ⟨-, h3⟩ := (valid_append_iff_pipe dim (by simp; omega)).mp h23
    rw [show x.tgt = x.tgt.take k ++ x.tgt.drop k from (List.take_append_drop _ _).symm]
    exact (valid_append_iff_pipe dim (by simp; omega)).mpr ⟨h1, h3⟩

/-- **The regrouping of a box along an optional output list** (`slRegroupOut`): when the box reads the strings of
the output list `C` and then the dual of the string of the block `V`, the regrouped box with its form is in the
pipeline, on the same string, and has the values of the box at the valid index lists; the record extends. -/
theorem slRegroupOut_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (M : MapClosure K.A.dim letters Gen)
    (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen rf) (hV : ∀ x ∈ V, x.1 < rf.1.program.length)
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < rf.1.program.length) ∧
      (rfVal K rf).tgt = itemsString rf.1.program C ++ WordNode.dualWord (itemsString rf.1.program V)) :
    PipeOK K Kt letters bank Gen (slRegroupOut V cf rf) ∧ rf.1.Extends (slRegroupOut V cf rf).1 ∧
      (rfVal K (slRegroupOut V cf rf)).tgt = (rfVal K rf).tgt ∧
      ∀ o, Valid K.A.dim (rfVal K rf).tgt o → (rfVal K (slRegroupOut V cf rf)).f o [] = (rfVal K rf).f o [] := by
  cases cf with
  | none => exact ⟨h, Record.Extends.refl' _, rfl, fun _ _ => rfl⟩
  | some C =>
    obtain ⟨hC, hT⟩ := hcf C rfl
    refine slRegroup_spec hK hdim M _ h (fun x hx => ?_) ?_
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hC y hy
      · exact hV x (List.mem_reverse.mp hx)
    · rw [hT, List.map_append, List.flatten_append, dualWord_itemsString_rev]
      congr 1
      unfold itemsString
      rw [List.flatMap_def, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      unfold crossWord
      cases x.2 <;> simp [dualWord_dualWord]

/-- **The retirement of a closed tree into a content** (`slRetire`, Lemma 14.22, proof of Lemma 14.23): for a
content in the pipeline on the string `S X` (`S` the string of the block `V`, `|X| = nX`), and the box of the closed
tree `t` on the wire `N` whose string is the dual of the string of the contour of `t₀` with its removed crossings taken
out, and after the cups of the removed crossings `C' S^∨`, the content after the retirement is in the pipeline on
`X C'`: the closings of the nodes `V'` (reading `S`) against their duals applied to the rotation by `S` of the tensor
product of the content and the regrouped box with its cups, which has the values of the box with its cups at the
valid index lists. -/
theorem slRetire_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen rf) (ht : t.NodesBelow rf.1.program.length) (hN : bank s N)
    (hsrc : (K.detached t rf.1.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hfit : SlCupsFit rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt)
    (hV : ∀ x ∈ V, x.1 < rf.1.program.length) (hc₀ : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length)
    {X C' : Word} (hT : (rfVal K rf).tgt = itemsString rf.1.program V ++ X)
    (hX : X.length = nX) (hC : C'.length = slLetters rf.1.program t₀.contour - slLetters rf.1.program V)
    (hTb : slCupTgt rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt =
      C' ++ WordNode.dualWord (itemsString rf.1.program V))
    (hDet : (K.detached t rf.1.program N).tgt = WordNode.dualWord (itemsString rf.1.program t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → (K.detached t rf.1.program N).tgt = [])
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < rf.1.program.length) ∧ itemsString rf.1.program C = C') :
    PipeOK K Kt letters bank Gen (slRetire ops scale s t t₀ N stubs V nX cf rf) ∧
      rf.1.Extends (slRetire ops scale s t t₀ N stubs V nX cf rf).1 ∧
      (rfVal K (slRetire ops scale s t t₀ N stubs V nX cf rf)).tgt = X ++ C' ∧
      ∃ (P : WordProgram) (V' : List (ℕ × Bool)) (B Rot : NVal), (∃ more, P = rf.1.program ++ more) ∧
        (∀ x ∈ V', x.1 < P.length) ∧ itemsString P V' = itemsString rf.1.program V ∧
        B.tgt = C' ++ WordNode.dualWord (itemsString rf.1.program V) ∧
        (∀ o, Valid K.A.dim B.tgt o → B.f o [] =
          (slCupVal K.A.dim rf.1.program (slStubCups rf.1.program t₀ stubs) (slBoxOfVal K ops scale t rf.1.program N)).f o []) ∧
        Rot.tgt = (X ++ C') ++ (WordNode.dualWord (itemsString rf.1.program V) ++ itemsString rf.1.program V) ∧
        (∀ u v i, u.length = (itemsString rf.1.program V).length → v.length = X.length + C'.length +
          (itemsString rf.1.program V).length →
          Rot.f (v ++ u) i = ((rfVal K rf).tensor B).f (u ++ v) i) ∧
        rfVal K (slRetire ops scale s t t₀ N stubs V nX cf rf) =
          slCloseVal K.A.dim P (nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V)) V' Rot := by
  set ws := rf.1.program with hws
  obtain ⟨hb₁, heb, hvb, htb⟩ := slBoxOf_spec hK ops M hbl scale s t N h.backward h.below h.on h.ne ht hN hsrc hnat hgen hU
  set rb := slBoxOf ops scale s t N rf.1 with hrb
  obtain ⟨⟨mb, hmb⟩, -⟩ := id heb
  -- the regrouping
  set cs := t₀.clearStubs.contour.reverse with hcs
  have hcs₁ : ∀ x ∈ cs, x.1 < rb.1.program.length := fun x hx => by
    have h1 : x.1 < rf.1.program.length := hc₀ x (List.mem_reverse.mp hx)
    rw [hmb, List.length_append]; omega
  have hcsT : (rfVal K rb).tgt = (cs.map fun x => WordNode.dualWord (crossWord rb.1.program x.1 x.2)).flatten := by
    rw [htb, hDet, dualWord_itemsString_rev]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [hmb, crossWord_grow_sl _ _ (hc₀ x (List.mem_reverse.mp hx))]
  obtain ⟨hg₁, heg, htg, hvg⟩ := slRegroup_spec hK hdim M cs hb₁ hcs₁ hcsT
  set rbg := slRegroup cs rb with hrbg
  have heg' : rf.1.Extends rbg.1 := Record.Extends.trans' heb heg
  obtain ⟨⟨mg, hmg⟩, -⟩ := id heg'
  -- the cups
  have hnodes := slCupsFit_nodes _ _ _ hfit
  have hfit' : SlCupsFit rbg.1.program (slStubCups ws t₀ stubs) (rfVal K rbg).tgt := by
    rw [htg, htb, hmg]; exact slCupsFit_grow _ _ _ _ hfit
  obtain ⟨hc₁, hec, htc, hvc⟩ := slCupChain_spec (bank := bank) hK hdim PL M ws (slStubCups ws t₀ stubs) hg₁ hfit'
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg with hrbc
  have hec' : rf.1.Extends rbc.1 := Record.Extends.trans' heg' hec
  obtain ⟨⟨mc, hmc⟩, -⟩ := id hec'
  have hBt : (rfVal K rbc).tgt = C' ++ WordNode.dualWord (itemsString ws V) := by
    rw [htc, htg, htb, hmg, slCupTgt_grow _ _ _ _ hnodes]; exact hTb
  have hBv : ∀ o, Valid K.A.dim (rfVal K rbc).tgt o → (rfVal K rbc).f o [] =
      (slCupVal K.A.dim ws (slStubCups ws t₀ stubs) (slBoxOfVal K ops scale t ws N)).f o [] := by
    have hfitw : SlCupsFit ws (slStubCups ws t₀ stubs) (rfVal K rbg).tgt := by rw [htg, htb]; exact hfit
    obtain ⟨-, ha⟩ := slCupVal_agree K.A.dim ws (slStubCups ws t₀ stubs) (rfVal K rbg) (slBoxOfVal K ops scale t ws N)
      (by rw [htg, ← hvb]) hfitw (fun o ho => by rw [hvg o (by rwa [htg] at ho), hvb])
    intro o ho
    rw [hvc, hmg, slCupVal_grow _ _ _ _ _ hnodes]
    rw [hvc, hmg, slCupVal_grow _ _ _ _ _ hnodes] at ho
    exact ha o ho
  -- the regrouping along the output list
  have hVc : ∀ x ∈ V, x.1 < rbc.1.program.length := fun x hx => by
    have h1 : x.1 < rf.1.program.length := hV x hx
    have e : ws.length = rf.1.program.length := by rw [hws]
    rw [hmc, List.length_append]; omega
  obtain ⟨ho₁, heo, hto, hvo⟩ := slRegroupOut_spec hK hdim M V cf hc₁ hVc fun C hC => by
    obtain ⟨hCl, hCs⟩ := hcf C hC
    have e : ws.length = rf.1.program.length := by rw [hws]
    refine ⟨fun x hx => by rw [hmc, List.length_append]; have := hCl x hx; omega, ?_⟩
    rw [hBt, hmc, itemsString_grow_sl _ _ _ hCl, itemsString_grow_sl _ _ _ hV, hCs]
  set rbo := slRegroupOut V cf rbc with hrbo
  have heo' : rf.1.Extends rbo.1 := Record.Extends.trans' hec' heo
  have hBt' : (rfVal K rbo).tgt = C' ++ WordNode.dualWord (itemsString ws V) := by rw [hto, hBt]
  have hBv' : ∀ o, Valid K.A.dim (rfVal K rbo).tgt o → (rfVal K rbo).f o [] =
      (slCupVal K.A.dim ws (slStubCups ws t₀ stubs) (slBoxOfVal K ops scale t ws N)).f o [] := by
    intro o ho
    rw [hto] at ho
    rw [hvo o ho]; exact hBv o ho
  obtain ⟨⟨mo, hmo⟩, -⟩ := id heo'
  -- the nodes of `V`
  have hV₁ : ∀ x ∈ V, x.1 < rbo.1.program.length := fun x hx => by
    have h1 : x.1 < rf.1.program.length := hV x hx
    rw [hmo, List.length_append]; omega
  obtain ⟨nB, nb, non, nne, nlt, nw, ⟨mq, hmq⟩, nv⟩ := slRegroupNodes_spec (letters := letters) hK V ho₁.backward
    ho₁.below ho₁.on ho₁.ne hV₁
  set nV := slRegroupNodes rbo.1.program V with hnV
  set V' := nV.1.map fun q => (q, true) with hV'
  set r₁ : Record := { rbo.1 with program := nV.2 } with hr₁
  have he₁ : rbo.1.Extends r₁ := ⟨⟨mq, hmq⟩, ⟨[], by simp [hr₁]⟩⟩
  have hp₁ : PipeOK K Kt letters bank Gen (r₁, rbo.2) := by
    obtain ⟨hn, hm, hs, hf⟩ := ho₁.sound
    refine ⟨nB, nb, non, nne, ⟨hn, hm, ?_⟩, ho₁.right, ho₁.left, ?_, ?_⟩
    · show (nodeValue K r₁ _).src = _ ∧ FormOf K.A.dim Kt (nodeValue K r₁ _) _ (nodeValue K r₁ _)
      rw [nv, nv]; exact ⟨hs, hf⟩
    · show (nodeValue K r₁ _).tgt = (nodeValue K r₁ _).tgt
      rw [nv, nv]; exact ho₁.mapTgt
    · show Gen (nodeValue K r₁ _); rw [nv]; exact ho₁.gen
  have hext₁ : rf.1.Extends r₁ := Record.Extends.trans' heo' he₁
  have hcont : PipeOK K Kt letters bank Gen (r₁, rf.2) := PipeOK.lift hK (r := rf.1) (g := rbo.2) h hp₁ hext₁
  have keep₁ := keep_of_extends (K := K) hK hext₁ h.backward h.below
  obtain ⟨hj₁, hej, hvj⟩ := slJuxtStep_spec hK hdim ops M hbl hcont hp₁
  set rj := slJuxtStep ops rbo.2 (r₁, rf.2) with hrj
  have hvj' : rfVal K rj = (nodeValue K r₁ rf.2.node).tensor (nodeValue K r₁ rbo.2.node) := hvj
  set B := rfVal K rbo with hB
  have hjv : rfVal K rj = (rfVal K rf).tensor B := by
    rw [hvj', keep₁ _ h.sound.1]
    congr 1
    exact nv _
  obtain ⟨⟨mj', hmj₀⟩, -⟩ := id hej
  have hmj' : rj.1.program = r₁.program ++ mj' := hmj₀
  have hstr : ∀ (P : WordProgram), (∃ more, P = r₁.program ++ more) →
      (∀ x ∈ V', x.1 < P.length) ∧ itemsString P V' = itemsString ws V := by
    intro P hP
    obtain ⟨a, b⟩ := slRegroupNodes_string (P := P) nw nlt hP
    refine ⟨a, ?_⟩
    rw [b, hmo, itemsString_grow_sl _ _ _ hV]
  obtain ⟨hVj, hISj⟩ := hstr rj.1.program ⟨mj', hmj'⟩
  have hjt : (rfVal K rj).tgt = itemsString rj.1.program V' ++ (X ++ (C' ++ WordNode.dualWord (itemsString ws V))) := by
    rw [hjv, hISj]
    show (rfVal K rf).tgt ++ B.tgt = _
    rw [hT, hB, hBt', List.append_assoc]
  obtain ⟨hr₁', her, htr, hvr⟩ := slRotItems_spec hK hdim PL ops M hbl V' hj₁ hVj hjt
  set rr := slRotItems ops V' rj with hrr
  have htr' : (rfVal K rr).tgt = (X ++ (C' ++ WordNode.dualWord (itemsString ws V))) ++ itemsString rj.1.program V' := htr
  have hvr' : ∀ u v i, u.length = (itemsString rj.1.program V').length →
      v.length = (X ++ (C' ++ WordNode.dualWord (itemsString ws V))).length →
      (rfVal K rr).f (v ++ u) i = (rfVal K rj).f (u ++ v) i := hvr
  obtain ⟨⟨mr, hmr⟩, -⟩ := id her
  have hmr' : rr.1.program = rj.1.program ++ mr := hmr
  obtain ⟨hVr, hISr⟩ := hstr rr.1.program ⟨mj' ++ mr, by rw [hmr', hmj', List.append_assoc]⟩
  have hrt : (rfVal K rr).tgt = (X ++ C') ++ (WordNode.dualWord (itemsString rr.1.program V') ++
      itemsString rr.1.program V') ++ [] := by
    rw [htr', hISj, hISr]; simp [List.append_assoc]
  have hi₀ : (X ++ C').length = nX + (slLetters ws t₀.contour - slLetters ws V) := by
    simp [hX, hC]
  obtain ⟨hcl₁, hecl, htcl, hvcl⟩ := slCloseItems_spec (bank := bank) hK hdim PL M _ V' hr₁' hVr hi₀ hrt
  have htcl' : (rfVal K (slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr)).tgt =
      (X ++ C') ++ [] := htcl
  have hvcl' : rfVal K (slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr) =
      slCloseVal K.A.dim rr.1.program (nX + (slLetters ws t₀.contour - slLetters ws V)) V' (rfVal K rr) := hvcl
  rw [show slRetire ops scale s t t₀ N stubs V nX cf rf =
    slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr from rfl]
  have hext : rf.1.Extends (slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr).1 :=
    Record.Extends.trans' (Record.Extends.trans' hext₁ hej) (Record.Extends.trans' her hecl)
  obtain ⟨hV₀, hIS₀⟩ := hstr r₁.program ⟨[], by simp⟩
  obtain ⟨⟨m₁, hm₁⟩, -⟩ := id hext₁
  refine ⟨hcl₁, hext, by rw [htcl']; simp, r₁.program, V', B, rfVal K rr, ⟨m₁, hm₁⟩, hV₀, hIS₀,
    hBt', fun o ho => hBv' o ho, by rw [hrt, hISr]; simp, fun u v i hu hv => ?_, ?_⟩
  · rw [hvr' u v i (by rw [hISj]; exact hu) (by simp [hv, length_dualWord']; omega), hjv]
  · rw [hvcl', show rr.1.program = r₁.program ++ (mj' ++ mr) by rw [hmr', hmj', List.append_assoc],
      slCloseVal_grow _ _ _ _ _ _ hV₀]

end SymPlGH.Paper.Section14Record
