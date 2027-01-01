module

public import SymPlGH.Paper.Section14CompositeDiscsRotation
public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14PlusDiscList
public import SymPlGH.Paper.Section14RecordPlusCloseNode
public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# Positions of wrapping cups in rotations

The suffix of an item determines how many wraps are outside its disc.
Its ports determine how many compressed cups are outside its cup. These
positions distinguish repeated occurrences even when the words agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Position under the specified number of outer wraps. -/
def p36WrapSteps : ℕ → List Step
  | 0 => []
  | n + 1 => [.compR, .compR, .tens_r, .tens_l] ++ p36WrapSteps n

theorem p36_wrapItems_append (pre post : List Item) (Δ : Disc Letter (Piece P)) :
    wrapItems Cat ws Δ (pre ++ post) = wrapItems Cat ws (wrapItems Cat ws Δ pre) post := by
  induction pre generalizing Δ with
  | nil => rfl
  | cons it l ih => exact ih _

/-- The exact disc entry of an item, with its position in the pruned family. -/
theorem p36_wrapItems_at (leaf : Disc Letter (Piece P) → Bool) (Δ : Disc Letter (Piece P))
    (pre : List Item) (it : Item) (post : List Item) :
    let X := WordNode.dualWord (discLetters Cat ws [it])
    (Disc.wrap [] X (.ident X) (wrapItems Cat ws Δ pre), p36WrapSteps post.length) ∈
      discPrunedFamily leaf (wrapItems Cat ws Δ (pre ++ it :: post)) := by
  induction post using List.reverseRecOn with
  | nil =>
      rw [p36_wrapItems_append]
      simp only [wrapItems, List.length_nil, p36WrapSteps, discPrunedFamily, List.mem_cons, true_or]
  | append_singleton post jt ih =>
      rw [← List.cons_append, ← List.append_assoc, p36_wrapItems_append Cat ws _ [jt],
        List.length_append, List.length_singleton, p36WrapSteps]
      simp only [wrapItems, discPrunedFamily, List.mem_cons, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩

/-- The word of the wrap on the node is the word of the cup port, also for a dual item. -/
theorem p36_wrapNode_word (p : ℕ) (b : Bool) :
    WordNode.dualWord (discLetters Cat ws [.node p b]) =
      portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !b) := by
  rw [portWordAt_flip (Cat.plusProgram ws) (Cat.flatAddr ws p, b)]
  simp [discLetters, PlusCatalogue.ports, PlusCatalogue.itemPorts, PlusCatalogue.pws]

/-- Locate the node's compressed cup by its position in the dual port list of the rotation. -/
theorem p36_wrapNode_ports (pre : List Item) (p : ℕ) (b : Bool) (post : List Item) :
    dualPorts (Cat.ports ws (pre ++ .node p b :: post)) =
      dualPorts (Cat.ports ws post) ++ (Cat.flatAddr ws p, !b) :: dualPorts (Cat.ports ws pre) := by
  simp [dualPorts, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.reverse_append, List.append_assoc]

theorem p36_wrapNode_index (pre : List Item) (p : ℕ) (b : Bool) (post : List Item) :
    (dualPorts (Cat.ports ws (pre ++ .node p b :: post)))[(Cat.ports ws post).length]? =
      some (Cat.flatAddr ws p, !b) := by
  rw [p36_wrapNode_ports]
  have h : (dualPorts (Cat.ports ws post)).length = (Cat.ports ws post).length := by simp [dualPorts]
  rw [List.getElem?_append_right (by omega), h, Nat.sub_self]
  rfl

variable {K : RecordKit} {r : Record}

/-- The precise flattened word, its address bound and its length as used by the ribbon diagram. -/
theorem p36_wrapNode_bounds (K : RecordKit) (r : Record) {p : ℕ} (hp : p < r.program.length) (b : Bool) :
    let X := WordNode.dualWord (discLetters Cat r.program [.node p b])
    let q := (Cat.flatAddr r.program p, !b)
    q.1 < Cat.n0 r.program ∧
      (Record.tws Cat K r).word q.1 = Cat.flatW (r.program.word p) ∧
      X = portWordAt (Record.tws Cat K r) q ∧ X.length = Record.flen Cat K r q.1 := by
  refine ⟨Cat.flatAddr_lt r.program p hp, Cat.word_flatAddr r.program p hp, p36_wrapNode_word Cat _ p b, ?_⟩
  rw [p36_wrapNode_word]
  exact length_portWordAt (ws := Record.tws Cat K r) _

/-- A wrap letter at position `j` reads the stated letter of the flattened node.
The block has the same sign and offsets as the direct root of the compressed cup. -/
theorem p36_wrapPort_letter {q : ℕ × Bool} {X : Word} (hX : X = portWordAt ws q)
    (o j : ℕ) (hj : j < X.length) :
    let i := if q.2 then X.length - 1 - j else j
    i < (ws.word q.1).length ∧
      blockLetter ws q.1 ⟨o, 0, 0, q.2⟩ i = (o, j) ∧
      X[j]? = ((ws.word q.1)[i]?).map (fun a => (a.1, if q.2 then !a.2 else a.2)) := by
  have hL : X.length = (ws.word q.1).length := by rw [hX, length_portWordAt]
  rcases q with ⟨x, b⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, blockLetter, zero_add] at hL ⊢
    refine ⟨by omega, trivial, ?_⟩
    rw [hX]
    simp [portWordAt]
  · simp only [↓reduceIte, blockLetter, zero_add] at hL ⊢
    refine ⟨by omega, by congr 1; omega, ?_⟩
    rw [hL, hX]
    simp only [portWordAt, ↓reduceIte, WordNode.dualWord, List.getElem?_map,
      List.getElem?_reverse (show j < (ws.word x).length by omega)]

/-- At the right end, the dual cup reads the first stored letter and the forward cup the last. -/
theorem p36_wrapPort_right {q : ℕ × Bool} {X : Word} (hX : X = portWordAt ws q)
    (o : ℕ) (hne : X ≠ []) :
    let i := if q.2 then 0 else X.length - 1
    i < (ws.word q.1).length ∧
      blockLetter ws q.1 ⟨o, 0, 0, q.2⟩ i = (o, X.length - 1) ∧
      X[X.length - 1]? = ((ws.word q.1)[i]?).map (fun a => (a.1, if q.2 then !a.2 else a.2)) := by
  have hL := List.length_pos_of_ne_nil hne
  simpa only [Nat.sub_self] using p36_wrapPort_letter ws hX o (X.length - 1) (by omega)

/-- The occurrence block of the whole port on any compressed cup leaf. -/
theorem p36_wrapPort_occ {c : CExpr P.R.signature} {q : ℕ × Bool} {o : ℕ}
    (h : (o, CExpr.cup q) ∈ leavesFrom c 0) : OccAt ws c q.1 ⟨o, 0, 0, q.2⟩ := by
  refine ⟨(o, .cup q), h, rfl, (0, q), by simp [Section14Record.leafPorts], rfl, ?_⟩
  apply List.mem_map.mpr
  refine ⟨(0, false), ?_, ?_⟩
  · simp [subOcc]
  · cases q with | mk n b => cases b <;> simp

/-- In the actual rotation branch, the split equation and typing suffice for the
flattened address, the sign, the precise cup index and the positive ribbon length. -/
theorem p36_wrapNode_rotate (hwt : r.WellTyped K) {a k : ℕ} {c : List Item × List Item}
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c)
    {pre post : List Item} {p : ℕ} {b : Bool} (he : c.1 = pre ++ .node p b :: post)
    (hne : WordNode.dualWord (discLetters Cat r.program [.node p b]) ≠ []) :
    let X := WordNode.dualWord (discLetters Cat r.program [.node p b])
    let q := (Cat.flatAddr r.program p, !b)
    p < r.program.length ∧ q.1 < Cat.n0 r.program ∧ 0 < Record.flen Cat K r q.1 ∧
      X = portWordAt (Record.tws Cat K r) q ∧
      (dualPorts (Cat.ports r.program c.1))[(Cat.ports r.program post).length]? = some q ∧
      q ∈ dualPorts (Cat.ports r.program c.1) := by
  obtain ⟨la, hla, hs⟩ := Option.bind_eq_some_iff.mp hc
  have hp : p < r.program.length := by
    apply Record.exprLegs_inProgram K r hwt a la hla (.node p b)
    rw [(splitItems_spec r.program k la.2 c hs).1, he]
    simp
  obtain ⟨hlo, _, hX, hL⟩ := p36_wrapNode_bounds Cat K r hp b
  refine ⟨hp, hlo, hL ▸ List.length_pos_of_ne_nil hne, hX, ?_, ?_⟩
  · rw [he, p36_wrapNode_index]
  · rw [he, p36_wrapNode_ports]
    exact List.mem_append_right _ List.mem_cons_self

/-- In a rotated map the wraps are indexed by ports, outside first.
The path to the wrap of index `j` passes exactly `j` outer wraps. -/
theorem p36_rotWraps_at (leaf : Disc Letter (Piece P) → Bool) (oR oL : Option (RotSide P))
    (Δ : Disc Letter (Piece P)) {D : List (ℕ × Bool)} {j : ℕ} {q : ℕ × Bool} (hq : D[j]? = some q) :
    (Disc.wrap (rotSideColours Cat oR ++ rotSideColours Cat oL)
      (Cat.pws ws [q]) (rotChi Cat ws oR oL q) (rotWraps Cat ws oR oL (D.drop (j + 1)) Δ),
      p36WrapSteps j) ∈ discPrunedFamily leaf (rotWraps Cat ws oR oL D Δ) := by
  induction D generalizing j with
  | nil => simp at hq
  | cons z D ih =>
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst z
          simp [rotWraps, discPrunedFamily, p36WrapSteps]
      | succ j =>
          simp only [List.getElem?_cons_succ] at hq
          simp only [rotWraps, List.foldr_cons, List.drop_succ_cons, discPrunedFamily,
            List.mem_cons, List.mem_map, p36WrapSteps]
          exact Or.inr ⟨_, ih hq, rfl⟩

private theorem p36_node_at_port {l : List Item} (hall : l.all (itemIsNode ws) = true) :
    (Cat.ports ws l).length = l.length ∧
      ∀ (i : ℕ) (q : ℕ × Bool), (Cat.ports ws l)[i]? = some q →
        ∃ p b, l[i]? = some (Item.node p b) ∧ p < ws.length ∧ q = (Cat.flatAddr ws p, b) := by
  induction l with
  | nil => simp [PlusCatalogue.ports]
  | cons it l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨hit, hl⟩ := hall
      obtain ⟨hlen, hidx⟩ := ih hl
      cases it with
      | wire a => contradiction
      | node p b =>
          have hp : p < ws.length := of_decide_eq_true hit
          have hcons : Cat.ports ws (.node p b :: l) = (Cat.flatAddr ws p, b) :: Cat.ports ws l := rfl
          rw [hcons]
          refine ⟨by simp [hlen], ?_⟩
          rintro (_ | i) q hq
          · exact ⟨p, b, rfl, hp, (Option.some.inj hq).symm⟩
          · exact hidx i q hq

/-- A nonempty wrap of `rotDisc` comes from a flattened node at the mirror item index.
The exceptional empty port cannot occur, so `j` is the index in the actual cup list. -/
theorem p36_rotWrap_port (K : RecordKit) (r : Record) {c₁ : List Item}
    (hall : c₁.all (itemIsNode r.program) = true) {j : ℕ} {q : ℕ × Bool}
    (hq : (rotPorts Cat r.program c₁)[j]? = some q) (hne : Cat.pws r.program [q] ≠ []) :
    q.1 < Cat.n0 r.program ∧ 0 < Record.flen Cat K r q.1 ∧
      Cat.pws r.program [q] = portWordAt (Record.tws Cat K r) q ∧
      (dualPorts (Cat.ports r.program c₁))[j]? = some q ∧
      ∃ p b, c₁[c₁.length - 1 - j]? = some (Item.node p b) ∧ p < r.program.length ∧
        q = (Cat.flatAddr r.program p, !b) := by
  have hi : (dualPorts (Cat.ports r.program c₁))[j]? = some q := by
    unfold rotPorts at hq
    split at hq
    · have hq' := List.mem_of_getElem? hq
      simp only [List.mem_singleton] at hq'
      subst q
      exact (hne (by simp [PlusCatalogue.pws, word_emptyPort])).elim
    · exact hq
  have hj : j < (Cat.ports r.program c₁).length := by
    simpa [dualPorts] using (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨hlen, hidx⟩ := p36_node_at_port Cat r.program hall
  have hi' := hi
  rw [dualPorts, List.getElem?_map, List.getElem?_reverse hj] at hi'
  obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hi'
  obtain ⟨p, b, hit, hp, rfl⟩ := hidx _ q' hq'
  rw [hlen] at hit
  refine ⟨Cat.flatAddr_lt _ p hp, ?_, ?_, hi, p, b, hit, hp, rfl⟩
  · have hpos := List.length_pos_of_ne_nil hne
    simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, length_portWordAt] at hpos
    exact hpos
  · simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-- A single wire item expands into its whole catalogue word. -/
theorem p36_wrapWire_word (a : Letter) : discLetters Cat ws [.wire a] = Cat.wl a := by
  simp only [discLetters, PlusCatalogue.ports, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    PlusCatalogue.itemPorts, PlusCatalogue.pws]
  exact PlusCatalogue.portWords_leaves (Cat.wl a) (Cat.wl_listed a)

/-- The expansion of a wire consists of separate leaf cups, in reverse order. -/
theorem p36_wrapWire_ports (pre : List Item) (a : Letter) (post : List Item) :
    dualPorts (Cat.ports ws (pre ++ .wire a :: post)) =
      dualPorts (Cat.ports ws post) ++
      ((Cat.wl a).reverse.map (fun x => (Cat.leafAddr ws x, true)) ++ dualPorts (Cat.ports ws pre)) := by
  simp [dualPorts, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.reverse_append, List.append_assoc,
    List.map_reverse, Function.comp_def]

/-- Each letter of a wire wrap has an explicit one-letter cup at an address
strictly above the flattened prefix. This case uses no flattened-node query. -/
theorem p36_wrapWire_index (pre : List Item) (a : Letter) (post : List Item) (j : ℕ)
    (hj : j < (WordNode.dualWord (discLetters Cat ws [.wire a])).length) :
    ∃ x ∈ Cat.wl a,
      (WordNode.dualWord (discLetters Cat ws [.wire a]))[j]? = some (x.1, !x.2) ∧
      (dualPorts (Cat.ports ws (pre ++ .wire a :: post)))[(Cat.ports ws post).length + j]? =
        some (Cat.leafAddr ws x, true) ∧
      Cat.n0 ws < Cat.leafAddr ws x ∧ Cat.leafAddr ws x < Cat.n1 ws ∧
      portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, true) = [(x.1, !x.2)] := by
  rw [p36_wrapWire_word, WordNode.dualWord, List.length_map] at hj
  let x := (Cat.wl a).reverse[j]
  have hx : x ∈ Cat.wl a := List.mem_reverse.mp (List.getElem_mem hj)
  have hl := Cat.wl_listed a x hx
  refine ⟨x, hx, ?_, ?_, ?_, Cat.leafAddr_lt ws x hl, ?_⟩
  · rw [p36_wrapWire_word, WordNode.dualWord, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · have h : (dualPorts (Cat.ports ws post)).length = (Cat.ports ws post).length := by simp [dualPorts]
    rw [p36_wrapWire_ports, List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · unfold PlusCatalogue.leafAddr
    omega
  · simp [portWordAt, Cat.word_leafAddr ws x hl, WordNode.dualWord]

/-- The number of outer wraps is determined by the path. -/
theorem p36_wrapSteps_length (j : ℕ) : (p36WrapSteps j).length = 4 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [p36WrapSteps, List.length_append, ih]
      simp
      omega

/-- Recover the source item of every newly added disc from a rotation.
The alternative consists exactly of descendants from the inner disc. -/
theorem p36_wrapItems_source (leaf : Disc Letter (Piece P) → Bool) (Δ : Disc Letter (Piece P))
    (l : List Item) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (wrapItems Cat ws Δ l)) :
    (∃ u, (δ, u) ∈ discPrunedFamily leaf Δ ∧ t = p36WrapSteps l.length ++ u) ∨
    ∃ pre it post, l = pre ++ it :: post ∧ t = p36WrapSteps post.length ∧
      δ = .wrap [] (WordNode.dualWord (discLetters Cat ws [it]))
        (.ident (WordNode.dualWord (discLetters Cat ws [it]))) (wrapItems Cat ws Δ pre) := by
  induction l using List.reverseRecOn generalizing t with
  | nil => exact .inl ⟨t, h, rfl⟩
  | append_singleton l x ih =>
      rw [p36_wrapItems_append] at h
      simp only [wrapItems, discPrunedFamily, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
      rcases h with ⟨hd, ht⟩ | ⟨⟨δ', t'⟩, he, hd, ht⟩
      · exact .inr ⟨l, x, [], rfl, ht, hd⟩
      · change δ' = δ at hd
        subst δ'
        rcases ih he with ⟨u, hu, ht'⟩ | ⟨pre, it, post, hl, ht', hd⟩
        · refine .inl ⟨u, hu, ?_⟩
          rw [← ht, List.length_append, List.length_singleton, p36WrapSteps]
          simp [ht']
        · refine .inr ⟨pre, it, post ++ [x], by rw [hl, List.append_assoc, List.cons_append], ?_, hd⟩
          rw [← ht, List.length_append, List.length_singleton, p36WrapSteps]
          simp [ht']

/-- The exact positional inverse for wraps by the ports of a rotated form. -/
theorem p36_rotWraps_source (leaf : Disc Letter (Piece P) → Bool) (oR oL : Option (RotSide P))
    (Δ : Disc Letter (Piece P)) (D : List (ℕ × Bool)) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (rotWraps Cat ws oR oL D Δ)) :
    (∃ u, (δ, u) ∈ discPrunedFamily leaf Δ ∧ t = p36WrapSteps D.length ++ u) ∨
    ∃ j q, D[j]? = some q ∧ t = p36WrapSteps j ∧
      δ = .wrap (rotSideColours Cat oR ++ rotSideColours Cat oL)
        (Cat.pws ws [q]) (rotChi Cat ws oR oL q) (rotWraps Cat ws oR oL (D.drop (j + 1)) Δ) := by
  induction D generalizing t with
  | nil => exact .inl ⟨t, h, rfl⟩
  | cons q D ih =>
      simp only [rotWraps, List.foldr_cons, discPrunedFamily, List.mem_cons, List.mem_map,
        Prod.mk.injEq] at h
      rcases h with ⟨hd, ht⟩ | ⟨⟨δ', t'⟩, he, hd, ht⟩
      · exact .inr ⟨0, q, rfl, ht, hd⟩
      · change δ' = δ at hd
        subst δ'
        rcases ih he with ⟨u, hu, ht'⟩ | ⟨j, q', hq, ht', hd⟩
        · refine .inl ⟨u, hu, ?_⟩
          rw [← ht, List.length_cons, p36WrapSteps]
          simp [ht']
        · refine .inr ⟨j+1, q', hq, ?_, hd⟩
          rw [← ht, p36WrapSteps]
          simp [ht']

/-- Decode a position in the outer stack of item wraps. For `j = |t| / 4` the
source item is the `j`-th item from the end. The suffix used to compute the
cup index is read directly from the list, independently of the disc word. -/
theorem p36_wrapItems_decode (leaf : Disc Letter (Piece P) → Bool) (Δ : Disc Letter (Piece P))
    (l : List Item) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (wrapItems Cat ws Δ l)) (ht : t.length < 4 * l.length) :
    let j := t.length / 4
    let pre := (l.reverse.drop (j+1)).reverse
    let post := (l.reverse.take j).reverse
    ∃ it, l.reverse[j]? = some it ∧ l = pre ++ it :: post ∧
      δ = .wrap [] (WordNode.dualWord (discLetters Cat ws [it]))
        (.ident (WordNode.dualWord (discLetters Cat ws [it]))) (wrapItems Cat ws Δ pre) := by
  rcases p36_wrapItems_source Cat ws leaf Δ l h with ⟨u, _, rfl⟩ | ⟨pre, it, post, hl, rfl, hd⟩
  · rw [List.length_append, p36_wrapSteps_length] at ht
    omega
  · have hrev : l.reverse = post.reverse ++ it :: pre.reverse := by
      rw [hl, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hj : (p36WrapSteps post.length).length / 4 = post.reverse.length := by
      rw [p36_wrapSteps_length, List.length_reverse]
      omega
    dsimp only
    rw [hj, hrev, ← List.drop_drop, List.drop_left]
    refine ⟨it, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · simpa using hl
    · simpa using hd

/-- Decode the index of a rotated map's port without comparing words. -/
theorem p36_rotWraps_decode (leaf : Disc Letter (Piece P) → Bool) (oR oL : Option (RotSide P))
    (Δ : Disc Letter (Piece P)) (D : List (ℕ × Bool)) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (rotWraps Cat ws oR oL D Δ)) (ht : t.length < 4 * D.length) :
    let j := t.length / 4
    ∃ q, D[j]? = some q ∧
      δ = .wrap (rotSideColours Cat oR ++ rotSideColours Cat oL)
        (Cat.pws ws [q]) (rotChi Cat ws oR oL q) (rotWraps Cat ws oR oL (D.drop (j+1)) Δ) := by
  rcases p36_rotWraps_source Cat ws leaf oR oL Δ D h with ⟨u, _, rfl⟩ | ⟨j, q, hq, rfl, hd⟩
  · rw [List.length_append, p36_wrapSteps_length] at ht
    omega
  · dsimp only
    rw [p36_wrapSteps_length, show 4 * j / 4 = j by omega]
    exact ⟨q, hq, hd⟩

/-- For the records of the run, every new wrap in a rotation is a node wrap.
The depth in the wrap stack gives exactly the index in the compressed cup list. -/
theorem p36_wrapItems_rotate (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {a k : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : (Record.partsAt Cat leg K r a).disc = some Δ)
    {la c : List Item × List Item} (hla : r.exprLegs K a = some la)
    (hc : splitItems r.program k la.2 = some c) (leaf : Disc Letter (Piece P) → Bool)
    {t : List Step} {U X : Word} {χ : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (h : (Disc.wrap U X χ d, t) ∈ discPrunedFamily leaf (wrapItems Cat r.program Δ c.1))
    (ht : t.length < 4 * c.1.length) :
    let j := t.length / 4
    ∃ pre post p b, c.1 = pre ++ Item.node p b :: post ∧
      X = WordNode.dualWord (discLetters Cat r.program [.node p b]) ∧
      (Cat.ports r.program post).length = j ∧ p < r.program.length ∧
      (dualPorts (Cat.ports r.program c.1))[j]? = some (Cat.flatAddr r.program p, !b) := by
  obtain ⟨it, _, he, hd⟩ := p36_wrapItems_decode Cat r.program leaf Δ c.1 h ht
  have hall := rotMap_cut_nodes hwt hlin hs hΔ hla hc
  have hnode : itemIsNode r.program it = true := List.all_eq_true.mp hall it (by rw [he]; simp)
  cases it with
  | wire a => contradiction
  | node p b =>
      have hp : p < r.program.length := of_decide_eq_true hnode
      let j := t.length / 4
      let post := (c.1.reverse.take j).reverse
      have hpost : post.all (itemIsNode r.program) = true := by
        apply List.all_eq_true.mpr
        exact fun y hy => List.all_eq_true.mp hall y (by rw [he]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      have hlen : (Cat.ports r.program post).length = j := by
        rw [(p36_node_at_port Cat r.program hpost).1]
        simp only [post, List.length_reverse, List.length_take]
        exact Nat.min_eq_left (by unfold j; omega)
      refine ⟨_, post, p, b, he, (Disc.wrap.inj hd).2.1, hlen, hp, ?_⟩
      rw [he]
      have hidx := p36_wrapNode_index Cat r.program (c.1.reverse.drop (j+1)).reverse p b post
      rw [hlen] at hidx
      exact hidx

/-- Lookup for a nonempty wrap at any outer position of the rotated content. -/
theorem p36_wrapItems_cup (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {a k : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : (Record.partsAt Cat leg K r a).disc = some Δ)
    {la c : List Item × List Item} (hla : r.exprLegs K a = some la)
    (hc : splitItems r.program k la.2 = some c) (leaf : Disc Letter (Piece P) → Bool)
    {t : List Step} {U X : Word} {χ : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (h : (Disc.wrap U X χ d, t) ∈ discPrunedFamily leaf (wrapItems Cat r.program Δ c.1))
    (ht : t.length < 4 * c.1.length) (hne : X ≠ []) :
    ∃ q, (dualPorts (Cat.ports r.program c.1))[t.length / 4]? = some q ∧
      q.1 < Cat.n0 r.program ∧ 0 < Record.flen Cat K r q.1 ∧ X = portWordAt (Record.tws Cat K r) q := by
  obtain ⟨_, _, p, b, _, hX, _, hp, hq⟩ :=
    p36_wrapItems_rotate Cat hwt hlin hs hΔ hla hc leaf h ht
  obtain ⟨hlo, _, hw, hL⟩ := p36_wrapNode_bounds Cat K r hp b
  exact ⟨_, hq, hlo, (hX ▸ hL : X.length = _) ▸ List.length_pos_of_ne_nil hne, hX.trans hw⟩

/-- Lookup for a nonempty wrap at any outer position of a rotated map. -/
theorem p36_rotWraps_cup (K : RecordKit) (r : Record) {c₁ : List Item}
    (hall : c₁.all (itemIsNode r.program) = true) (leaf : Disc Letter (Piece P) → Bool)
    {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)}
    {t : List Step} {U X : Word} {χ : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (h : (Disc.wrap U X χ d, t) ∈ discPrunedFamily leaf
      (rotWraps Cat r.program oR oL (rotPorts Cat r.program c₁) Δ))
    (ht : t.length < 4 * (rotPorts Cat r.program c₁).length) (hne : X ≠ []) :
    ∃ q, (dualPorts (Cat.ports r.program c₁))[t.length / 4]? = some q ∧
      q.1 < Cat.n0 r.program ∧ 0 < Record.flen Cat K r q.1 ∧ X = portWordAt (Record.tws Cat K r) q := by
  obtain ⟨q, hq, hd⟩ := p36_rotWraps_decode Cat r.program leaf oR oL Δ _ h ht
  have hx := (Disc.wrap.inj hd).2.1
  obtain ⟨hlo, hL, hw, hi, _⟩ := p36_rotWrap_port Cat K r hall hq (hx ▸ hne)
  exact ⟨q, hi, hlo, hL, hx.trans hw⟩

/-- Below the wraps of a content, the remaining path is a position in the earlier disc. -/
theorem p36_wrapItems_inner (leaf : Disc Letter (Piece P) → Bool) (Δ : Disc Letter (Piece P))
    (l : List Item) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (wrapItems Cat ws Δ l)) (ht : 4 * l.length ≤ t.length) :
    (δ, t.drop (4 * l.length)) ∈ discPrunedFamily leaf Δ := by
  rcases p36_wrapItems_source Cat ws leaf Δ l h with ⟨u, hu, rfl⟩ | ⟨pre, it, post, rfl, rfl, _⟩
  · rw [← p36_wrapSteps_length, List.drop_left]
    exact hu
  · rw [p36_wrapSteps_length, List.length_append, List.length_cons] at ht
    omega

/-- Below the wraps of a rotated map, the remaining path is a position in the earlier disc. -/
theorem p36_rotWraps_inner (leaf : Disc Letter (Piece P) → Bool) (oR oL : Option (RotSide P))
    (Δ : Disc Letter (Piece P)) (D : List (ℕ × Bool)) {δ : Disc Letter (Piece P)} {t : List Step}
    (h : (δ, t) ∈ discPrunedFamily leaf (rotWraps Cat ws oR oL D Δ)) (ht : 4 * D.length ≤ t.length) :
    (δ, t.drop (4 * D.length)) ∈ discPrunedFamily leaf Δ := by
  rcases p36_rotWraps_source Cat ws leaf oR oL Δ D h with ⟨u, hu, rfl⟩ | ⟨j, q, hq, rfl, _⟩
  · rw [← p36_wrapSteps_length, List.drop_left]
    exact hu
  · rw [p36_wrapSteps_length] at ht
    have hj := (List.getElem?_eq_some_iff.mp hq).choose
    omega


end SymPlGH.Paper.Section14Composite
