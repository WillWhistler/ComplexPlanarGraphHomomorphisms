module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripFrontier
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagAlign

/-!
# The site of a strip read off the blocks of its node (Section 14.10, Lemma 14.47; Lemma 14.37)

The word nodes of an expression are its leaves that are tables, identities, cups and caps, in the order of the leaves
(`filterMap_leavesFrom_wordNodes`): the cups and the strips of an expression in the order of the leaves (`cupOffs`,
`stripOffs`) are those of its word nodes.

Let the template of a node `i` occupy one block of word nodes in the evaluation expression and one in `D⁺`: the word
nodes of an expression `x'` from the word offset `h'` and the leaf `o'` on in the evaluation expression, those of an
expression `x` from `h` and `o` on in `D⁺`, and the tags of the node `i` exactly on these blocks. Then the number of a
strip among the strips of its node (`Record.privStripIdx`) is its number among the strips of `x'`, the cups of the node
(`Record.pubNodeCups`) are the cups of `x` in order, and the site of the strip `n` of `x'` in `D⁺`
(`Record.privStripSite`) is the cup `2n + 1` of `x`, at its leaf shifted by `o` (`privStripSite_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Lists -/

section Lists

theorem length_filterMap_ite {α β : Type} (f : α → Bool) (v : α → β) :
    ∀ l : List α, (l.filterMap fun e => if f e then some (v e) else none).length = l.countP f
  | [] => rfl
  | a :: l => by
      rw [List.filterMap_cons, List.countP_cons]
      cases h : f a <;> simp [h, length_filterMap_ite f v l]

/-- **The numbers below `M` in a block `[h, h + N)` with a property**, listed in order. -/
theorem filter_range_block (p : ℕ → Bool) {M h N : ℕ} (hM : h + N ≤ M) :
    (List.range M).filter (fun j => decide (h ≤ j ∧ j < h + N) && p j) =
      ((List.range N).filter fun j => p (h + j)).map (h + ·) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = h + N + m := ⟨M - (h + N), by omega⟩
  rw [List.range_add, List.range_add, List.filter_append, List.filter_append, List.filter_map,
    List.filter_map]
  have e1 : (List.range h).filter (fun j => decide (h ≤ j ∧ j < h + N) && p j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    simp only [List.mem_range] at hj
    simp; omega
  have e2 : (List.range m).filter ((fun j => decide (h ≤ j ∧ j < h + N) && p j) ∘ fun x => h + N + x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j _
    simp
  have e3 : (List.range N).filter ((fun j => decide (h ≤ j ∧ j < h + N) && p j) ∘ fun x => h + x) =
      (List.range N).filter fun j => p (h + j) := by
    refine List.filter_congr fun j hj => ?_
    simp only [List.mem_range] at hj
    simp only [Function.comp_apply]
    have : h ≤ h + j ∧ h + j < h + N := ⟨by omega, by omega⟩
    simp [this]
  rw [e1, e2, e3, List.nil_append, List.map_nil, List.append_nil]

/-- **The entries before `k` of a list with a property**, counted by their places. -/
theorem countP_take_range {α : Type} (L : List α) (f : α → Bool) :
    ∀ k ≤ L.length, ((List.range k).filter fun j => (L[j]?.map f).getD false).length = (L.take k).countP f
  | 0, _ => by simp
  | k + 1, hk => by
      have hg : L[k]? = some L[k] := List.getElem?_eq_getElem (by omega)
      rw [List.range_succ, List.filter_append, List.length_append, countP_take_range L f k (by omega),
        List.take_add_one, List.countP_append, hg]
      cases hf : f L[k] <;> simp [hf, hg]

/-- **A list filtered and mapped**: its entries with a property, read off the places with the property. -/
theorem filterMap_ite_range {α β : Type} (f : α → Bool) (v : α → β) (b : β) :
    ∀ L : List α, (L.filterMap fun e => if f e then some (v e) else none) =
      ((List.range L.length).filter fun j => (L[j]?.map f).getD false).map fun j => (L[j]?.map v).getD b
  | [] => rfl
  | a :: L => by
      rw [List.filterMap_cons, filterMap_ite_range f v b L, List.length_cons, List.range_succ_eq_map]
      cases h : f a <;> simp [h, List.filter_cons, List.filter_map, List.map_map, Function.comp_def]

end Lists

/-! ## The cups and the strips are word nodes -/

section Words

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaves of an expression with a property of word nodes are its word nodes with it**, in order. -/
theorem filterMap_leavesFrom_wordNodes (p : CExpr S → Bool) (hocc : ∀ k, p (.occ k) = false)
    (hread : ∀ a, p (.read a) = false) (hsel : ∀ w, p (.select w) = false) :
    ∀ (c : CExpr S) (off o : ℕ), ((leavesFrom c o).filterMap fun e => if p e.2 then some e.1 else none) =
      (wordNodesFrom c off o).filterMap fun e => if p e.2.2 then some e.2.1 else none
  | .comp f g, off, o => by
      simp only [leavesFrom, wordNodesFrom, List.filterMap_append]
      rw [filterMap_leavesFrom_wordNodes p hocc hread hsel f off o,
        filterMap_leavesFrom_wordNodes p hocc hread hsel g (off + nWord f) (o + leafCount f)]
  | .tensor f g, off, o => by
      simp only [leavesFrom, wordNodesFrom, List.filterMap_append]
      rw [filterMap_leavesFrom_wordNodes p hocc hread hsel f off o,
        filterMap_leavesFrom_wordNodes p hocc hread hsel g (off + nWord f) (o + leafCount f)]
  | .occ k, _, _ => by simp [leavesFrom, wordNodesFrom, hocc]
  | .read a, _, _ => by simp [leavesFrom, wordNodesFrom, hread]
  | .select w, _, _ => by simp [leavesFrom, wordNodesFrom, hsel]
  | .table l a b, _, _ => by by_cases hp : p (.table l a b) <;> simp [leavesFrom, wordNodesFrom, hp]
  | .identity q, _, _ => by by_cases hp : p (.identity q) <;> simp [leavesFrom, wordNodesFrom, hp]
  | .cup q, _, _ => by by_cases hp : p (.cup q) <;> simp [leavesFrom, wordNodesFrom, hp]
  | .cap q, _, _ => by by_cases hp : p (.cap q) <;> simp [leavesFrom, wordNodesFrom, hp]

/-- A cup, as a test. -/
def cupB (J : CExpr S) : Bool :=
  match J with
  | .cup _ => true
  | _ => false

/-- A table with a label of the class `stripL`, as a test. -/
def stripTabB (stripL : ℕ → Bool) (J : CExpr S) : Bool :=
  match J with
  | .table l _ _ => stripL l
  | _ => false

theorem eq_cup_of_cupB {J : CExpr S} (h : cupB J = true) : ∃ q, J = .cup q := by
  cases J <;> simp_all [cupB]

/-- **The word node at a place of a block**: the word nodes of a subterm sit, shifted, at consecutive places. -/
theorem getElem?_wordNodes_block {c x : CExpr S} {h o : ℕ}
    (hb : ∀ k o' N, (k, o', N) ∈ wordNodesFrom x 0 0 → (h + k, o + o', N) ∈ wordNodesFrom c 0 0) (j : ℕ)
    (hj : j < nWord x) :
    (wordNodesFrom c 0 0)[h + j]? = ((wordNodesFrom x 0 0)[j]?).map fun e => (h + e.1, o + e.2.1, e.2.2) := by
  have hlen : (wordNodesFrom x 0 0).length = nWord x := by
    simpa using congrArg List.length (offsets_wordNodesFrom x 0 0)
  have hjl : j < (wordNodesFrom x 0 0).length := by omega
  rw [List.getElem?_eq_getElem hjl, Option.map_some]
  have hfst : ((wordNodesFrom x 0 0)[j]).1 = j := fst_getElem_wordNodesFrom x j hjl
  have hm : (h + ((wordNodesFrom x 0 0)[j]).1, o + ((wordNodesFrom x 0 0)[j]).2.1,
      ((wordNodesFrom x 0 0)[j]).2.2) ∈ wordNodesFrom c 0 0 := hb _ _ _ (List.getElem_mem hjl)
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c hm
  have key := List.getElem?_eq_getElem hl
  rw [hg] at key
  simp only at key
  rw [hfst] at key ⊢
  exact key

/-- **The last place of a block** lies within the word nodes of the expression. -/
theorem le_nWord_of_block {c x : CExpr S} {h o : ℕ}
    (hb : ∀ k o' N, (k, o', N) ∈ wordNodesFrom x 0 0 → (h + k, o + o', N) ∈ wordNodesFrom c 0 0)
    (hx : 0 < nWord x) : h + nWord x ≤ nWord c := by
  have hlen : (wordNodesFrom x 0 0).length = nWord x := by
    simpa using congrArg List.length (offsets_wordNodesFrom x 0 0)
  have h1 := getElem?_wordNodes_block hb (nWord x - 1) (by omega)
  rw [List.getElem?_eq_getElem (l := wordNodesFrom x 0 0) (i := nWord x - 1) (by omega), Option.map_some] at h1
  have := (getElem?_eq_some_iff.mp h1).1
  have hlenc : (wordNodesFrom c 0 0).length = nWord c := by
    simpa using congrArg List.length (offsets_wordNodesFrom c 0 0)
  omega

end Words

section Offs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The cups of an expression are its cup word nodes.** -/
theorem cupOffs_wordNodes (c : CExpr R₀.signature) :
    cupOffs c 0 = (wordNodesFrom c 0 0).filterMap fun e => if cupB e.2.2 then some e.2.1 else none := by
  rw [← filterMap_leavesFrom_wordNodes cupB (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c 0 0]
  unfold cupOffs
  refine List.filterMap_congr rfl fun e _ => ?_
  obtain ⟨a, J⟩ := e
  cases J <;> rfl

/-- **The strips of an expression are its strip word nodes.** -/
theorem stripOffs_wordNodes (stripL : ℕ → Bool) (c : CExpr R₀.signature) :
    stripOffs stripL c 0 =
      (wordNodesFrom c 0 0).filterMap fun e => if stripTabB stripL e.2.2 then some e.2.1 else none := by
  rw [← filterMap_leavesFrom_wordNodes (stripTabB stripL) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c 0 0]
  unfold stripOffs
  refine List.filterMap_congr rfl fun e _ => ?_
  obtain ⟨a, J⟩ := e
  cases J <;> simp [stripTabB] <;> congr

/-- **The strips of an expression are at distinct leaves.** -/
theorem stripOffs_nodup (stripL : ℕ → Bool) (c : CExpr R₀.signature) : (stripOffs stripL c 0).Nodup := by
  have hs : ∀ l : List (ℕ × CExpr R₀.signature),
      (l.filterMap fun e => if stripTabB stripL e.2 then some e.1 else none).Sublist (l.map Prod.fst) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.filterMap_cons, List.map_cons]
        cases h : stripTabB stripL a.2
        · simpa using ih.cons a.1
        · simpa using ih.cons_cons a.1
  have he : stripOffs stripL c 0 =
      (leavesFrom c 0).filterMap fun e => if stripTabB stripL e.2 then some e.1 else none := by
    unfold stripOffs
    refine List.filterMap_congr rfl fun e _ => ?_
    obtain ⟨a, J⟩ := e
    cases J <;> simp [stripTabB] <;> congr
  rw [he]
  exact (hs _).nodup (leavesFrom_nodup c 0)

end Offs

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool)

theorem stripAtB_eq (trL : ℕ) (c : CExpr P.R.signature) (j : ℕ) :
    stripAtB slL trL c j =
      (((wordNodesFrom c 0 0)[j]?).map fun e => stripTabB (fun l => l != trL && slL l) e.2.2).getD false := by
  unfold stripAtB
  cases (wordNodesFrom c 0 0)[j]? with
  | none => rfl
  | some e =>
      obtain ⟨a, b, J⟩ := e
      cases J <;> rfl

theorem cupAtB_eq (c : CExpr P.R.signature) (j : ℕ) :
    cupAtB c j = (((wordNodesFrom c 0 0)[j]?).map fun e => cupB e.2.2).getD false := by
  unfold cupAtB
  cases (wordNodesFrom c 0 0)[j]? with
  | none => rfl
  | some e =>
      obtain ⟨a, b, J⟩ := e
      cases J <;> rfl

/-- The offsets of the word nodes with their tags are the offsets of the word nodes. -/
theorem fst_wordTags_tokens (c : CExpr P.R.signature) (A : List CToken) (hA : c.tokens.length ≤ A.length) :
    (wordTagsFrom (c.tokens.zip A) 0 0).map Prod.fst = List.range (nWord c) := by
  have h1 := congrArg (List.map Prod.fst) (map_wordTags c A hA)
  simp only [List.map_map] at h1
  have h2 : (Prod.fst ∘ fun x : ℕ × ℕ × CToken × CToken => (x.1, x.2.1, x.2.2.1)) = Prod.fst := rfl
  have h3 : (Prod.fst ∘ fun e : ℕ × ℕ × CExpr P.R.signature => (e.1, e.2.1, nodeTok e.2.2)) = Prod.fst := rfl
  rw [h2, h3, offsets_wordNodesFrom] at h1
  rw [h1, List.range_eq_range']

/-- **The tagged word nodes of a node with an offset property**, when the tags of the node are exactly on a block:
their offsets are those of the block with the property. -/
theorem wordTags_block_filter (c : CExpr P.R.signature) (A : List CToken) (hA : c.tokens.length ≤ A.length)
    (i h N : ℕ) (hN : h + N ≤ nWord c)
    (hi : ∀ x ∈ wordTagsFrom (c.tokens.zip A) 0 0, x.2.2.2.1 = i ↔ (h ≤ x.1 ∧ x.1 < h + N)) (p : ℕ → Bool) :
    ((wordTagsFrom (c.tokens.zip A) 0 0).filter fun x => x.2.2.2.1 == i && p x.1).map Prod.fst =
      ((List.range N).filter fun j => p (h + j)).map (h + ·) := by
  have hc : ((wordTagsFrom (c.tokens.zip A) 0 0).filter fun x => x.2.2.2.1 == i && p x.1) =
      (wordTagsFrom (c.tokens.zip A) 0 0).filter ((fun j => decide (h ≤ j ∧ j < h + N) && p j) ∘ Prod.fst) := by
    refine List.filter_congr fun x hx => ?_
    have := hi x hx
    simp only [Function.comp_apply]
    by_cases hx' : x.2.2.2.1 = i
    · have hb : h ≤ x.1 ∧ x.1 < h + N := this.mp hx'
      simp [hx', hb]
    · have hb : ¬(h ≤ x.1 ∧ x.1 < h + N) := fun h' => hx' (this.mpr h')
      simp [hx', hb]
  rw [hc, ← List.filter_map, fst_wordTags_tokens c A hA]
  exact filter_range_block p hN

/-- **The site of a strip is the cup `2n + 1` of the block of its node in `D⁺`** (Lemma 14.47): when the
template of the node `i` occupies the word nodes of `x'` from the word offset `h'` and the leaf `o'` on in the
evaluation expression and those of `x` from `h` and `o` on in `D⁺`, with the tags of the node `i` exactly there, the
strip `n` of `x'` (its word node `k`, at the leaf `os` of `x'`) has its site in `D⁺` at the cup `2n + 1` of `x`: the
cup word node of `D⁺` at the leaf `o + oc`, `oc` the leaf of that cup in `x`. -/
theorem privStripSite_block (r : Record) (i : ℕ)
    (hP : (Record.evalWith Cat Ev K starts r).2.tokens.length ≤ (Record.privTags Cat Ev K starts r).length)
    (hQ : (Record.plusD Cat K r).tokens.length ≤ (Record.pubTags Cat K r).length)
    {x' x : CExpr P.R.signature} {h' o' h o : ℕ}
    (hPb : ∀ k oo N, (k, oo, N) ∈ wordNodesFrom x' 0 0 →
      (h' + k, o' + oo, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hQb : ∀ k oo N, (k, oo, N) ∈ wordNodesFrom x 0 0 → (h + k, o + oo, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hPi : ∀ y ∈ Record.privWordTags Cat Ev K starts r, y.2.2.2.1 = i ↔ (h' ≤ y.1 ∧ y.1 < h' + nWord x'))
    (hQi : ∀ y ∈ Record.pubWordTags Cat K r, y.2.2.2.1 = i ↔ (h ≤ y.1 ∧ y.1 < h + nWord x))
    {k os l : ℕ} {s t : ℕ × Bool} (hk : (k, os, CExpr.table l s t) ∈ wordNodesFrom x' 0 0)
    (hl : (l != Cat.transLabel && slL l) = true) {n : ℕ}
    (hn : (stripOffs (fun l => l != Cat.transLabel && slL l) x' 0)[n]? = some os) {oc : ℕ}
    (hc : (cupOffs x 0)[2 * n + 1]? = some oc) :
    ∃ (hh : ℕ) (q : ℕ × Bool), Record.privStripSite Cat Ev K starts slL r (h' + k) = some (hh, o + oc, .cup q) ∧
      (hh, o + oc, .cup q) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧ (oc, .cup q) ∈ leavesFrom x 0 := by
  have hlenP : (wordNodesFrom x' 0 0).length = nWord x' := by
    simpa using congrArg List.length (offsets_wordNodesFrom x' 0 0)
  have hlenQ : (wordNodesFrom x 0 0).length = nWord x := by
    simpa using congrArg List.length (offsets_wordNodesFrom x 0 0)
  -- the strip in its block
  obtain ⟨hkl, hkg⟩ := getElem_wordNodesFrom x' hk
  simp only at hkl hkg
  have hkN : k < nWord x' := by omega
  have hNP := le_nWord_of_block hPb (by omega)
  -- the tag of the strip names the node `i`
  have hWPfst := fst_wordTags_tokens (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r) hP
  have hWPlen : (Record.privWordTags Cat Ev K starts r).length = nWord (Record.evalWith Cat Ev K starts r).2 := by
    have := congrArg List.length hWPfst
    simp only [List.length_map, List.length_range] at this
    exact this
  have hWPr : (Record.privWordTags Cat Ev K starts r).map Prod.fst =
      List.range (Record.privWordTags Cat Ev K starts r).length := by
    rw [hWPlen]; exact hWPfst
  have hoff : h' + k < (Record.privWordTags Cat Ev K starts r).length := by omega
  have hfind := find?_offset _ hWPr (h' + k) hoff
  have hfst1 : ((Record.privWordTags Cat Ev K starts r)[h' + k]'hoff).1 = h' + k := by
    have := congrArg (fun l => l[h' + k]?) hWPr
    simp only [List.getElem?_map, List.getElem?_eq_getElem hoff, List.getElem?_range hoff, Option.map_some,
      Option.some.injEq] at this
    exact this
  have hnode : ((Record.privWordTags Cat Ev K starts r)[h' + k]'hoff).2.2.2.1 = i :=
    (hPi _ (List.getElem_mem hoff)).mpr (by rw [hfst1]; omega)
  have htag : Record.privTagOf Cat Ev K starts r (h' + k, 0, .cup (0, false)) =
      some ((Record.privWordTags Cat Ev K starts r)[h' + k]'hoff).2.2.2 := by
    unfold Record.privTagOf
    rw [hfind]; rfl
  -- the number of the strip among the strips of its node
  have hidx : Record.privStripIdx Cat Ev K starts slL r i (h' + k) =
      ((wordNodesFrom x' 0 0).take k).countP fun e => stripTabB (fun l => l != Cat.transLabel && slL l) e.2.2 := by
    unfold Record.privStripIdx
    have hf : ((Record.privWordTags Cat Ev K starts r).filter fun y =>
          decide (y.1 < h' + k) && y.2.2.2.1 == i &&
            stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 y.1) =
        (Record.privWordTags Cat Ev K starts r).filter fun y =>
          y.2.2.2.1 == i &&
            (decide (y.1 < h' + k) && stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 y.1) := by
      refine List.filter_congr fun y _ => ?_
      cases decide (y.1 < h' + k) <;> cases y.2.2.2.1 == i <;> rfl
    rw [hf, ← List.length_map (f := Prod.fst)]
    rw [show Record.privWordTags Cat Ev K starts r = wordTagsFrom ((Record.evalWith Cat Ev K starts r).2.tokens.zip
      (Record.privTags Cat Ev K starts r)) 0 0 from rfl] at hPi ⊢
    have hb := wordTags_block_filter _ _ hP i h' (nWord x') hNP hPi
      (fun j => decide (j < h' + k) && stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 j)
    rw [hb, List.length_map,
      ← countP_take_range (wordNodesFrom x' 0 0) _ k (by omega)]
    have hsplit : nWord x' = k + (nWord x' - k) := by omega
    rw [hsplit, List.range_add, List.filter_append]
    have e2 : (List.map (fun x => k + x) (List.range (nWord x' - k))).filter
        (fun j => decide (h' + j < h' + k) &&
          stripAtB slL Cat.transLabel (Record.evalWith Cat Ev K starts r).2 (h' + j)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
      simp
    rw [e2, List.append_nil]
    congr 1
    refine List.filter_congr fun j hj => ?_
    simp only [List.mem_range] at hj
    have hjk : h' + j < h' + k := by omega
    simp only [hjk, decide_true, Bool.true_and]
    rw [stripAtB_eq, getElem?_wordNodes_block hPb j (by omega), Option.map_map]
    rfl
  -- that number is `n`
  have hstripE : stripTabB (fun l => l != Cat.transLabel && slL l) (CExpr.table (S := P.R.signature) l s t) = true :=
    hl
  have hfmP : stripOffs (fun l => l != Cat.transLabel && slL l) x' 0 =
      ((wordNodesFrom x' 0 0).take k).filterMap
          (fun e => if stripTabB (fun l => l != Cat.transLabel && slL l) e.2.2 then some e.2.1 else none) ++
        os :: ((wordNodesFrom x' 0 0).drop (k + 1)).filterMap
          (fun e => if stripTabB (fun l => l != Cat.transLabel && slL l) e.2.2 then some e.2.1 else none) := by
    rw [stripOffs_wordNodes]
    conv_lhs => rw [← List.take_append_drop k (wordNodesFrom x' 0 0), List.drop_eq_getElem_cons hkl]
    rw [List.filterMap_append, List.filterMap_cons, hkg]
    simp [hstripE]
  have hn' : n = ((wordNodesFrom x' 0 0).take k).countP
      fun e => stripTabB (fun l => l != Cat.transLabel && slL l) e.2.2 := by
    have h1 : (stripOffs (fun l => l != Cat.transLabel && slL l) x' 0)[((wordNodesFrom x' 0 0).take k).countP
        fun e => stripTabB (fun l => l != Cat.transLabel && slL l) e.2.2]? = some os := by
      rw [hfmP, List.getElem?_append_right (by rw [length_filterMap_ite]), length_filterMap_ite, Nat.sub_self]
      rfl
    have hlt : n < (stripOffs (fun l => l != Cat.transLabel && slL l) x' 0).length :=
      (List.getElem?_eq_some_iff.mp hn).1
    exact ((stripOffs_nodup _ x').getElem?_inj hlt).mp (hn.trans h1.symm)
  -- the cup `2n + 1` of `x`
  have hcupsW := filterMap_ite_range (fun e : ℕ × ℕ × CExpr P.R.signature => cupB e.2.2)
    (fun e => e.2.1) 0 (wordNodesFrom x 0 0)
  rw [← cupOffs_wordNodes] at hcupsW
  rw [hcupsW, List.getElem?_map] at hc
  obtain ⟨j, hj, hjv⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨hjr, hjc⟩ := List.mem_filter.mp (List.mem_of_getElem? hj)
  simp only [List.mem_range] at hjr
  rw [List.getElem?_eq_getElem hjr] at hjc hjv
  simp only [Option.map_some, Option.getD_some] at hjc hjv
  obtain ⟨q, hq⟩ := eq_cup_of_cupB hjc
  have hjfst : ((wordNodesFrom x 0 0)[j]).1 = j := fst_getElem_wordNodesFrom x j hjr
  have hNQ := le_nWord_of_block hQb (by omega)
  -- the cups of the node `i` are those of `x`
  have hcups : Record.pubNodeCups Cat K r i =
      ((List.range (nWord x)).filter fun j => (((wordNodesFrom x 0 0)[j]?).map fun e => cupB e.2.2).getD false).map
        (h + ·) := by
    unfold Record.pubNodeCups
    rw [show Record.pubWordTags Cat K r = wordTagsFrom ((Record.plusD Cat K r).tokens.zip
      (Record.pubTags Cat K r)) 0 0 from rfl] at hQi ⊢
    rw [wordTags_block_filter _ _ hQ i h (nWord x) hNQ hQi]
    congr 1
    refine List.filter_congr fun j hj => ?_
    simp only [List.mem_range] at hj
    rw [cupAtB_eq, getElem?_wordNodes_block hQb j hj, Option.map_map]
    rfl
  have hcup2 : (Record.pubNodeCups Cat K r i)[2 * n + 1]? = some (h + j) := by
    rw [hcups, List.getElem?_map, ← hlenQ, hj]; rfl
  have hwD : (wordNodesFrom (Record.plusD Cat K r) 0 0)[h + j]? = some (h + j, o + oc, .cup q) := by
    rw [getElem?_wordNodes_block hQb j (by omega), List.getElem?_eq_getElem hjr, Option.map_some, hjfst, hjv, hq]
  refine ⟨h + j, q, ?_, List.mem_of_getElem? hwD, ?_⟩
  · unfold Record.privStripSite
    rw [htag, Option.bind_some, hnode, hidx, ← hn', hcup2, Option.bind_some, hwD]
  · have hm : (((wordNodesFrom x 0 0)[j]).1, ((wordNodesFrom x 0 0)[j]).2.1, ((wordNodesFrom x 0 0)[j]).2.2) ∈
        wordNodesFrom x 0 0 := List.getElem_mem hjr
    have := mem_leavesFrom_of_wordNodes x hm
    rwa [hjv, hq] at this

/-- **The tags of the evaluation expression are distinct** at a record whose nodes below the root are listed without
repetition. -/
theorem nodup_privTags (r : Record) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    (Record.privTags Cat Ev K starts r).Nodup := by
  have hI := plusFromT_tagInv r (Record.privTm Cat Ev K starts r)
    (fun k e => segRefs_evalTemplate Cat Ev K _ r (r.exprLegs K) k e) 0 [] r.exprs rfl
    (fun k hk => by simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some])
    (fun k A f h => by simp at h)
  unfold Record.privTags
  cases hA : (plusFromT (fun k e => tagTm k (Record.privTm Cat Ev K starts r k e)) 0 [] r.exprs).getD r.rootNode
      none with
  | none => simp
  | some A =>
      have hlt : r.rootNode < r.exprs.length := by
        by_contra hc
        have hl := length_plusFromT (fun k e => tagTm k (Record.privTm Cat Ev K starts r k e)) 0 [] r.exprs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at hl; omega)] at hA
        cases hA
      exact (hI r.rootNode A _ hA (by omega) hbelow).1

end Record

end SymPlGH.Paper.Section14Record
