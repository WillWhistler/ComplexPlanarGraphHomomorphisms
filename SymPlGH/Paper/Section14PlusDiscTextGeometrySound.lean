module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryCover
public import SymPlGH.Paper.Section14PlusWrapInserted
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameExpand
public import SymPlGH.Paper.Section14RecordPlusEntryLegAux
public import SymPlGH.Paper.Section14RecordEntranceRunInv
public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt

/-!
# The keys of the wraps of the discs of `D⁺` are occurrences on the paths (Lemma 14.36)

In a closed run, every key of an entry of `Record.wrapEs` whose string is not empty is an occurrence of its node on
the path of the node in the ribbon diagram (`Record.GoodE`): the node is below the number of nodes and the occurrence
is on its path, so that the label key `(1, Y, s, o, 0)` of the bijection `a_o` is defined (`plusWordF`, tag `1`).

* `good_ownKey`: the own occurrence at the cup of a node;
* `good_crossWrapsE`: the blocks of a cut string at a cup (`wrapRefs_get`);
* `Record.childAt`: a child of a node stands at the leaf `childOff` of the expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A good entry**: its string has the length of the node of its key, and if the string is not empty, its key is
an occurrence of its node on the path of the node. -/
def Record.GoodE (x : GeomEntry) : Prop :=
  x.2.1.length = Record.flen Cat K r x.2.2.1 ∧
    (x.2.1 ≠ [] → x.2.2.1 < (Record.ribbonDiagram Cat K r).nNodes ∧
      x.2.2.2 ∈ (Record.ribbonDiagram Cat K r).path x.2.2.1)

/-- Entries moved under a prefix stay good. -/
theorem good_prefE {es : List GeomEntry} (h : ∀ x ∈ es, Record.GoodE Cat K r x) (pre : List Step) :
    ∀ x ∈ prefE pre es, Record.GoodE Cat K r x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

section Closed

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)

include htr hcov hc hinv hflat in
/-- **The own occurrence at a cup** is on the path of its node. -/
theorem good_ownKey {q : ℕ × Bool} {o : ℕ} (hleaf : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (hq : q.1 < Cat.n0 r.program) (pos : List Step) {X : Word} (hX : X = portWordAt (Record.tws Cat K r) q) :
    Record.GoodE Cat K r (pos, X, ownKey q o) := by
  refine ⟨by rw [hX, length_portWordAt]; rfl, fun hne => ?_⟩
  have hL : 0 < Record.flen Cat K r q.1 := by
    have := List.length_pos_of_ne_nil hne
    rw [hX, length_portWordAt] at this
    exact this
  obtain ⟨h1, h2, -⟩ := bend_own_mem_path_closed htr hcov hc hinv hflat (Or.inl rfl) hleaf hq hL
  exact ⟨h1, h2⟩

theorem wrap_pws_flat_single {q : ℕ} (hq : q < r.program.length) (b : Bool) :
    Cat.pws r.program [(Cat.flatAddr r.program q, b)] = oflat Cat r.program q b := by
  simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, port_flat (Cat := Cat) hq, oflat]

include hf ha hb htr hcov hc hinv hflat in
/-- **The blocks of a cut string at a cup** are occurrences on the paths of their nodes. -/
theorem good_crossWrapsE {o i : ℕ} {b : Bool} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0) (cuts : List ℕ) :
    ∀ x ∈ crossWrapsE Cat r o i b cuts, Record.GoodE Cat K r x := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have ht' := List.mem_range.mp ht
  set q := (refsCut Cat r.program (i + 1) i b cuts).getD t (0, false) with hqdef
  have hq : (refsCut Cat r.program (i + 1) i b cuts)[t]? = some q := by
    rw [hqdef, List.getD_eq_getElem _ _ ht', List.getElem?_eq_getElem ht']
  have hqi := p36_refsCut_bound Cat r.program hb (i + 1) i b cuts hi q (List.mem_of_getElem? hq)
  have hmap := congrArg (fun l => l[t]?) (refsAt_map Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts)
  simp only [List.getElem?_map, hq] at hmap
  obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.mp hmap
  have hg : (wrapRefs Cat r o i b cuts).getD t ((0, false), ([], 0)) = z := by
    rw [List.getD_eq_getElem?_getD]
    show ((refsAt Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts)[t]?).getD _ = z
    rw [hz, Option.getD_some]
  have hX : Cat.pws r.program [(Cat.flatAddr r.program q.1, q.2)] =
      portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program q.1, q.2) := by
    rw [wrap_pws_flat_single Cat r hqi]; exact wrap_oflat_word (K := K) hqi q.2
  refine ⟨?_, fun hne => ?_⟩
  · simp only [wrapBlockKey, hg, hz1, ← hqdef]
    rw [hX, length_portWordAt]
  · simp only at hne
    rw [wrap_pws_flat_single Cat r hqi] at hne
    obtain ⟨a, hz', hlo, hp, -⟩ := wrapRefs_get wl hf ha hb htr hcov hc hinv hflat hi hcup cuts hq hne
    have hg' : (wrapRefs Cat r o i b cuts).getD t ((0, false), ([], 0)) = (q, a) := by
      rw [List.getD_eq_getElem?_getD, hz', Option.getD_some]
    simp only [wrapBlockKey, hg']
    exact ⟨hlo, hp⟩

end Closed

/-- **The string of a block has the length of the node of its key.** -/
theorem block_len {o i : ℕ} {b : Bool} (hi : i < r.program.length) (hb : Backward r.program) (cuts : List ℕ) {j : ℕ}
    (hj : j < (refsCut Cat r.program (i + 1) i b cuts).length) :
    (oflat Cat r.program ((refsCut Cat r.program (i + 1) i b cuts).getD j (0, false)).1
      ((refsCut Cat r.program (i + 1) i b cuts).getD j (0, false)).2).length =
      Record.flen Cat K r (wrapBlockKey Cat r o i b cuts j).1 := by
  set q := (refsCut Cat r.program (i + 1) i b cuts).getD j (0, false) with hqdef
  have hq : (refsCut Cat r.program (i + 1) i b cuts)[j]? = some q := by
    rw [hqdef, List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]
  have hqi := p36_refsCut_bound Cat r.program hb (i + 1) i b cuts hi q (List.mem_of_getElem? hq)
  have hmap := congrArg (fun l => l[j]?) (refsAt_map Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts)
  simp only [List.getElem?_map, hq] at hmap
  obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.mp hmap
  have hg : (wrapRefs Cat r o i b cuts).getD j ((0, false), ([], 0)) = z := by
    rw [List.getD_eq_getElem?_getD]
    show ((refsAt Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts)[j]?).getD _ = z
    rw [hz, Option.getD_some]
  simp only [wrapBlockKey, hg, hz1]
  rw [wrap_oflat_word (K := K) hqi q.2, length_portWordAt]

/-! ## The children of a node -/

/-- **A child of a node stands at the leaf `childOff`** of the expansion, and is an earlier node. -/
theorem Record.childAt {i o a : ℕ} {E : ENode} {p : List Step} (h : WrapNodeAt Cat K r i o)
    (hi : r.exprs[i]? = some E) (hch : WrapChild E a p) :
    a < i ∧ WrapNodeAt Cat K r a (Record.childOff Cat K r i p o) := by
  obtain ⟨c, hc, hs⟩ := h
  obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hi
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi', he] at hc'
  obtain ⟨x, hx, hp⟩ := hch.sub hc'
  by_cases ha : a < i
  · rw [if_pos ha] at hx
    refine ⟨ha, x, hx, ?_⟩
    have hxa : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
    rw [Record.childOff, hxa]
    exact hs.of_compressedSub hp
  · rw [if_neg ha] at hx
    exact absurd hx (by simp)

/-! ## The discs of a detached tree -/

mutual
/-- The nodes of the program named by a detached tree lie in the program. -/
def TreeNodesIn (ws : WordProgram) : RTree → Prop
  | .equality cs => ForestNodesIn ws cs
  | .crossing _ p _ c => p < ws.length ∧ TreeNodesIn ws c
  | .readout _ _ p _ => p < ws.length
  | .corner _ => True

/-- The nodes of the program named by a forest lie in the program. -/
def ForestNodesIn (ws : WordProgram) : RForest → Prop
  | .nil => True
  | .cons t rest => TreeNodesIn ws t ∧ ForestNodesIn ws rest
end

mutual
theorem treeNodesIn_of_items (ws : WordProgram) : ∀ (t : RTree) (l : List Item), t.items = some l →
    (∀ it ∈ l, it.InProgram ws) → TreeNodesIn ws t
  | .equality cs, l, h, hl => by
      simp only [RTree.items] at h
      exact forestNodesIn_of_items ws cs l h hl
  | .crossing _ p inv c, l, h, hl => by
      simp only [RTree.items, Option.map_eq_some_iff] at h
      obtain ⟨l', h', rfl⟩ := h
      refine ⟨?_, treeNodesIn_of_items ws c l' h' fun it hit => hl it ?_⟩
      · cases inv
        · exact hl (Item.node p false) (by simp)
        · exact hl (Item.node p false) (by simp)
      · cases inv <;> simp [hit]
  | .readout _ _ p _, l, h, hl => by
      simp only [RTree.items, Option.some.injEq] at h
      subst h
      exact hl (Item.node p false) (by simp)
  | .corner _, l, h, hl => by simp [RTree.items] at h

theorem forestNodesIn_of_items (ws : WordProgram) : ∀ (ts : RForest) (l : List Item), ts.items = some l →
    (∀ it ∈ l, it.InProgram ws) → ForestNodesIn ws ts
  | .nil, _, _, _ => trivial
  | .cons t rest, l, h, hl => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
      exact ⟨treeNodesIn_of_items ws t l₁ h₁ fun it hit => hl it (List.mem_append_left _ hit),
        forestNodesIn_of_items ws rest l₂ h₂ fun it hit => hl it (List.mem_append_right _ hit)⟩
end

section ClosedTrees

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)

include hf ha hb htr hcov hc hinv hflat in
theorem good_detReadE (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j o : ℕ) (G : List ℕ), p < r.program.length →
    WrapReadAt Cat K r i s k d p j o → ∀ x ∈ Record.detReadE Cat K r k d p o G, Record.GoodE Cat K r x
  | 0, p, j, o, G, _, _ => by simp [Record.detReadE]
  | d + 1, p, j, o, G, hp, h => by
      intro x hx
      rcases hs : readoutSplit r.program p with _ | ⟨a, b⟩
      · simp [Record.detReadE, hs] at hx
      simp only [Record.detReadE, hs, List.mem_append] at hx
      obtain ⟨hcup, hnext⟩ := h.step hs
      obtain ⟨hap, hbp⟩ := PlusCatalogue.readoutSplit_kids_lt hb p hp hs
      rcases hx with hx | hx
      · exact good_crossWrapsE Cat K r wl hf ha hb htr hcov hc hinv hflat (by omega) hcup _ x hx
      · exact good_prefE Cat K r (good_detReadE i s k d b j (o + 16) _ (by omega) hnext) _ x hx

include hf ha hb htr hcov hc hinv hflat in
mutual
theorem good_detTreeE (i : ℕ) (s : Bool) : ∀ (t : RTree) (j o : ℕ) (G : List ℕ), TreeNodesIn r.program t →
    WrapTreeAt Cat K r i s t j o → ∀ x ∈ Record.detTreeE Cat K r i s t j o G, Record.GoodE Cat K r x
  | .equality cs, j, o, G, hn, h => by
      simp only [Record.detTreeE]
      exact good_detForestE i s cs j o G hn h.equality
  | .crossing _ p inv c, j, o, G, hn, h => by
      obtain ⟨hcup, hnext⟩ := h.crossing
      intro x hx
      simp only [Record.detTreeE, List.mem_append] at hx
      rcases hx with hx | hx
      · exact good_crossWrapsE Cat K r wl hf ha hb htr hcov hc hinv hflat hn.1 hcup _ x hx
      · exact good_prefE Cat K r (good_detTreeE i s c j (o + 16) _ hn.2 hnext) _ x hx
  | .readout _ k p d, j, o, G, hn, h => by
      simp only [Record.detTreeE]
      exact good_detReadE Cat K r wl hf ha hb htr hcov hc hinv hflat i s k d p j o G hn h.readout
  | .corner _, j, o, G, _, _ => by simp [Record.detTreeE]

theorem good_detForestE (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j o : ℕ) (G : List ℕ), ForestNodesIn r.program ts →
    WrapForestAt Cat K r i s ts j o → ∀ x ∈ Record.detForestE Cat K r i s ts j o G, Record.GoodE Cat K r x
  | .nil, j, o, G, _, _ => by simp [Record.detForestE]
  | .cons t .nil, j, o, G, hn, h => by
      simp only [Record.detForestE]
      exact good_detTreeE i s t j o G hn.1 h.single
  | .cons t (.cons t' ts), j, o, G, hn, h => by
      obtain ⟨tj, rj, htj, hrj, hR, hT⟩ := h.cons
      intro x hx
      simp only [Record.detForestE, htj, hrj, Option.map_some, Option.getD_some, List.mem_append] at hx
      rcases hx with hx | hx
      · exact good_prefE Cat K r (good_detForestE i s (.cons t' ts) tj.2 (o + 6) G hn.2 hR) _ x hx
      · exact good_prefE Cat K r (good_detTreeE i s t (j + 1) _ _ hn.1 hT) _ x hx
end

end ClosedTrees

/-! ## Helpers -/

theorem envParts_disc {i a : ℕ} {Δ : Disc Letter (Piece P)} (h : (Record.envParts Cat K r leg i a).disc = some Δ) :
    a < i ∧ (Record.partsAt Cat leg K r a).disc = some Δ := by
  unfold Record.envParts at h
  by_cases ha : a < i
  · rw [if_pos ha] at h; exact ⟨ha, h⟩
  · rw [if_neg ha] at h; simp at h

theorem rev_decomp {α : Type} (l : List α) (d : α) {j : ℕ} (hj : j < l.length) :
    ∃ pre post, l = pre ++ l.reverse.getD j d :: post ∧ post.length = j := by
  refine ⟨l.take (l.length - 1 - j), l.drop (l.length - j), ?_, by simp; omega⟩
  have hk : l.length - 1 - j < l.length := by omega
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_reverse]
  conv_lhs => rw [← List.take_append_drop (l.length - 1 - j) l]
  congr 1
  rw [List.drop_eq_getElem_cons hk]
  congr 2
  omega

theorem ports_length_of_nodes (ws : WordProgram) : ∀ (l : List Item), l.all (itemIsNode ws) = true →
    (Cat.ports ws l).length = l.length
  | [], _ => rfl
  | it :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have ih := ports_length_of_nodes ws l h.2
      cases it with
      | node p b => simp [PlusCatalogue.ports, PlusCatalogue.itemPorts] at ih ⊢; omega
      | wire a => simp [itemIsNode] at h

theorem all_nodes_mem {ws : WordProgram} {l : List Item} (h : l.all (itemIsNode ws) = true) {it : Item}
    (hit : it ∈ l) : ∃ p b, it = .node p b := by
  have := List.all_eq_true.mp h it hit
  cases it with
  | node p b => exact ⟨p, b, rfl⟩
  | wire a => simp [itemIsNode] at this

theorem compParts_body (na nb : NodeParts P) :
    (∀ Δ, (compParts Cat r.program na nb).disc = some Δ → ∃ bb, nb.body = some bb) ∧
      (∀ bd, (compParts Cat r.program na nb).body = some bd → ∃ bb, nb.body = some bb) := by
  unfold compParts
  split
  · rename_i l b hl hb
    exact ⟨fun _ _ => ⟨b, hb⟩, fun _ _ => ⟨b, hb⟩⟩
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-! ## The nodes of the expressions -/

/-- **The keys of the node `i` are good**, where its disc and its construction (C1) exist. -/
def Record.SoundAt (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → ∀ x ∈ (Record.wrapEs Cat K r leg i o).1, Record.GoodE Cat K r x) ∧
    (∀ b, (Record.partsAt Cat leg K r i).body = some b → ∀ x ∈ (Record.wrapEs Cat K r leg i o).2, Record.GoodE Cat K r x)

theorem sound_disc {E : List GeomEntry} (h : ∀ x ∈ E, Record.GoodE Cat K r x) :
    (∀ x ∈ E, Record.GoodE Cat K r x) ∧ ∀ x ∈ prefE [Step.tens_l] E, Record.GoodE Cat K r x :=
  ⟨h, good_prefE Cat K r h _⟩

section ClosedNodes

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **In a closed run the keys of every node standing in `D⁺` are good** (the wire items at a rotation being excluded
by `rotMap_cut_nodes`). -/
theorem Record.wrapEs_sound : ∀ i o, WrapNodeAt Cat K r i o → Record.SoundAt Cat K r leg i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.SoundAt, partsAt_of_ge Cat K r leg (Nat.le_of_not_lt hi)]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hsub : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i]? = some E → WrapChild E a p →
      (∀ Δ, (Record.envParts Cat K r leg i a).disc = some Δ → ∀ x ∈
        (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])).1,
          Record.GoodE Cat K r x) ∧
      (∀ b, (Record.envParts Cat K r leg i a).body = some b → ∀ x ∈
        (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])).2,
          Record.GoodE Cat K r x) := by
    intro E a p hE hch
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw hE hch
    simp only [Record.envParts, if_pos hai]
    exact ih a hai _ hwa
  have hE0 : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  rw [Record.SoundAt, partsAt_eq Cat leg K r i hi, Record.wrapEs, dif_pos hi]
  change (∀ Δ, (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (Record.envParts Cat K r leg i) i r.exprs[i]).disc = some Δ → _) ∧
    (∀ b, (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (Record.envParts Cat K r leg i) i r.exprs[i]).body = some b → _)
  simp only [dite_eq_ite]
  generalize r.exprs[i] = E at hE0 ⊢
  cases E with
  | cup p =>
      have hleaf := hw.cup hE0
      have hp : p < r.program.length := by
        obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
        obtain ⟨env, henv⟩ := exprLegs_eq_legs K r i hi
        obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
        rw [henv, he] at hl
        simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨-, rfl⟩ := hl
        simpa [Item.InProgram] using hin (Item.node p false) (by simp)
      have hgood : Record.GoodE Cat K r ([], Cat.flatW (r.program.word p), ownKey (Cat.flatAddr r.program p, false) o) :=
        good_ownKey Cat K r htr hcov hc hinv hflat hleaf (Cat.flatAddr_lt r.program p hp) []
          (by
            show Cat.flatW (r.program.word p) = portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, false)
            rw [port_flat (Cat := Cat) hp]; rfl)
      refine ⟨fun _ _ x hx => ?_, fun _ _ x hx => ?_⟩
      · simp only [List.mem_singleton] at hx; subst hx; exact hgood
      · simp only [prefE, List.map_cons, List.map_nil, List.mem_singleton] at hx; subst hx; exact hgood
  | ident p =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | fixed t sr tg =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | fixedMap t sr tg =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | transport p w inv =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | juxt a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ x hx => ?_, fun bd hbd x hx => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, -⟩ := hΔ
        rcases List.mem_append.mp hx with hx | hx
        · exact good_prefE Cat K r ((hsub _ a [Step.tens_l] hE0 .juxtL).1 da hda) _ x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .juxtR).1 db hdb) _ x hx
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, -⟩ := hbd
        rcases List.mem_append.mp hx with hx | hx
        · exact (hsub _ a [Step.tens_l] hE0 .juxtL).2 ba hba x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .juxtR).2 bb hbb) _ x hx
  | mtensor a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ x hx => ?_, fun bd hbd x hx => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, -⟩ := hΔ
        rcases List.mem_append.mp hx with hx | hx
        · exact good_prefE Cat K r ((hsub _ a [Step.tens_l] hE0 .mtensorL).1 da hda) _ x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .mtensorR).1 db hdb) _ x hx
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, -⟩ := hbd
        rcases List.mem_append.mp hx with hx | hx
        · exact (hsub _ a [Step.tens_l] hE0 .mtensorL).2 ba hba x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .mtensorR).2 bb hbb) _ x hx
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da cd hda hcd
        have h := good_prefE Cat K r ((hsub _ a [Step.compL] hE0 .close).1 da hda) [Step.compL]
        exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | scalar c a =>
      simp only [nodeParts]
      simpa using hsub _ a [] hE0 .scalar
  | apply m a =>
      simp only [nodeParts]
      obtain ⟨h1, h2⟩ := compParts_body Cat r (Record.envParts Cat K r leg i a) (Record.envParts Cat K r leg i m)
      have hm := hsub _ m [Step.compR] hE0 .applyR
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · obtain ⟨bb, hbb⟩ := h1 Δ hΔ
        exact good_prefE Cat K r (hm.2 bb hbb) _
      · obtain ⟨bb, hbb⟩ := h2 bd hbd
        exact good_prefE Cat K r (good_prefE Cat K r (hm.2 bb hbb) _) _
  | mcomp a b =>
      simp only [nodeParts, regroupParts]
      have hbm := hsub _ b [Step.compR] hE0 .mcompR
      have ham := hsub _ a [Step.compL] hE0 .mcompL
      obtain ⟨h1, h2⟩ := compParts_body Cat r (Record.envParts Cat K r leg i a) (Record.envParts Cat K r leg i b)
      have hcomp : (∀ Δ, (compParts Cat r.program (Record.envParts Cat K r leg i a)
            (Record.envParts Cat K r leg i b)).disc = some Δ →
          ∀ x ∈ prefE [Step.compR] (if b < i then Record.wrapEs Cat K r leg b (Record.childOff Cat K r i [Step.compR] o)
            else ([], [])).2, Record.GoodE Cat K r x) ∧
        (∀ bd, (compParts Cat r.program (Record.envParts Cat K r leg i a)
            (Record.envParts Cat K r leg i b)).body = some bd →
          ∀ x ∈ prefE [Step.tens_l] (prefE [Step.compR] (if b < i then Record.wrapEs Cat K r leg b
            (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2), Record.GoodE Cat K r x) := by
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · obtain ⟨bb, hbb⟩ := h1 Δ hΔ
          exact good_prefE Cat K r (hbm.2 bb hbb) _
        · obtain ⟨bb, hbb⟩ := h2 bd hbd
          exact good_prefE Cat K r (good_prefE Cat K r (hbm.2 bb hbb) _) _
      rcases hA : (Record.envParts Cat K r leg i a).disc with _ | Δa <;>
        rcases hB : (Record.envParts Cat K r leg i b).port with _ | tb <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only [] <;>
        first
        | (by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
           · simp only [if_pos hc]
             have h := ham.1 Δa hA
             exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
           · simp only [if_neg hc]
             exact hcomp)
        | exact hcomp
  | bend a n =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        have h := good_prefE Cat K r ((hsub _ a [Step.compR, Step.tens_r] hE0 .bend).1 da hda)
          [Step.compR, Step.tens_r, Step.tens_l]
        exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotate a k =>
      simp only [nodeParts]
      rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c <;> simp only []
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      obtain ⟨hai, hda⟩ := envParts_disc Cat K r leg hA
      obtain ⟨la, hla, hc'⟩ := Option.bind_eq_some_iff.mp hC
      have hall := rotMap_cut_nodes (Cat := Cat) (leg := leg) hwt hlin hs hda hla hc'
      have hE : ∀ x ∈ prefE ([Step.compL] ++ p36WrapSteps c.1.length)
          (if a < i then Record.wrapEs Cat K r leg a
            (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) else ([], [])).1 ++
          rotateE Cat r.program c.1 o, Record.GoodE Cat K r x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact good_prefE Cat K r
            ((hsub _ a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] hE0 .rotate).1 da hA) _ x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj' := List.mem_range.mp hj
        obtain ⟨pre, post, hdec, hpost⟩ := rev_decomp c.1 (Item.node 0 false) hj'
        have hmem : c.1.reverse.getD j (.node 0 false) ∈ c.1 := by
          rw [List.getD_eq_getElem _ _ (by simpa using hj')]; exact List.mem_reverse.mp (List.getElem_mem _)
        obtain ⟨p, b, hit⟩ := all_nodes_mem hall hmem
        have hp : p < r.program.length := by
          have := List.all_eq_true.mp hall _ hmem
          rw [hit] at this
          simpa [itemIsNode] using this
        rw [hit] at hdec
        have hallp : post.all (itemIsNode r.program) = true :=
          List.all_eq_true.mpr fun it h => List.all_eq_true.mp hall it (by rw [hdec]; simp [h])
        have hpl : (Cat.ports r.program post).length = j := by
          rw [ports_length_of_nodes Cat r.program post hallp, hpost]
        have hq := p36_wrapNode_index Cat r.program pre p b post
        rw [← hdec, hpl] at hq
        have hg : (dualPorts (Cat.ports r.program c.1)).getD j (0, false) = (Cat.flatAddr r.program p, !b) := by
          rw [List.getD_eq_getElem?_getD, hq, Option.getD_some]
        obtain ⟨-, -, -, hXl⟩ := p36_wrapNode_bounds Cat K r hp b
        refine ⟨?_, fun hne => ?_⟩
        · simp only [hit, hg, ownKey]
          exact hXl
        simp only [hit] at hne
        have hW := hw.rotate_cup hwt hE0 hla hc' hdec hne
        rw [hpl] at hW
        obtain ⟨h1, h2, -⟩ := hW.occurrence htr hcov hc hinv hflat Unit
        simp only [hit, hg, ownKey]
        exact ⟨h1, h2⟩
      exact ⟨fun _ _ => hE, fun _ _ => good_prefE Cat K r hE _⟩
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
        rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;> simp only [hA, Option.map_none,
          Option.map_some]
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      obtain ⟨hai, hda⟩ := envParts_disc Cat K r leg hA
      obtain ⟨la, hla, hc'⟩ := Option.bind_eq_some_iff.mp hC
      have hes := (hsub _ a [Step.compL] hE0 .placeCup).1 da hA
      obtain ⟨-, x, hx, hcup⟩ := hw.placeCup hE0 hla hc'
      have hoff : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
          o + leafCount x + max 1 (Cat.ports r.program c.1).length := by
        obtain ⟨cc, hcc, -⟩ := hw
        obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
        have hcc' := hcc
        rw [plusAt_eq _ _ _ _ _ hi', he] at hcc'
        simp only [PlusCatalogue.nodePlus, hla, hc', if_pos hai, hx, Option.bind_some, Option.map_some,
          Option.some.injEq] at hcc'
        have hxa : Record.xAt Cat K r i = cc := by simp [Record.xAt, hcc]
        rw [Record.childOff, hxa, ← hcc']
        simp only [compressedBase, wrap_id_count]
      rw [hoff]
      have hE : ∀ y ∈ insCupsE (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
          (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
          (wrapBlockKey Cat r (o + leafCount x + max 1 (Cat.ports r.program c.1).length) p false
            (p36InsertCuts Cat r p (Record.gapPlan Cat K r)))
          (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i [Step.compL] o) else ([], [])).1,
          Record.GoodE Cat K r y := by
        have hp : p < r.program.length := by
          obtain ⟨c₁, c₂, -, hlj⟩ := exprLegs_placeCup_of hwt hE0 hai (sa := la.1) (ta := la.2) hla
          obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
          rw [hlj] at hl
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨-, rfl⟩ := hl
          simpa [Item.InProgram] using hin (Item.node p false) (by simp)
        intro y hy
        refine ⟨?_, fun hne => ?_⟩
        · rcases insCupsE_keys (K := plusKinds Cat r.program) _ _ _ _ _ y hy with ⟨z, hz, hyz⟩ | ⟨j, hj, hyz⟩
          · have := (hes z hz).1
            simp only [hyz]
            exact this
          · rw [hyz]
            have hj2 : j < (refsCut Cat r.program (p + 1) p false (p36InsertCuts Cat r p (Record.gapPlan Cat K r))).length := by
              simpa [cupBlocks] using hj
            have := block_len Cat K r (o := o + leafCount x + max 1 (Cat.ports r.program c.1).length) hp hb
              (p36InsertCuts Cat r p (Record.gapPlan Cat K r)) hj2
            simp only [cupBlocks, List.getElem_map]
            rw [← this, List.getD_eq_getElem _ _ hj2]
        · rcases p36_insertCups_keys wl hf ha hb htr hcov hc hinv hflat hp hcup (Record.gapPlan Cat K r) _
            (fun _ => rfl) hy hne with ⟨z, hz, hyz⟩ | hins
          · have := (hes z hz).2
            simp only [hyz] at this hne ⊢
            exact this hne
          · obtain ⟨j, q, -, -, -, -, -, h1, h2, -⟩ := hins
            exact ⟨h1, h2⟩
      exact ⟨fun _ hΔ => by simp only [Option.some.injEq] at hΔ; subst hΔ; exact hE,
        fun _ hb => good_prefE Cat K r hE _⟩
  | detached t w =>
      simp only [nodeParts]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          have hnodes : TreeNodesIn r.program t := by
            obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
            obtain ⟨env, henv⟩ := exprLegs_eq_legs K r i hi
            obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
            rw [henv, he] at hl
            simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hl
            obtain ⟨l, hl, -, rfl⟩ := hl
            refine treeNodesIn_of_items r.program t l hl fun it hit => ?_
            have hd := hin it.dual (List.mem_append_right _ (by
              simp only [dualItems, List.mem_map, List.mem_reverse]; exact ⟨it, hit, rfl⟩))
            cases it <;> simpa [Item.dual, Item.InProgram] using hd
          have hT := good_detTreeE Cat K r wl hf ha hb htr hcov hc hinv hflat i (Cat.side m) t 2
            (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r) hnodes (hw.detached hE0 hm)
          have h := good_prefE Cat K r hT [Step.compR, Step.tens_l]
          exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
        · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · rename_i Δ hΔ
        unfold rotMapDisc at hΔ
        rcases hdJ : (Record.envParts Cat K r leg i j).disc with _ | dJ
        · simp [hdJ] at hΔ
        rcases hR : r.exprLegs K tR with _ | lR
        · simp [hdJ, hR] at hΔ
        rcases hL : r.exprLegs K tL with _ | lL
        · simp [hdJ, hR, hL] at hΔ
        rcases hJ : r.exprLegs K j with _ | lJ
        · simp [hdJ, hR, hL, hJ] at hΔ
        simp only [hdJ, hR, hL, hJ] at hΔ ⊢
        rcases hcJ : splitItems r.program k lJ.2 with _ | cJ
        · simp [hcJ] at hΔ
        rcases hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
        · simp [hcJ, hcR] at hΔ
        rcases hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
        · simp [hcJ, hcR, hcL] at hΔ
        rcases hcLt : splitItems r.program k lL.2 with _ | cLt
        · simp [hcJ, hcR, hcL, hcLt] at hΔ
        rcases hcRt : splitItems r.program k lR.2 with _ | cRt
        · simp [hcJ, hcR, hcL, hcLt, hcRt] at hΔ
        simp only [hcJ, hcR, hcL, hcLt, hcRt] at hΔ ⊢
        split_ifs at hΔ with hall
        rcases hoR : rotSidePieces Cat r.program leg K i 0 3
            (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
            (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
        · simp [hoR] at hΔ
        rcases hoL : rotSidePieces Cat r.program leg K i 1 2
            (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
            (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
        · simp [hoR, hoL] at hΔ
        simp only [hoR, hoL]
        have hin := (hsub _ j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] hE0 .rotMap).1 dJ hdJ
        have hE : ∀ x ∈ rotMapE Cat r.program oR oL cJ.1 (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length)
            (if j < i then Record.wrapEs Cat K r leg j
              (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
              else ([], [])).1, Record.GoodE Cat K r x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
            have ht' := List.mem_range.mp ht
            refine ⟨?_, fun hne => ?_⟩
            · show (Cat.pws r.program [(rotPorts Cat r.program cJ.1).getD t (0, false)]).length =
                ((Cat.plusProgram r.program).word ((rotPorts Cat r.program cJ.1).getD t (0, false)).1).length
              simp [PlusCatalogue.pws, length_portWordAt]
            have hq : (rotPorts Cat r.program cJ.1)[t]? =
                some ((rotPorts Cat r.program cJ.1).getD t (0, false)) := by
              rw [List.getD_eq_getElem _ _ ht', List.getElem?_eq_getElem ht']
            have hW := hw.rotMap_cup hE0 hR hL hJ hcJ hcR hcL hall hq hne
            obtain ⟨h1, h2, -⟩ := hW.occurrence htr hcov hc hinv hflat Unit
            exact ⟨h1, h2⟩
          · exact good_prefE Cat K r hin _ x hx
        exact ⟨fun _ _ => hE, fun _ _ => good_prefE Cat K r hE _⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **Every key of the disc of a node standing in `D⁺` is an occurrence on the path of its node.** -/
theorem Record.wrapKeys_sound {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) :
    ∀ y ∈ Record.wrapKeys Cat K r leg i o, y.2.1 < (Record.ribbonDiagram Cat K r).nNodes ∧
      y.2.2 ∈ (Record.ribbonDiagram Cat K r).path y.2.1 := by
  intro y hy
  obtain ⟨x, hx, hne, rfl⟩ := (Record.mem_wrapKeys Cat K r leg).mp hy
  exact ((Record.wrapEs_sound Cat K r leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs i o hn).1 Δ hΔ x hx).2 hne

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **The key of a wrap** (Rule 2 of Lemma 14.36, the occurrence half): at every wrap or bend of the pruned family of the
disc of a node standing in `D⁺`, by a string that is not empty, the first key at its position is found, and it is an
occurrence of its node on the path of the node, so that the label key of the bijection `a_o` at it is defined. -/
theorem Record.wrapKeys_find_sound {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) (leaf : Disc Letter (Piece P) → Bool)
    {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ) {S : Word} (hS : e.1.str = some S)
    (hne : S ≠ []) :
    ∃ k, (Record.wrapKeys Cat K r leg i o).find? (fun x => decide (x.1 = e.2)) = some (e.2, k) ∧
      k.1 < (Record.ribbonDiagram Cat K r).nNodes ∧ k.2 ∈ (Record.ribbonDiagram Cat K r).path k.1 := by
  obtain ⟨k, hk⟩ := Record.wrapKeys_find Cat K r leg hΔ leaf he hS hne
  exact ⟨k, hk, Record.wrapKeys_sound Cat K r leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs hn hΔ _
    (List.mem_of_find?_eq_some hk)⟩

end ClosedNodes

end SymPlGH.Paper.Section14Composite
