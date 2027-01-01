module

public import SymPlGH.Paper.Section14RecordMoveWBTermTrees

/-!
# The unshaded bigon on records: the vacuum strip joins the crossing on the stem (Theorem 14.10)

When the vacuum of the `L` current `M` of a term leaves the disk, the leaf of the deleted `Q` gets one strip of `[M]`
inside the stack on its stem (`OState.vacTree`). On the record the strip joins the crossing just above the leaf (a
regrouping, proof of Lemma 14.23): `CTree.growAt k x` puts the strip `x` inside the strip just above the leaf `k` as
one strip, or on the bare leaf. It has the contour, the word and the value of the tree with the strip in place of the
leaf (`CTree.growAt_agrees`), and the structure of the state tree with the strip in place of the leaf
(`CTree.Merged.growAt`); so a matching pair of trees stays matching (`CTree.Matches.growAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The strip joined to the strip above a leaf -/

/-- The leaf `k`. -/
def _root_.SymPlGH.Decision.Even.Open.CTree.isLeafOf : CTree → ℕ → Bool
  | .leaf j, k => decide (j = k)
  | _, _ => false

theorem CTree.eq_of_isLeafOf {c : CTree} {k : ℕ} (h : c.isLeafOf k = true) : c = .leaf k := by
  match c, h with
  | .leaf j, h => simp only [CTree.isLeafOf, decide_eq_true_eq] at h; rw [h]

mutual
/-- **The strip `x` inside the strip just above the leaf `k`**, as one strip (the word of `x` first, its first side
after the first side of the strip, its second side before the second side), or on the leaf `k` when no strip is just
above it. -/
def _root_.SymPlGH.Decision.Even.Open.CTree.growAt : CTree → ℕ → Word × List ℕ × List ℕ → CTree
  | .copy cs, k, x => .copy (cs.growAt k x)
  | .strip W a b c, k, x =>
    if c.isLeafOf k then .strip (x.1 ++ W) (a ++ x.2.1) (x.2.2 ++ b) c else .strip W a b (c.growAt k x)
  | .decoder d a, _, _ => .decoder d a
  | .leaf j, k, x => if j = k then .strip x.1 x.2.1 x.2.2 (.leaf j) else .leaf j

/-- The strip `x` joined above the leaf `k` of a forest. -/
def _root_.SymPlGH.Decision.Even.Open.CForest.growAt : CForest → ℕ → Word × List ℕ × List ℕ → CForest
  | .nil, _, _ => .nil
  | .cons t rest, k, x => .cons (t.growAt k x) (rest.growAt k x)
end

/-- The strip `x` on the leaf `k`. -/
def stripOn (x : Word × List ℕ × List ℕ) (k : ℕ) : CTree := .strip x.1 x.2.1 x.2.2 (.leaf k)

/-! ## Joining keeps the contour, the word and the value -/

section Agree

variable (K : StrandKit) (k : ℕ) (x : Word × List ℕ × List ℕ)

mutual
/-- **Joining the strip has the contour of the strip in place of the leaf.** -/
theorem CTree.items_growAt : ∀ t : CTree, (t.growAt k x).items = (t.substAt k (stripOn x k)).items
  | .copy cs => by
      simp only [CTree.growAt, CTree.substAt, CTree.items]
      exact CForest.items_growAt cs
  | .strip W a b c => by
      simp only [CTree.growAt]
      split
      · next h =>
        obtain rfl := CTree.eq_of_isLeafOf h
        simp [CTree.substAt, stripOn, CTree.items]
      · simp only [CTree.substAt, CTree.items, CTree.items_growAt c]
  | .decoder d a => rfl
  | .leaf j => by
      simp only [CTree.growAt, CTree.substAt]
      split
      · next h => subst h; rfl
      · rfl

theorem CForest.items_growAt : ∀ cs : CForest, (cs.growAt k x).items = (cs.substAt k (stripOn x k)).items
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.growAt, CForest.substAt, CForest.items, CTree.items_growAt t, CForest.items_growAt rest]
end

mutual
/-- **Joining the strip has the word of the strip in place of the leaf.** -/
theorem CTree.word_growAt : ∀ t : CTree, (t.growAt k x).word K = (t.substAt k (stripOn x k)).word K
  | .copy cs => by
      simp only [CTree.growAt, CTree.substAt, CTree.word]
      exact CForest.word_growAt cs
  | .strip W a b c => by
      simp only [CTree.growAt]
      split
      · next h =>
        obtain rfl := CTree.eq_of_isLeafOf h
        simp [CTree.substAt, stripOn, CTree.word, WordNode.dualWord_append]
      · simp only [CTree.substAt, CTree.word, CTree.word_growAt c]
  | .decoder d a => rfl
  | .leaf j => by
      simp only [CTree.growAt, CTree.substAt]
      split
      · next h => subst h; rfl
      · rfl

theorem CForest.word_growAt : ∀ cs : CForest, (cs.growAt k x).word K = (cs.substAt k (stripOn x k)).word K
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.growAt, CForest.substAt, CForest.word, CTree.word_growAt t, CForest.word_growAt rest]
end

variable {x}

mutual
/-- **Joining the strip has the value of the strip in place of the leaf.** -/
theorem CTree.val_growAt (hx : x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) :
    ∀ (t : CTree) (p : ℕ) (κ ℓ : ℕ → ℕ), (t.growAt k x).val K p κ ℓ = (t.substAt k (stripOn x k)).val K p κ ℓ
  | .copy cs, p, κ, ℓ => by
      simp only [CTree.growAt, CTree.substAt, CTree.val]
      exact CForest.val_growAt hx cs p κ ℓ
  | .strip W a b c, p, κ, ℓ => by
      simp only [CTree.growAt]
      split
      · next h =>
        obtain rfl := CTree.eq_of_isLeafOf h
        simp only [CTree.substAt, ↓reduceIte, stripOn]
        rw [strip_strip_val K W x.1 a b x.2.1 x.2.2 (.leaf k) p κ ℓ hx.1 hx.2]
      · simp only [CTree.substAt, CTree.val]
        exact Finset.sum_congr rfl fun i _ => by rw [CTree.val_growAt hx c]
  | .decoder d a, _, _, _ => rfl
  | .leaf j, p, κ, ℓ => by
      simp only [CTree.growAt, CTree.substAt]
      split
      · next h => subst h; rfl
      · rfl

theorem CForest.val_growAt (hx : x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) :
    ∀ (cs : CForest) (p : ℕ) (κ ℓ : ℕ → ℕ),
      (cs.growAt k x).val K p κ ℓ = (cs.substAt k (stripOn x k)).val K p κ ℓ
  | .nil, _, _, _ => rfl
  | .cons t rest, p, κ, ℓ => by
      simp only [CForest.growAt, CForest.substAt, CForest.val, CTree.val_growAt hx t, CForest.val_growAt hx rest]
end

end Agree

/-- **Joining the strip agrees with the strip in place of the leaf.** -/
theorem CTree.growAt_agrees (Kt : OpenKit) (s : Bool) (k : ℕ) {x : Word × List ℕ × List ℕ}
    (hx : x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) (t : CTree) :
    CTree.Agrees Kt s (t.substAt k (stripOn x k)) (t.growAt k x) :=
  ⟨(CTree.items_growAt k x t).symm, (CTree.word_growAt _ k x t).symm,
    fun p _ κ ℓ => (CTree.val_growAt _ k hx t p κ ℓ).symm⟩

/-! ## Joining keeps the structure of the state tree -/

theorem stackWord_snoc : ∀ (ps : StripStack) (x : Word × List ℕ × List ℕ),
    stackWord (ps ++ [x]) = x.1 ++ stackWord ps
  | [], x => by simp [stackWord]
  | (W, a, b) :: ps, x => by
      simp only [List.cons_append, stackWord]
      rw [stackWord_snoc ps x, List.append_assoc]

theorem stackA_snoc : ∀ (ps : StripStack) (x : Word × List ℕ × List ℕ), stackA (ps ++ [x]) = stackA ps ++ x.2.1
  | [], x => by simp [stackA]
  | (W, a, b) :: ps, x => by
      simp only [List.cons_append, stackA]
      rw [stackA_snoc ps x, List.append_assoc]

theorem stackB_snoc : ∀ (ps : StripStack) (x : Word × List ℕ × List ℕ), stackB (ps ++ [x]) = x.2.2 ++ stackB ps
  | [], x => by simp [stackB]
  | (W, a, b) :: ps, x => by
      simp only [List.cons_append, stackB]
      rw [stackB_snoc ps x, List.append_assoc]

theorem stackOn_snoc : ∀ (ps : StripStack) (x : Word × List ℕ × List ℕ) (C : CTree),
    stackOn (ps ++ [x]) C = stackOn ps (.strip x.1 x.2.1 x.2.2 C)
  | [], x, C => rfl
  | (W, a, b) :: ps, x, C => by
      simp only [List.cons_append, stackOn]
      rw [stackOn_snoc ps x C]

theorem forestApp_growAt (k : ℕ) (x : Word × List ℕ × List ℕ) : ∀ (xs ys : CForest),
    (forestApp xs ys).growAt k x = forestApp (xs.growAt k x) (ys.growAt k x)
  | .nil, _ => rfl
  | .cons t rest, ys => by
      simp only [forestApp, CForest.growAt]
      rw [forestApp_growAt k x rest ys]

theorem CForest.growAt_ne_nil (k : ℕ) (x : Word × List ℕ × List ℕ) :
    ∀ {cs : CForest}, cs ≠ .nil → cs.growAt k x ≠ .nil
  | .nil, h => absurd rfl h
  | .cons _ _, _ => by simp [CForest.growAt]

mutual
/-- **Joining the strip keeps the structure of the state tree with the strip in place of the leaf.** -/
theorem CTree.Merged.growAt (k : ℕ) {x : Word × List ℕ × List ℕ} (hx : SidesOK [x]) :
    ∀ {t T : CTree}, CTree.Merged t T → CTree.Merged (t.growAt k x) (T.substAt k (stripOn x k))
  | _, _, .leaf j => by
      simp only [CTree.growAt, CTree.substAt]
      split
      · next h =>
        subst h
        have := CTree.Merged.strip [x] (.leaf j) (.leaf j) (List.cons_ne_nil _ _) hx (.leaf j)
        simpa [stackWord, stackA, stackB, stackOn, stripOn] using this
      · exact .leaf j
  | _, _, .decoder d a => by
      simp only [CTree.growAt, CTree.substAt]
      exact .decoder d a
  | _, _, .strip ps c C hne hok h => by
      simp only [CTree.growAt]
      split
      · next hc =>
        obtain rfl := CTree.eq_of_isLeafOf hc
        obtain rfl := merged_leaf_inv h
        rw [stackOn_substAt]
        simp only [CTree.substAt, ↓reduceIte]
        have hok' : SidesOK (ps ++ [x]) := fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact hok y hy
          · exact hx y hy
        have := CTree.Merged.strip (ps ++ [x]) (.leaf k) (.leaf k) (by simp) hok' (.leaf k)
        rw [stackWord_snoc, stackA_snoc, stackB_snoc, stackOn_snoc] at this
        exact this
      · rw [stackOn_substAt]
        exact .strip ps _ _ hne hok (CTree.Merged.growAt k hx h)
  | _, _, .copy cs CS h => by
      simp only [CTree.growAt, CTree.substAt]
      exact .copy _ _ (CForest.MergedF.growAt k hx h)

theorem CForest.MergedF.growAt (k : ℕ) {x : Word × List ℕ × List ℕ} (hx : SidesOK [x]) :
    ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.MergedF (cs.growAt k x) (CS.substAt k (stripOn x k))
  | _, _, .nil => .nil
  | _, _, .cons t T ts TS h hr => by
      simp only [CForest.growAt, CForest.substAt]
      exact .cons _ _ _ _ (CTree.Merged.growAt k hx h) (CForest.MergedF.growAt k hx hr)
  | _, _, .splice cs inner rest hne h => by
      simp only [CForest.substAt, CTree.substAt]
      refine .splice _ _ _ (CForest.substAt_ne_nil k _ hne) ?_
      rw [← forestApp_substAt]
      exact CForest.MergedF.growAt k hx h
end

/-- **A matching pair of trees stays matching** when the state tree gets the strip `x` of a nonempty word in place of
the leaf `k` (occurring once) and the record tree joins it to the strip above the leaf, when the words agree. -/
theorem CTree.Matches.growAt {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Matches Kt s T t) (k : ℕ)
    {x : Word × List ℕ × List ℕ} (hx : SidesOK [x]) (hW : x.1 ≠ []) (hk : k ∈ T.leaves) (hnd : T.leaves.Nodup)
    (hq : (Kt.strand s).q = Kt.q)
    (hw : (T.substAt k (stripOn x k)).word (Kt.strand s) = (t.substAt k (stripOn x k)).word (Kt.strand s)) :
    CTree.Matches Kt s (T.substAt k (stripOn x k)) (t.growAt k x) := by
  have hx' := hx x List.mem_cons_self
  have hSe : (stripOn x k).clean.isEmptyCopy = false := by
    simp [stripOn, CTree.clean, hW, CTree.isEmptyCopy]
  have hSc : (stripOn x k).clean = stripOn x k := by
    simp [stripOn, CTree.clean, hW]
  refine ⟨(h.1.substAt k _ hk hnd hq hw).trans (CTree.growAt_agrees Kt s k hx' t), ?_⟩
  rw [CTree.clean_substAt k hSe, hSc]
  exact CTree.Merged.growAt k hx h.2

/-! ## The words of trees read node by node -/

section Reads

variable {K : StrandKit} {ltr : ℕ → Letter}

mutual
/-- **A tree read node by node has the letters of its legs as its word.** -/
theorem CTree.word_of_nodesRead : ∀ t : CTree, t.NodesRead K ltr → t.word K = t.legs.map ltr
  | .copy cs, h => by
      simp only [CTree.word, CTree.legs]
      exact CForest.word_of_nodesRead cs h
  | .strip W a b c, h => by
      obtain ⟨ha, hb, hc⟩ := h
      simp only [CTree.word, CTree.legs, List.map_append, ha, hb, CTree.word_of_nodesRead c hc]
  | .decoder d a, h => by
      simp only [CTree.word, CTree.legs]
      exact h.symm
  | .leaf _, _ => rfl

theorem CForest.word_of_nodesRead : ∀ cs : CForest, cs.NodesRead K ltr → cs.word K = cs.legs.map ltr
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [CForest.word, CForest.legs, List.map_append, CTree.word_of_nodesRead t h.1,
        CForest.word_of_nodesRead rest h.2]
end

mutual
/-- A tree read node by node with a tree read node by node in place of a leaf is read node by node. -/
theorem CTree.nodesRead_substAt (k : ℕ) {S : CTree} (hS : S.NodesRead K ltr) :
    ∀ t : CTree, t.NodesRead K ltr → (t.substAt k S).NodesRead K ltr
  | .copy cs, h => CForest.nodesRead_substAt k hS cs h
  | .strip W a b c, h => ⟨h.1, h.2.1, CTree.nodesRead_substAt k hS c h.2.2⟩
  | .decoder d a, h => h
  | .leaf j, _ => by
      simp only [CTree.substAt]
      split
      · exact hS
      · trivial

theorem CForest.nodesRead_substAt (k : ℕ) {S : CTree} (hS : S.NodesRead K ltr) :
    ∀ cs : CForest, cs.NodesRead K ltr → (cs.substAt k S).NodesRead K ltr
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.nodesRead_substAt k hS t h.1, CForest.nodesRead_substAt k hS rest h.2⟩
end

/-- **Two trees with one contour, both read node by node, have one word with a tree in place of a leaf.** -/
theorem word_substAt_eq {T t S : CTree} (k : ℕ) (hT : T.NodesRead K ltr) (ht : t.NodesRead K ltr)
    (hS : S.NodesRead K ltr) (hi : T.items = t.items) : (T.substAt k S).word K = (t.substAt k S).word K := by
  rw [CTree.word_of_nodesRead _ (CTree.nodesRead_substAt k hS T hT),
    CTree.word_of_nodesRead _ (CTree.nodesRead_substAt k hS t ht), CTree.legs_eq_items, CTree.legs_eq_items,
    CTree.items_substAt, CTree.items_substAt, hi]

end Reads

/-! ## The structure of the cleaned state tree gives the word -/

section WordMerged

variable (K : StrandKit)

theorem word_stackOn : ∀ (ps : StripStack) (C : CTree),
    (stackOn ps C).word K = WordNode.dualWord (stackWord ps) ++ (C.word K ++ stackWord ps)
  | [], C => by simp [stackOn, stackWord, WordNode.dualWord]
  | (W, a, b) :: ps, C => by
      simp only [stackOn, CTree.word, word_stackOn ps C, stackWord, WordNode.dualWord_append, List.append_assoc]

theorem word_forestApp : ∀ (xs ys : CForest), (forestApp xs ys).word K = xs.word K ++ ys.word K
  | .nil, _ => rfl
  | .cons t rest, ys => by
      simp only [forestApp, CForest.word, word_forestApp rest ys, List.append_assoc]

mutual
/-- **A record tree with the structure of a state tree has its word.** -/
theorem CTree.Merged.word_eq : ∀ {t T : CTree}, CTree.Merged t T → t.word K = T.word K
  | _, _, .leaf _ => rfl
  | _, _, .decoder _ _ => rfl
  | _, _, .strip ps c C _ _ h => by
      simp only [CTree.word, word_stackOn, CTree.Merged.word_eq h]
  | _, _, .copy _ _ h => by
      simp only [CTree.word]
      exact CForest.MergedF.word_eq h

theorem CForest.MergedF.word_eq : ∀ {cs CS : CForest}, CForest.MergedF cs CS → cs.word K = CS.word K
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ h hr => by
      simp only [CForest.word, CTree.Merged.word_eq h, CForest.MergedF.word_eq hr]
  | _, _, .splice _ inner rest _ h => by
      rw [CForest.MergedF.word_eq h, word_forestApp]
      rfl
end

end WordMerged

/-- **A matching pair of trees stays matching** when the state tree gets a strip `x` of a nonempty word in place of
the leaf `k` (occurring once) and the record tree joins it to the strip above the leaf. -/
theorem CTree.Matches.growAt' {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Matches Kt s T t) (k : ℕ)
    {x : Word × List ℕ × List ℕ} (hx : SidesOK [x]) (hW : x.1 ≠ []) (hk : k ∈ T.leaves) (hnd : T.leaves.Nodup) :
    CTree.Matches Kt s (T.substAt k (stripOn x k)) (t.growAt k x) := by
  have hx' := hx x List.mem_cons_self
  have hSe : (stripOn x k).clean.isEmptyCopy = false := by
    simp [stripOn, CTree.clean, hW, CTree.isEmptyCopy]
  have hSc : (stripOn x k).clean = stripOn x k := by
    simp [stripOn, CTree.clean, hW]
  have hSm : CTree.Merged (stripOn x k) (stripOn x k) := by
    have := CTree.Merged.strip [x] (.leaf k) (.leaf k) (List.cons_ne_nil _ _) hx (.leaf k)
    simpa [stackWord, stackA, stackB, stackOn, stripOn] using this
  have hm := CTree.Merged.substAt k hSm h.2
  have e : (T.substAt k (stripOn x k)).clean = T.clean.substAt k (stripOn x k) := by
    rw [CTree.clean_substAt k hSe, hSc]
  refine h.growAt k hx hW hk hnd rfl ?_
  rw [← CTree.word_clean, e, ← hm.word_eq]

end SymPlGH.Paper.Section14Record
