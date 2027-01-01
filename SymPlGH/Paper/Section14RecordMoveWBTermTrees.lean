module

public import SymPlGH.Paper.Section14RecordMoveWBTermForm

/-!
# The unshaded bigon on records: a tree in place of a corner leaf (Theorem 14.10)

The steps of one term of the unshaded bigon put strips on corner leaves: the vacuum of `L` leaves the disk on the
stem of the deleted `Q` (one strip of `[M]` on its leaf), and the string carried across `F₁` visits the leaves of `F₁`.
On a record this is a tree in place of a corner leaf (`RTree.atCorner`), and the tree of the diagram it stands for is
the tree of the diagram with that tree in place of the leaf (`RTree.toCTree_atCorner`). The structure of the cleaned
state tree (`CTree.Merged`) and the agreement of two trees (`CTree.Agrees`) survive putting one tree in place of a
leaf on both sides (`CTree.Merged.substAt`, `CTree.clean_substAt`, `CTree.Agrees.substAt`, `CTree.Matches.substAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## A tree in place of a corner leaf of a record tree -/

mutual
/-- **A tree in place of the corner leaf `k`.** -/
def RTree.atCorner : RTree → ℕ → RTree → RTree
  | .equality cs, k, s => .equality (cs.atCorner k s)
  | .crossing key p inv t, k, s => .crossing key p inv (t.atCorner k s)
  | .readout key k' p dd, _, _ => .readout key k' p dd
  | .corner c, k, s => if c = k then s else .corner c

/-- A tree in place of the corner leaf `k` of a forest. -/
def RForest.atCorner : RForest → ℕ → RTree → RForest
  | .nil, _, _ => .nil
  | .cons t rest, k, s => .cons (t.atCorner k s) (rest.atCorner k s)
end

mutual
/-- **The tree of the diagram of a tree with a tree in place of a corner leaf.** -/
theorem RTree.toCTree_atCorner (ws : WordProgram) (nm : Naming) (k : ℕ) (s : RTree) :
    ∀ t : RTree, (t.atCorner k s).toCTree ws nm = (t.toCTree ws nm).substAt k (s.toCTree ws nm)
  | .equality cs => by
      simp only [RTree.atCorner, RTree.toCTree, CTree.substAt]
      rw [RForest.toCForest_atCorner ws nm k s cs]
  | .crossing key p inv c => by
      simp only [RTree.atCorner, RTree.toCTree, CTree.substAt]
      rw [RTree.toCTree_atCorner ws nm k s c]
  | .readout key k' p dd => by
      simp only [RTree.atCorner]
      refine (CTree.substAt_of_not_mem k _ _ ?_).symm
      rw [RTree.leaves_toCTree]
      simp [RTree.cornerNames]
  | .corner c => by
      simp only [RTree.atCorner, RTree.toCTree, CTree.substAt]
      split <;> rfl

theorem RForest.toCForest_atCorner (ws : WordProgram) (nm : Naming) (k : ℕ) (s : RTree) :
    ∀ cs : RForest, (cs.atCorner k s).toCForest ws nm = (cs.toCForest ws nm).substAt k (s.toCTree ws nm)
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.atCorner, RForest.toCForest, CForest.substAt]
      rw [RTree.toCTree_atCorner ws nm k s t, RForest.toCForest_atCorner ws nm k s rest]
end

/-! ## Substitution and the structure of a cleaned tree -/

/-- A stack of strips with a tree in place of a leaf of its inner tree. -/
theorem stackOn_substAt (k : ℕ) (S : CTree) : ∀ (ps : StripStack) (C : CTree),
    (stackOn ps C).substAt k S = stackOn ps (C.substAt k S)
  | [], _ => rfl
  | (W, a, b) :: ps, C => by
      simp only [stackOn, CTree.substAt]
      rw [stackOn_substAt k S ps C]

theorem forestApp_substAt (k : ℕ) (S : CTree) : ∀ (xs ys : CForest),
    (forestApp xs ys).substAt k S = forestApp (xs.substAt k S) (ys.substAt k S)
  | .nil, _ => rfl
  | .cons t rest, ys => by
      simp only [forestApp, CForest.substAt]
      rw [forestApp_substAt k S rest ys]

theorem CForest.substAt_ne_nil (k : ℕ) (S : CTree) : ∀ {cs : CForest}, cs ≠ .nil → cs.substAt k S ≠ .nil
  | .nil, h => absurd rfl h
  | .cons _ _, _ => by simp [CForest.substAt]

mutual
/-- **The structure of a cleaned state tree survives a tree in place of a leaf** on both sides. -/
theorem CTree.Merged.substAt (k : ℕ) {s S : CTree} (hs : CTree.Merged s S) :
    ∀ {t T : CTree}, CTree.Merged t T → CTree.Merged (t.substAt k s) (T.substAt k S)
  | _, _, .leaf j => by
      simp only [CTree.substAt]
      split
      · exact hs
      · exact .leaf j
  | _, _, .decoder d a => by
      simp only [CTree.substAt]
      exact .decoder d a
  | _, _, .strip ps c C hne hok h => by
      simp only [CTree.substAt]
      rw [stackOn_substAt]
      exact .strip ps _ _ hne hok (CTree.Merged.substAt k hs h)
  | _, _, .copy cs CS h => by
      simp only [CTree.substAt]
      exact .copy _ _ (CForest.MergedF.substAt k hs h)

theorem CForest.MergedF.substAt (k : ℕ) {s S : CTree} (hs : CTree.Merged s S) :
    ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.MergedF (cs.substAt k s) (CS.substAt k S)
  | _, _, .nil => .nil
  | _, _, .cons t T ts TS h hr => by
      simp only [CForest.substAt]
      exact .cons _ _ _ _ (CTree.Merged.substAt k hs h) (CForest.MergedF.substAt k hs hr)
  | _, _, .splice cs inner rest hne h => by
      simp only [CForest.substAt, CTree.substAt]
      refine .splice _ _ _ (CForest.substAt_ne_nil k S hne) ?_
      rw [← forestApp_substAt]
      exact CForest.MergedF.substAt k hs h
end

/-- A tree in place of a leaf is an empty equality tensor only where the tree was one, when the tree put in is not. -/
theorem CTree.isEmptyCopy_substAt (k : ℕ) {S : CTree} (hS : S.isEmptyCopy = false) :
    ∀ u : CTree, (u.substAt k S).isEmptyCopy = u.isEmptyCopy
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ _ => rfl
  | .decoder _ _ => rfl
  | .leaf j => by
      simp only [CTree.substAt]
      split
      · exact hS
      · rfl

theorem CForest.collapse_substAt (k : ℕ) (S : CTree) (cs : CForest) :
    cs.collapse.substAt k S = (cs.substAt k S).collapse := by
  match cs with
  | .nil => rfl
  | .cons t .nil => rfl
  | .cons t (.cons u rest) => rfl

mutual
/-- **Cleaning commutes with a tree in place of a leaf**, when the tree put in does not clean to an empty equality
tensor. -/
theorem CTree.clean_substAt (k : ℕ) {S : CTree} (hS : S.clean.isEmptyCopy = false) :
    ∀ T : CTree, (T.substAt k S).clean = T.clean.substAt k S.clean
  | .copy cs => by
      simp only [CTree.substAt, CTree.clean_copy]
      rw [CForest.clean_substAt k hS cs, CForest.collapse_substAt]
  | .strip W a b c => by
      simp only [CTree.substAt]
      by_cases h : W = [] ∧ a = [] ∧ b = []
      · obtain ⟨rfl, rfl, rfl⟩ := h
        rw [CTree.clean_strip_nil, CTree.clean_strip_nil, CTree.clean_substAt k hS c]
      · rw [CTree.clean_strip _ h, CTree.clean_strip _ h, CTree.clean_substAt k hS c]
        rfl
  | .decoder d a => rfl
  | .leaf j => by
      by_cases h : j = k
      · subst h; simp [CTree.substAt, CTree.clean]
      · simp [CTree.substAt, CTree.clean, h]

theorem CForest.clean_substAt (k : ℕ) {S : CTree} (hS : S.clean.isEmptyCopy = false) :
    ∀ cs : CForest, (cs.substAt k S).clean = cs.clean.substAt k S.clean
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.substAt, CForest.clean]
      rw [CTree.clean_substAt k hS t, CTree.isEmptyCopy_substAt k hS, CForest.clean_substAt k hS rest]
      split <;> rfl
end

/-! ## Substitution and the agreement of two trees -/

/-- **Two agreeing trees agree with one tree in place of a leaf** `k` occurring once, when the words agree. -/
theorem CTree.Agrees.substAt {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Agrees Kt s T t) (k : ℕ) (S : CTree)
    (hk : k ∈ T.leaves) (hnd : T.leaves.Nodup) (hq : (Kt.strand s).q = Kt.q)
    (hw : (T.substAt k S).word (Kt.strand s) = (t.substAt k S).word (Kt.strand s)) :
    CTree.Agrees Kt s (T.substAt k S) (t.substAt k S) := by
  obtain ⟨hi, -, hv⟩ := h
  have hl : T.leaves = t.leaves := by rw [CTree.leaves_eq_items, CTree.leaves_eq_items, hi]
  refine ⟨by rw [CTree.items_substAt, CTree.items_substAt, hi], hw, fun p hp κ ℓ => ?_⟩
  have hp' : p < (Kt.strand s).q := by rw [hq]; exact hp
  rw [CTree.val_substAt' k S T hk hnd p hp' κ ℓ, CTree.val_substAt' k S t (hl ▸ hk) (hl ▸ hnd) p hp' κ ℓ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hv p hp]

/-- **A matching pair of trees matches with one tree in place of a leaf** `k` occurring once, when that tree has
itself as its structure and does not clean to an empty equality tensor, and the words agree. -/
theorem CTree.Matches.substAt {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Matches Kt s T t) (k : ℕ)
    (S : CTree) (hS : CTree.Merged S S.clean) (hSe : S.clean.isEmptyCopy = false)
    (hk : k ∈ T.leaves) (hnd : T.leaves.Nodup) (hq : (Kt.strand s).q = Kt.q)
    (hw : (T.substAt k S).word (Kt.strand s) = (t.substAt k S).word (Kt.strand s)) :
    CTree.Matches Kt s (T.substAt k S) (t.substAt k S) := by
  refine ⟨h.1.substAt k S hk hnd hq hw, ?_⟩
  rw [CTree.clean_substAt k hSe]
  exact CTree.Merged.substAt k hS h.2

/-- **One strip of a nonempty word on a leaf has itself as its structure.** -/
theorem merged_strip_leaf (W : Word) (a b : List ℕ) (k : ℕ) (hW : W ≠ []) (ha : a.length = W.length)
    (hb : b.length = W.length) :
    CTree.Merged (.strip W a b (.leaf k)) (CTree.strip W a b (.leaf k)).clean := by
  have := CTree.Merged.strip [(W, a, b)] (.leaf k) (.leaf k) (List.cons_ne_nil _ _)
    (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨ha, hb⟩) (.leaf k)
  rw [CTree.clean_strip _ (fun h => hW h.1)]
  simpa [stackWord, stackA, stackB, stackOn, CTree.clean] using this

end SymPlGH.Paper.Section14Record
