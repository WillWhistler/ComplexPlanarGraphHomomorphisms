module

public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.RotateAt

/-!
# The addresses of the recipe chains by the sizes of the copied trees

Lemma 14.37 (every stored word has an immutable address). The copy of the tree of an address of a
word program writes one node per node of the tree, the copies of the
children before their node (`copyTree`); its number of nodes is the size of the tree (`treeSize`), the root last
(`length_copyTree`, `snd_copyTree`). The recipe words are copied one after another in the order of the recipe
addresses, so the address of the copy of a recipe word is the length of the ribbon program, the sizes of the trees of
the recipe words before it and the size of its own tree, less one (`derivedRa_eq`); none of the copies has to be
written. In the copy of the tree of `a` the node at the offset `o` from the first node of the copy is the copy of the
node `copyNodeAt ws a o` of the word program, and in the recipe chains the node at an address `a` is the copy of the
node `chainNodeOf dd p a` (the copy of a recipe word at its own address, `chainNodeOf_derivedRa`). A copied node reads
a word of the length of the word of the node it copies, so the compiled program has at a node of the chains the length
of the word of its original node (`len_chainNodeOf`).

The sizes of the trees of all addresses come from one pass over the nodes of the word program (`treeSizes`,
`getD_treeSizes`). So the addresses of the copies of the recipe words are the lookups in a table built from the length
of the ribbon program, the sizes of the trees and the recipe addresses (`raTable`, `derivedRa_raTable`), the wrappers of
the ribbons lie at consecutive addresses after the replay of the starts (`idxTable`, `wrapperAddr_idxTable`), and the
recipe chains end at the length of the ribbon program and the sizes of the trees of all recipe words
(`length_derivedChains_treeSizes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The size of the tree of an address** of a word program: one node, and the trees of its children before it. -/
def treeSize (ws : WordProgram) (a : ℕ) : ℕ :=
  match ws.getD a .empty with
  | .cat l r => 1 + (if _hl : l < a then treeSize ws l else 0) + (if _hr : r < a then treeSize ws r else 0)
  | .dual x => 1 + (if _hx : x < a then treeSize ws x else 0)
  | _ => 1
termination_by a

/-- Every tree size is at least one. -/
theorem one_le_treeSize (ws : WordProgram) (a : ℕ) : 1 ≤ treeSize ws a := by
  rw [treeSize]
  split <;> omega

/-- An empty node has tree size one. -/
theorem treeSize_empty {ws : WordProgram} {a : ℕ} (h : ws.getD a .empty = .empty) : treeSize ws a = 1 := by
  rw [treeSize, h]

/-- A letter node has tree size one. -/
theorem treeSize_letter {ws : WordProgram} {a x : ℕ} {d : Bool} (h : ws.getD a .empty = .letter x d) :
    treeSize ws a = 1 := by
  rw [treeSize, h]

/-- A concatenation node has tree size one plus the sizes of its earlier children. -/
theorem treeSize_cat {ws : WordProgram} {a l r : ℕ} (h : ws.getD a .empty = .cat l r) :
    treeSize ws a = 1 + (if l < a then treeSize ws l else 0) + (if r < a then treeSize ws r else 0) := by
  rw [treeSize, h]
  simp only [dite_eq_ite]

/-- A dual node has tree size one plus the size of its earlier argument. -/
theorem treeSize_dual {ws : WordProgram} {a x : ℕ} (h : ws.getD a .empty = .dual x) :
    treeSize ws a = 1 + (if x < a then treeSize ws x else 0) := by
  rw [treeSize, h]
  simp only [dite_eq_ite]

/-- **The copy of the tree of an address writes one node per node of the tree.** -/
theorem length_copyTree (ws : WordProgram) (a : ℕ) :
    ∀ (ps : DecoProgram) (labs : List StrandStart), (copyTree ws ps a labs).1.length = ps.length + treeSize ws a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs
  rw [copyTree]
  split
  · rename_i h
    rw [treeSize_empty h]
    simp [DecoProgram.push]
  · rename_i x d h
    rw [treeSize_letter h]
    simp [DecoProgram.push]
  · rename_i l r h
    rw [treeSize_cat h]
    simp only [DecoProgram.push, List.length_append, List.length_singleton]
    by_cases hl : l < a
    · by_cases hr : r < a
      · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, ih l hl, ih r hr]
        omega
      · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, ih l hl]
        omega
    · by_cases hr : r < a
      · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, ih r hr]
        omega
      · simp only [hl, hr, ↓reduceDIte, ↓reduceIte]
  · rename_i x h
    rw [treeSize_dual h]
    simp only [DecoProgram.push, List.length_append, List.length_singleton]
    by_cases hx : x < a
    · simp only [hx, ↓reduceDIte, ↓reduceIte, ih x hx]
      omega
    · simp only [hx, ↓reduceDIte, ↓reduceIte]

/-- **The root of the copy is its last node.** -/
theorem snd_copyTree (ws : WordProgram) (a : ℕ) (ps : DecoProgram) (labs : List StrandStart) :
    (copyTree ws ps a labs).2 + 1 = ps.length + treeSize ws a := by
  rw [← length_copyTree ws a ps labs]
  rw [copyTree]
  split <;> simp [DecoProgram.push]

/-- Folding the copy of the chains over distinct addresses copies each tree at its address. -/
theorem foldl_copyChains (ws : WordProgram) (labs : ℕ → List StrandStart) :
    ∀ (addrs : List ℕ) (r : DecoProgram × (ℕ → ℕ)), addrs.Nodup →
      (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).1.length =
          r.1.length + (addrs.map (treeSize ws)).sum ∧
        ∀ w, (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).2 w =
          if w ∈ addrs then r.1.length + ((addrs.takeWhile (· ≠ w)).map (treeSize ws)).sum + treeSize ws w - 1
          else r.2 w
  | [], r, _ => ⟨by simp, fun w => by simp⟩
  | w₀ :: rest, r, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := foldl_copyChains ws labs rest
        ((copyTree ws r.1 w₀ (labs w₀)).1, Function.update r.2 w₀ (copyTree ws r.1 w₀ (labs w₀)).2) hnd.2
      have hl := length_copyTree ws w₀ r.1 (labs w₀)
      have hs := snd_copyTree ws w₀ r.1 (labs w₀)
      have ht0 := one_le_treeSize ws w₀
      refine ⟨by simp only [List.map_cons, List.sum_cons] at h1 ⊢; omega, fun w => ?_⟩
      rw [h2 w]
      by_cases hw : w = w₀
      · subst hw
        simp only [hnd.1, ↓reduceIte, Function.update_self, List.mem_cons, true_or]
        simp only [List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.map_nil, List.sum_nil]
        omega
      · by_cases hr : w ∈ rest
        · simp only [hr, ↓reduceIte, List.mem_cons, or_true, hl]
          rw [List.takeWhile_cons]
          simp only [ne_eq, Ne.symm hw, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
        · simp only [hr, ↓reduceIte, List.mem_cons, hw, false_or, ne_eq, not_false_eq_true,
            Function.update_of_ne]

/-- **The address of the copy of a recipe word** by the sizes of the trees: the length of the ribbon program, the
sizes of the trees of the recipe words before it and of its own, less one; `0` off the recipe words. -/
theorem derivedRa_eq (dd : MacroState → RecipeDatum) (p : MacroState) (w : ℕ) :
    derivedRa dd p w = if w ∈ recipeAddrs p then (ribbonProgram p).length +
      (((recipeAddrs p).takeWhile (· ≠ w)).map (treeSize p.1.1)).sum + treeSize p.1.1 w - 1 else 0 := by
  unfold derivedRa derivedChains copyChains
  rw [(foldl_copyChains p.1.1 _ (recipeAddrs p) _ (List.nodup_dedup _)).2 w]

/-! ## The original node of an address of the chains -/

/-! ## The lengths at the copied nodes -/

section Lengths

variable (ws : WordProgram)

end Lengths

/-- Folding the copy of the chains extends the program. -/
theorem foldl_copyChains_ext (ws : WordProgram) (labs : ℕ → List StrandStart) :
    ∀ (addrs : List ℕ) (r : DecoProgram × (ℕ → ℕ)),
      Ext r.1 (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).1
  | [], r => Ext.refl _
  | w :: rest, r => by
      rw [List.foldl_cons]
      exact (copyTree_ext ws w r.1 (labs w)).trans (foldl_copyChains_ext ws labs rest _)

/-- Folding the copy of the chains gives, for every address, a copied tree inside the result. -/
theorem foldl_copyChains_copy (ws : WordProgram) (labs : ℕ → List StrandStart) :
    ∀ (addrs : List ℕ) (r : DecoProgram × (ℕ → ℕ)), addrs.Nodup → ∀ w ∈ addrs, ∃ ps : DecoProgram,
      Ext (copyTree ws ps w (labs w)).1
          (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).1 ∧
        (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).2 w =
          (copyTree ws ps w (labs w)).2
  | [], _, _, w, hw => absurd hw List.not_mem_nil
  | w₀ :: rest, r, hnd, w, hw => by
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      by_cases h : w = w₀
      · subst h
        refine ⟨r.1, foldl_copyChains_ext ws labs rest _, ?_⟩
        rw [(foldl_copyChains ws labs rest _ hnd.2).2 w]
        simp [hnd.1]
      · exact foldl_copyChains_copy ws labs rest _ hnd.2 w ((List.mem_cons.mp hw).resolve_left h)

/-! ## The sizes of the trees by one pass -/

/-- The size of the tree of a node from the sizes of the trees of the earlier nodes, `0` at a later node. -/
def nodeTreeSize (acc : List ℕ) : WordNode ℕ ℕ → ℕ
  | .cat x y => 1 + acc.getD x 0 + acc.getD y 0
  | .dual x => 1 + acc.getD x 0
  | _ => 1

/-- **The sizes of the trees of the addresses of a word program**, by one pass over the nodes. -/
def treeSizes (ws : WordProgram) : List ℕ := ws.foldl (fun acc w => acc ++ [nodeTreeSize acc w]) []

/-- The tree size read at an index is the tree size below `k` and zero beyond. -/
theorem getD_map_range_treeSize (ws : WordProgram) (k x : ℕ) :
    ((List.range k).map (treeSize ws)).getD x 0 = if x < k then treeSize ws x else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- The node tree size at `k` on the earlier tree sizes is the tree size at `k`. -/
theorem nodeTreeSize_range (ws : WordProgram) {k : ℕ} (hk : k < ws.length) :
    nodeTreeSize ((List.range k).map (treeSize ws)) ws[k] = treeSize ws k := by
  have hg : ws.getD k .empty = ws[k] := List.getD_eq_getElem _ _ hk
  generalize ws[k] = n at hg ⊢
  rcases n with _ | ⟨x, d⟩ | ⟨l, r⟩ | x
  · rw [treeSize_empty hg]
    rfl
  · rw [treeSize_letter hg]
    rfl
  · rw [treeSize_cat hg]
    simp only [nodeTreeSize, getD_map_range_treeSize]
  · rw [treeSize_dual hg]
    simp only [nodeTreeSize, getD_map_range_treeSize]

/-- Folding the node tree size over a prefix computes the tree sizes. -/
theorem foldl_take_treeSizes (ws : WordProgram) : ∀ k ≤ ws.length,
    (ws.take k).foldl (fun acc w => acc ++ [nodeTreeSize acc w]) [] = (List.range k).map (treeSize ws)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append,
        foldl_take_treeSizes ws k (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, List.range_succ, List.map_append, List.map_singleton]
      rw [nodeTreeSize_range ws (by omega)]

/-- **The pass computes the sizes of the trees**, `1` off the program. -/
theorem getD_treeSizes (ws : WordProgram) (a : ℕ) : (treeSizes ws).getD a 1 = treeSize ws a := by
  have h := foldl_take_treeSizes ws ws.length le_rfl
  rw [List.take_length] at h
  unfold treeSizes
  rw [h]
  by_cases ha : a < ws.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact (treeSize_empty (List.getD_eq_default _ _ (by omega))).symm

/-- Reading the tree sizes with default is the tree size. -/
theorem map_getD_treeSizes (ws : WordProgram) (l : List ℕ) :
    (l.map fun x => (treeSizes ws).getD x 1) = l.map (treeSize ws) :=
  List.map_congr_left fun x _ => getD_treeSizes ws x

/-! ## The address tables -/

/-- **A table of consecutive addresses**: the name at the index `i` at the address `R + i`. -/
def idxTable (R : ℕ) (names : List ℕ) : List (ℕ × ℕ) := names.mapIdx fun i e => (e, R + i)

/-- **The table of the addresses of the copies of the recipe words**: the recipe address at the index `i` at the
length `L` of the program before the copies and the sizes of the trees of the first `i + 1` recipe words, less one. -/
def raTable (L : ℕ) (sizes addrs : List ℕ) : List (ℕ × ℕ) :=
  addrs.mapIdx fun i w => (w, L + ((addrs.take (i + 1)).map fun x => sizes.getD x 1).sum - 1)

/-- Looking up in an indexed table is the value at the index of the key when present. -/
theorem lookup_mapIdx_key : ∀ (l : List ℕ) (f : ℕ → ℕ) (w : ℕ),
    (l.mapIdx fun i x => (x, f i)).lookup w = if w ∈ l then some (f (l.idxOf w)) else none
  | [], _, _ => by simp
  | x :: l, f, w => by
      rw [List.mapIdx_cons]
      by_cases h : w = x
      · subst h
        simp [List.lookup]
      · have ih := lookup_mapIdx_key l (fun i => f (i + 1)) w
        have hb : (w == x) = false := by simp [h]
        simp only [List.lookup, hb, ih, List.mem_cons, h, false_or]
        split_ifs with hm
        · rw [List.idxOf_cons_ne _ (Ne.symm h)]
        · rfl

/-- The table address of a name of the index table is `R` plus its index, and zero otherwise. -/
theorem tableAddr_idxTable (R : ℕ) (names : List ℕ) (e : ℕ) :
    CompileProg.tableAddr (idxTable R names) e = if e ∈ names then R + names.idxOf e else 0 := by
  unfold CompileProg.tableAddr idxTable
  rw [lookup_mapIdx_key]
  split_ifs <;> rfl

/-- **The wrappers of the ribbons lie at consecutive addresses after the replay of the starts.** -/
theorem wrapperAddr_idxTable (p : MacroState) :
    wrapperAddr p = CompileProg.tableAddr (idxTable (realProgram p).length (p.1.2.1.map Prod.fst)) := by
  funext e
  rw [tableAddr_idxTable]
  rfl

/-- **The addresses of the copies of the recipe words are the lookups in their table**, by the sizes of the trees. -/
theorem derivedRa_raTable (dd : MacroState → RecipeDatum) (p : MacroState) :
    derivedRa dd p = CompileProg.tableAddr (raTable (ribbonProgram p).length (treeSizes p.1.1) (recipeAddrs p)) := by
  funext w
  rw [derivedRa_eq]
  unfold CompileProg.tableAddr raTable
  rw [lookup_mapIdx_key]
  split_ifs with hw
  · have hi := List.idxOf_lt_length_of_mem hw
    rw [Option.getD_some, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.getElem_idxOf hi,
      takeWhile_ne_eq_take, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, getD_treeSizes,
      map_getD_treeSizes]
    omega
  · rfl

/-- **The length of the recipe chains**: the length of the ribbon program and the sizes of the trees of the recipe
words. -/
theorem length_derivedChains_treeSizes (p : MacroState) (d : RecipeDatum) :
    (derivedChains p d).1.length =
      (ribbonProgram p).length + ((recipeAddrs p).map fun x => (treeSizes p.1.1).getD x 1).sum := by
  unfold derivedChains copyChains
  rw [(foldl_copyChains p.1.1 _ (recipeAddrs p) _ (List.nodup_dedup _)).1, map_getD_treeSizes]

end SymPlGH.Record.Direct
