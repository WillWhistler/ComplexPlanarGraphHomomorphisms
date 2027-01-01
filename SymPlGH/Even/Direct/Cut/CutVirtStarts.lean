module

public import SymPlGH.Even.Direct.DerivedAddrsProgram
public import SymPlGH.Even.Direct.Cut.CutStartLetterProgram
public import SymPlGH.Even.Direct.RetireReadProgram

/-!
# The copy of the first letter of a strand meeting no port

Lemma 14.23 (every stored word has an immutable
address; a letter at the entrance carries its start variable) and Lemma 14.37 (no word is expanded).

A strand meeting no port starts at the copy of its first letter in the recipe chains, with the fresh label of that copy
(`repStart`). The copy of the tree of an address writes the copies of the children before their node, so its leaf
occurrences are those of the children, the right child after the whole left tree, reversed with the other orientation
at a dual (`copyOccs`, `occs_copyTree`); in the recipe chains the copy of a recipe word ends at its own address
(`chainOccs_eq`). The occurrence at an index is found by one descent from the recipe word: at a concatenation the left
child when the index lies in its word, else the right child past the whole left tree; at a dual the child with the
reflected index (`occStep`, `occStep_iterate`). So the address of the copy of a letter is computed from the lengths of
the words and the sizes of their trees without writing any copy (`virtAddr_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-! ## The occurrences of the copy of a tree -/

/-- **The leaf occurrences of the copy of the tree of an address** written from the base `b`: those of the copies of
the children, the right child after the whole left tree, reversed with the other orientation at a dual. -/
def copyOccs (ws : WordProgram) (a b : ℕ) : List (ℕ × Bool) :=
  match ws.getD a .empty with
  | .empty => []
  | .letter _ _ => [(b, true)]
  | .cat l r =>
      (if _hl : l < a then copyOccs ws l b else []) ++
        (if _hr : r < a then copyOccs ws r (if l < a then b + treeSize ws l else b) else [])
  | .dual x => if _hx : x < a then (copyOccs ws x b).reverse.map fun z => (z.1, !z.2) else []
termination_by a

/-- The copy occurrences of an address, by the kind of its node. -/
theorem copyOccs_eq (ws : WordProgram) (a b : ℕ) : copyOccs ws a b =
    match ws.getD a .empty with
    | .empty => []
    | .letter _ _ => [(b, true)]
    | .cat l r =>
        (if l < a then copyOccs ws l b else []) ++
          (if r < a then copyOccs ws r (if l < a then b + treeSize ws l else b) else [])
    | .dual x => if x < a then (copyOccs ws x b).reverse.map fun z => (z.1, !z.2) else [] := by
  rw [copyOccs]
  split <;> simp only [dite_eq_ite]

/-- **The copy of a tree has one occurrence per letter of the word.** -/
theorem length_copyOccs (ws : WordProgram) (a : ℕ) : ∀ b, (copyOccs ws a b).length = (ws.word a).length := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b
  rw [copyOccs_eq, word_eq_read_getD ws a]
  cases hnode : ws.getD a .empty with
  | empty => rfl
  | letter x d => rfl
  | cat l r =>
      simp only [WordNode.read, List.length_append]
      by_cases hl : l < a <;> by_cases hr : r < a <;> simp [hl, hr, ih]
  | dual x =>
      simp only [WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse]
      by_cases hx : x < a <;> simp [hx, ih]

/-- The occurrences of a pushed letter node are itself, unflipped. -/
theorem occs_push_letter (P : DecoProgram) (t : Letter × StrandStart) :
    (P ++ [DecoNode.letter t]).occs P.length = [(P.length, true)] := by
  rw [occs, node_push]

/-- **The occurrences at the root of the copy of a tree** are those of the copy written from the length of the program
before it. -/
theorem occs_copyTree (ws : WordProgram) (a : ℕ) :
    ∀ (ps : DecoProgram) (labs : List StrandStart),
      (copyTree ws ps a labs).1.occs (copyTree ws ps a labs).2 = copyOccs ws a ps.length := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs
  rw [copyOccs_eq, copyTree]
  cases hnode : ws.getD a .empty with
  | empty => exact occs_push_empty ps
  | letter x d => exact occs_push_letter ps _
  | cat l r =>
      simp only [DecoProgram.push]
      rw [occs_push_cat]
      by_cases hl : l < a
      · by_cases hr : r < a
        · simp only [hl, hr, ↓reduceDIte, ↓reduceIte]
          have hcr := copyTree_ext ws r (copyTree ws ps l (labs.take (ws.word l).length)).1
            (labs.drop (ws.word l).length)
          have hsl := snd_copyTree ws l ps (labs.take (ws.word l).length)
          have hll := length_copyTree ws l ps (labs.take (ws.word l).length)
          rw [hcr.occs (by omega), ih l hl, ih r hr, hll]
        · simp only [hl, hr, ↓reduceDIte, ↓reduceIte]
          rw [occs_of_length_le _ le_rfl, List.append_nil, ih l hl, List.append_nil]
      · by_cases hr : r < a
        · simp only [hl, hr, ↓reduceDIte, ↓reduceIte]
          rw [occs_of_length_le _ le_rfl, List.nil_append, ih r hr, List.nil_append]
        · simp only [hl, hr, ↓reduceDIte, ↓reduceIte]
          rw [occs_of_length_le _ le_rfl]
  | dual x =>
      simp only [DecoProgram.push]
      rw [occs_push_dual]
      by_cases hx : x < a
      · simp only [hx, ↓reduceDIte, ↓reduceIte]
        rw [ih x hx]
      · simp only [hx, ↓reduceDIte, ↓reduceIte]
        rw [occs_of_length_le _ le_rfl]
        rfl

/-- **The occurrences of a recipe word in the recipe chains** are those of the copy of its tree, which ends at the
address of the copy. -/
theorem chainOccs_eq (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) :
    chainOccs p w = copyOccs p.1.1 w ((chainSkeleton p).2 w + 1 - treeSize p.1.1 w) := by
  unfold chainOccs chainSkeleton copyChains
  obtain ⟨ps, hext, hroot⟩ := foldl_copyChains_copy p.1.1 (fun w => (p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ)))
    (recipeAddrs p) (((ribbonProgram p).map (DecoNode.mapLetter eraseLabel)), fun _ => 0) (List.nodup_dedup _) w hw
  have hs := snd_copyTree p.1.1 w ps ((p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ)))
  have hl := length_copyTree p.1.1 w ps ((p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ)))
  rw [hroot, hext.occs (by omega), occs_copyTree]
  congr 1
  omega

/-! ## The descent to an occurrence -/

/-- **One step of the descent to an occurrence** at a node, state `(node, index, base)`: at a concatenation the left
child when the index lies in its word, else the right child past the whole left tree; at a dual the child with the
reflected index; elsewhere the state stays. -/
def occNext (lens tss : List ℕ) (s : ℕ × ℕ × ℕ) : WordNode ℕ ℕ → ℕ × ℕ × ℕ
  | .cat l r =>
      if l < s.1 ∧ s.2.1 < lens.getD l 0 then (l, s.2.1, s.2.2)
      else if r < s.1 then
        (r, s.2.1 - (if l < s.1 then lens.getD l 0 else 0), s.2.2 + (if l < s.1 then tss.getD l 1 else 0))
      else s
  | .dual x => if x < s.1 then (x, lens.getD x 0 - 1 - s.2.1, s.2.2) else s
  | _ => s

/-- One step of the descent at the node of the state. -/
def occStep (ws : WordProgram) (lens tss : List ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  occNext lens tss s (ws.getD s.1 .empty)

/-- Equal lists of pairs have equal first components at every index. -/
theorem getElem_fst_of_eq {L L' : List (ℕ × Bool)} (e : L = L') {j : ℕ} (h : j < L.length) (h' : j < L'.length) :
    (L[j]'h).1 = (L'[j]'h').1 := by
  subst e
  rfl

/-- **The descent finds the occurrence at an index**: after more steps than the address of the node, the base of the
state is the address of the occurrence. -/
theorem occStep_iterate (ws : WordProgram) (a : ℕ) :
    ∀ (j b : ℕ) (h : j < (copyOccs ws a b).length) (n : ℕ), a < n →
      ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[n] (a, j, b)).2.2 = ((copyOccs ws a b)[j]'h).1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro j b h n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hlen : ∀ c b', (CoreProg.wordLens ws).getD c 0 = (copyOccs ws c b').length := fun c b' => by
    rw [length_copyOccs, CoreProg.word_length]
  have hc := copyOccs_eq ws a b
  cases hnode : ws.getD a .empty with
  | empty =>
      rw [hnode] at hc
      dsimp only at hc
      have h0 := h
      rw [hc] at h0
      exact absurd h0 (Nat.not_lt_zero _)
  | letter x d =>
      rw [hnode] at hc
      dsimp only at hc
      have h1 : j < [((b, true) : ℕ × Bool)].length := by rw [← hc]; exact h
      have hj : j = 0 := by simpa using h1
      subst hj
      rw [getElem_fst_of_eq hc h h1]
      have hs0 : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, 0, b) = (a, 0, b) := by
        simp only [occStep, occNext, hnode]
      rw [hs0]
      have hfix : ∀ m, (occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[m] (a, 0, b) = (a, 0, b) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
            rw [Function.iterate_succ_apply]
            have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, 0, b) = (a, 0, b) := by
              simp only [occStep, occNext, hnode]
            rw [hs]
            exact ihm
      rw [hfix]
      rfl
  | cat l r =>
      rw [hnode] at hc
      dsimp only at hc
      by_cases hl : l < a
      · by_cases hjl : j < (CoreProg.wordLens ws).getD l 0
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (l, j, b) := by
            simp only [occStep, occNext, hnode, hl, hjl, and_self, ↓reduceIte]
          rw [hs]
          have hjl' : j < (copyOccs ws l b).length := by rw [← hlen]; exact hjl
          simp only [hl, ↓reduceIte] at hc
          have h2 : j < (copyOccs ws l b ++ if r < a then copyOccs ws r (b + treeSize ws l) else []).length := by
            rw [← hc]; exact h
          rw [getElem_fst_of_eq hc h h2, List.getElem_append_left hjl']
          exact ih l hl j b hjl' n (by omega)
        · by_cases hr : r < a
          · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) =
                (r, j - (CoreProg.wordLens ws).getD l 0, b + (treeSizes ws).getD l 1) := by
              simp only [occStep, occNext, hnode, hl, hjl, hr, and_false, ↓reduceIte]
            rw [hs, getD_treeSizes]
            simp only [hl, hr, ↓reduceIte] at hc
            have h2 : j < (copyOccs ws l b ++ copyOccs ws r (b + treeSize ws l)).length := by rw [← hc]; exact h
            have hA : (copyOccs ws l b).length = (CoreProg.wordLens ws).getD l 0 := (hlen l b).symm
            have hjA : (copyOccs ws l b).length ≤ j := by omega
            have h' : j - (CoreProg.wordLens ws).getD l 0 < (copyOccs ws r (b + treeSize ws l)).length := by
              rw [List.length_append] at h2
              omega
            rw [getElem_fst_of_eq hc h h2, List.getElem_append_right hjA]
            simp only [hA]
            exact ih r hr _ _ h' n (by omega)
          · simp only [hl, hr, ↓reduceIte, List.append_nil] at hc
            have h2 : j < (copyOccs ws l b).length := by rw [← hc]; exact h
            rw [← hlen] at h2
            exact absurd h2 hjl
      · by_cases hr : r < a
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (r, j, b) := by
            simp only [occStep, occNext, hnode, hl, hr, false_and, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          rw [hs]
          simp only [hl, hr, ↓reduceIte, List.nil_append] at hc
          have h2 : j < (copyOccs ws r b).length := by rw [← hc]; exact h
          rw [getElem_fst_of_eq hc h h2]
          exact ih r hr j b h2 n (by omega)
        · simp only [hl, hr, ↓reduceIte, List.append_nil] at hc
          have h0 := h
          rw [hc] at h0
          exact absurd h0 (Nat.not_lt_zero _)
  | dual x =>
      rw [hnode] at hc
      dsimp only at hc
      by_cases hx : x < a
      · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) =
            (x, (CoreProg.wordLens ws).getD x 0 - 1 - j, b) := by
          simp only [occStep, occNext, hnode, hx, ↓reduceIte]
        rw [hs, hlen x b]
        simp only [hx, ↓reduceIte] at hc
        have h2 : j < ((copyOccs ws x b).reverse.map fun z => (z.1, !z.2)).length := by rw [← hc]; exact h
        have hjx : j < (copyOccs ws x b).length := by simpa using h2
        have h' : (copyOccs ws x b).length - 1 - j < (copyOccs ws x b).length := by omega
        rw [getElem_fst_of_eq hc h h2]
        simp only [List.getElem_map, List.getElem_reverse]
        exact ih x hx _ b h' n (by omega)
      · simp only [hx, ↓reduceIte] at hc
        have h0 := h
        rw [hc] at h0
        exact absurd h0 (Nat.not_lt_zero _)

/-- **The address of the copy of the first letter of a strand meeting no port** by the descent from its recipe word,
from the address of the copy of the word less the size of its tree. -/
theorem virtAddr_eq (p : MacroState) {y : ℕ × ℕ} (hy : y.1 ∈ recipeAddrs p) (hj : y.2 < (p.1.1.word y.1).length) :
    virtAddr p y = ((occStep p.1.1 (CoreProg.wordLens p.1.1) (treeSizes p.1.1))^[p.1.1.length]
      (y.1, y.2, (chainSkeleton p).2 y.1 + 1 - treeSize p.1.1 y.1)).2.2 := by
  have hlt : y.1 < p.1.1.length := by
    by_contra hge
    rw [WordProgram.word_of_le _ (by omega)] at hj
    exact absurd hj (Nat.not_lt_zero _)
  have hj' : y.2 < (copyOccs p.1.1 y.1 ((chainSkeleton p).2 y.1 + 1 - treeSize p.1.1 y.1)).length := by
    rw [length_copyOccs]
    exact hj
  rw [occStep_iterate p.1.1 y.1 y.2 _ hj' _ hlt]
  unfold virtAddr
  rw [chainOccs_eq p hy, List.getD_eq_getElem _ _ hj']

end SymPlGH.Record.Direct.CutGraph
