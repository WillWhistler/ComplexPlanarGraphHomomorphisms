module

public import SymPlGH.Even.Direct.RecordWordBridge
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# The leaves of a word program and the leaf-labelled words

See Lemma 14.23: only word nodes are shared, and distinct occurrences may lie on one strand, which
identifies positions, not nodes; by Lemmas 14.34 and 14.37 each stored word has a fixed address, and each segment
references a ribbon interval forward or in reversed dual order, or starts a fresh letter.

Every letter of the expansion of a node of a word program is an occurrence of a letter node, its leaf. Labelling every
letter by the address of its leaf (`leafProgram`) gives a decorated word program without decorations whose erasure is
the word program (`eraseDecorated_leafProgram`); its expansions are the leaf-labelled words (`leafWord`), which read the
leaves of their arguments at a concatenation and a dual (`leafWord_cat`, `leafWord_dual`, `leafWord_letter`).

The expansion of a node of a plain decorated program is the concatenation of the letters of its leaf occurrences
(`DecoProgram.occs`, `DecoProgram.word_eq_occs`): the addresses of the letter nodes it reads, in order, each with the
orientation in which it is read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A node with its letter labelled by the address `k`. -/
def DecoNode.labelAt (k : ℕ) : DecoNode → DecoNode
  | .letter p => .letter (p.1, (k, 0))
  | n => n

namespace WordProgram

/-- **The leaf-labelled program** of a word program: every letter labelled by the address of its leaf. -/
def leafProgram (ws : WordProgram) : DecoProgram := ws.mapIdx fun k n => (liftWordNode n).labelAt k

/-- **The leaf-labelled word** of a node: its letters, each labelled by the address of its leaf. -/
def leafWord (ws : WordProgram) (i : ℕ) : LabelledWord := ((leafProgram ws).word i).map DecoLetter.erase

/-- The leaf program has the length of the word program. -/
theorem length_leafProgram (ws : WordProgram) : (leafProgram ws).length = ws.length := by
  simp [leafProgram]

/-- Erasing the leaf labels gives back the word program. -/
theorem eraseDecorated_leafProgram (ws : WordProgram) : eraseDecorated (leafProgram ws) = ws := by
  unfold eraseDecorated leafProgram
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_mapIdx]
    cases ws[i] <;> rfl

/-- The leaf program is plain. -/
theorem plain_leafProgram (ws : WordProgram) : (leafProgram ws).Plain := by
  intro n hn h i e
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hn
  simp only [leafProgram, List.getElem_mapIdx] at e
  generalize ws[k]'(by simpa [leafProgram] using hk) = x at e
  cases x <;> simp [liftWordNode, DecoNode.labelAt] at e

/-- The leaf program of an extended word program appends the labelled new nodes. -/
theorem leafProgram_append (ws more : WordProgram) :
    leafProgram (ws ++ more) = leafProgram ws ++ more.mapIdx fun k n => (liftWordNode n).labelAt (k + ws.length) := by
  unfold leafProgram
  rw [List.mapIdx_append]

/-- The node of the leaf-labelled program at an address. -/
theorem node_leafProgram (ws : WordProgram) (i : ℕ) :
    (leafProgram ws).node i = (liftWordNode (ws.getD i .empty)).labelAt i := by
  unfold DecoProgram.node
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ (by rw [length_leafProgram]; exact hi), List.getD_eq_getElem _ _ hi]
    simp [leafProgram]
  · rw [List.getD_eq_default _ _ (by rw [length_leafProgram]; omega), List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The letters of a leaf-labelled word** are those of the word. -/
theorem map_fst_leafWord (ws : WordProgram) (i : ℕ) : (leafWord ws i).map Prod.fst = ws.word i := by
  have h := word_eraseDecorated (leafProgram ws) i
  rw [eraseDecorated_leafProgram] at h
  unfold leafWord
  rw [List.map_map]
  exact h

/-- The leaf word at an address has the length of the word. -/
theorem length_leafWord (ws : WordProgram) (i : ℕ) : (leafWord ws i).length = (ws.word i).length := by
  rw [← map_fst_leafWord, List.length_map]

/-- **Appending nodes keeps the leaf-labelled words** of the earlier addresses. -/
theorem leafWord_append (ws more : WordProgram) {i : ℕ} (hi : i < ws.length) :
    leafWord (ws ++ more) i = leafWord ws i := by
  unfold leafWord
  rw [leafProgram_append, DecoProgram.word_append _ _ (by rw [length_leafProgram]; exact hi)]

/-- The leaf word at an address outside the program is empty. -/
theorem leafWord_of_le (ws : WordProgram) {i : ℕ} (hi : ws.length ≤ i) : leafWord ws i = [] := by
  unfold leafWord
  rw [DecoProgram.word_of_length_le _ (by rw [length_leafProgram]; exact hi)]
  rfl

/-- The leaf-labelled word of a node, read from the leaf-labelled words of the earlier addresses. -/
theorem leafWord_node (ws : WordProgram) (i : ℕ) :
    leafWord ws i = (((liftWordNode (ws.getD i .empty)).labelAt i).read
      fun j => if j < i then (leafProgram ws).word j else []).map DecoLetter.erase := by
  unfold leafWord
  rw [DecoProgram.word_eq_node, node_leafProgram]

/-- **A letter node is its own leaf.** -/
theorem leafWord_letter (ws : WordProgram) {i a : ℕ} {o : Bool} (h : ws.getD i .empty = .letter a o) :
    leafWord ws i = [((a, o), (i, 0))] := by
  rw [leafWord_node, h]
  rfl

/-- The leaf word at an empty node is empty. -/
theorem leafWord_empty (ws : WordProgram) {i : ℕ} (h : ws.getD i .empty = .empty) : leafWord ws i = [] := by
  rw [leafWord_node, h]
  rfl

/-- **A concatenation reads the leaves of its two words.** -/
theorem leafWord_cat (ws : WordProgram) {i x y : ℕ} (h : ws.getD i .empty = .cat x y) (hx : x < i) (hy : y < i) :
    leafWord ws i = leafWord ws x ++ leafWord ws y := by
  rw [leafWord_node, h]
  simp only [liftWordNode, DecoNode.labelAt, DecoNode.read, hx, hy, ↓reduceIte, List.map_append]
  rfl

/-- **A dual reads the leaves of its word in reversed dual order.** -/
theorem leafWord_dual (ws : WordProgram) {i x : ℕ} (h : ws.getD i .empty = .dual x) (hx : x < i) :
    leafWord ws i = (leafWord ws x).reverse.map dualLabelled := by
  rw [leafWord_node, h]
  unfold leafWord
  simp only [liftWordNode, DecoNode.labelAt, DecoNode.read, hx, ↓reduceIte, List.map_map, List.map_reverse]
  congr 1

end WordProgram

/-- The leaf-labelled word of a ribbon of a drawing. -/
def Macro.leafWord (m : Macro) (e : ℕ) : LabelledWord := m.1.leafWord ((m.2.1.lookup e).getD 0)

/-- The letters of the leaf word of a ribbon are its macro word. -/
theorem Macro.map_fst_leafWord (m : Macro) (e : ℕ) : (m.leafWord e).map Prod.fst = macroWord m e :=
  WordProgram.map_fst_leafWord _ _

/-! ## The leaf occurrences of a plain decorated program -/

/-- Dualizing a decorated letter twice gives it back. -/
theorem DecoLetter.dual_dual (t : DecoLetter) : DecoLetter.dual (DecoLetter.dual t) = t := by
  simp [DecoLetter.dual]

namespace DecoProgram

/-- **The leaf occurrences of a node**: the addresses of the letter nodes its expansion reads, in order, each with the
orientation in which it is read (a reference to an address not before the node reads nothing). -/
def occs (ps : DecoProgram) (i : ℕ) : List (ℕ × Bool) :=
  match ps.node i with
  | .empty => []
  | .letter _ => [(i, true)]
  | .cat l r => (if _hl : l < i then occs ps l else []) ++ (if _hr : r < i then occs ps r else [])
  | .dual j => if _hj : j < i then (occs ps j).reverse.map fun x => (x.1, !x.2) else []
  | .deco _ j => if _hj : j < i then occs ps j else []
termination_by i

/-- The expansion of a node read forward, or as its genuine dual. -/
def wordAt (ps : DecoProgram) (i : ℕ) (b : Bool) : DecoWord :=
  if b then ps.word i else (ps.word i).reverse.map DecoLetter.dual

/-- The word in the flipped orientation is the reversed dual word. -/
theorem wordAt_not (ps : DecoProgram) (i : ℕ) (b : Bool) :
    ps.wordAt i (!b) = (ps.wordAt i b).reverse.map DecoLetter.dual := by
  cases b
  · show ps.word i = (((ps.word i).reverse.map DecoLetter.dual).reverse).map DecoLetter.dual
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]
    exact (List.map_id'' (fun t => DecoLetter.dual_dual t) _).symm
  · rfl

/-- The words at a reversed list of flipped ports are the reversed dual words. -/
theorem flatMap_flip (ps : DecoProgram) (l : List (ℕ × Bool)) :
    ((l.reverse.map fun x => (x.1, !x.2)).flatMap fun x => ps.wordAt x.1 x.2) =
      (l.flatMap fun x => ps.wordAt x.1 x.2).reverse.map DecoLetter.dual := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.reverse_cons, List.map_append, List.flatMap_append, ih, List.flatMap_cons, List.map_cons,
        List.map_nil, List.flatMap_nil, List.append_nil, List.reverse_append, wordAt_not]

/-- **The expansion of a node of a plain program is the concatenation of the letters of its leaf occurrences.** -/
theorem word_eq_occs (ps : DecoProgram) (hp : ps.Plain) :
    ∀ i, ((ps.occs i).flatMap fun x => ps.wordAt x.1 x.2) = ps.word i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [occs, word_eq_node]
  generalize hn : ps.node i = n
  cases n with
  | empty => rfl
  | letter p =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wordAt, ↓reduceIte]
      rw [word_eq_node, hn]
  | cat l r =>
      simp only [DecoNode.read, List.flatMap_append]
      congr 1
      · split_ifs with hl
        · exact ih l hl
        · rfl
      · split_ifs with hr
        · exact ih r hr
        · rfl
  | dual j =>
      simp only [DecoNode.read]
      split_ifs with hj
      · rw [flatMap_flip, ih j hj]
      · rfl
  | deco h j =>
      exfalso
      have hi : i < ps.length := by
        by_contra hc
        have : ps.node i = .empty := by
          unfold node
          rw [List.getD_eq_default _ _ (by omega)]
        rw [this] at hn
        exact DecoNode.noConfusion hn
      have hmem : ps.node i ∈ ps := by
        unfold node
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      rw [hn] at hmem
      exact hp _ hmem h j rfl

/-- **Every leaf occurrence is a letter node at or before the node.** -/
theorem occs_letter (ps : DecoProgram) :
    ∀ i, ∀ x ∈ ps.occs i, x.1 ≤ i ∧ ∃ p, ps.node x.1 = .letter p := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x hx
  rw [occs] at hx
  generalize hn : ps.node i = n at hx
  cases n with
  | empty => exact absurd hx List.not_mem_nil
  | letter p =>
      rw [List.mem_singleton.mp hx]
      exact ⟨le_rfl, p, hn⟩
  | cat l r =>
      dsimp only at hx
      rcases List.mem_append.mp hx with hx | hx
      · split_ifs at hx with hl
        · obtain ⟨le, q⟩ := ih l hl x hx
          exact ⟨by omega, q⟩
        · exact absurd hx List.not_mem_nil
      · split_ifs at hx with hr
        · obtain ⟨le, q⟩ := ih r hr x hx
          exact ⟨by omega, q⟩
        · exact absurd hx List.not_mem_nil
  | dual j =>
      dsimp only at hx
      split_ifs at hx with hj
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨le, q⟩ := ih j hj y (List.mem_reverse.mp hy)
        exact ⟨by simp only; omega, q⟩
      · exact absurd hx List.not_mem_nil
  | deco h j =>
      dsimp only at hx
      split_ifs at hx with hj
      · obtain ⟨le, q⟩ := ih j hj x hx
        exact ⟨by omega, q⟩
      · exact absurd hx List.not_mem_nil

end DecoProgram

end SymPlGH.Record.Direct
