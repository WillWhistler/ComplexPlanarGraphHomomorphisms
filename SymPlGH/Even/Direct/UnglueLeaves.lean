module

public import SymPlGH.Even.Direct.SweepLeafReplay
public import SymPlGH.Even.Direct.White.WhitePetalUnglue

/-!
# The leaf-labelled word of a wire born by an ungluing

Lemmas 14.20 and 14.23 (the wire born by an ungluing
carries the current of its vacuum and starts a new strand) and Lemma 14.34 (a letter at the
entrance carries its start variable). The ungluing writes the letter of the current at `y` as its own letter node
(`unglueLetter`), and the born wire reads it: its leaf-labelled word is that letter labelled by the address of the node
(`unglueLeaf`, `leafWord_unglueLetter`), read forward in every program extending the one written
(`unglueLeaf_forward`). The ungluing keeps the leaf-labelled replay of labelled words that carry this word on the born
wire (`leafReplaysOn_unglueWriteLast`, `leafReplaysOn_unglueWriteFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The leaf-labelled word of the wire born by an ungluing of the current at `y`**: the first letter of the current,
labelled by the address of the letter node the ungluing writes. -/
def unglueLeaf (m : Macro) (y : ℕ) : LabelledWord := [((m.1.word y).headD (0, false), (m.1.length + 2, 0))]

/-- The node of an ungluing at its letter position is the unglued letter. -/
theorem getD_unglueLetter (m : Macro) (y : ℕ) :
    (m.1 ++ unglueWords m y).getD (m.1.length + 2) .empty = unglueLetter (m.1.word y) := by
  simp [unglueWords]

/-- **The born wire reads its letter node.** -/
theorem leafWord_unglueLetter (m : Macro) (y : ℕ) :
    (m.1 ++ unglueWords m y).leafWord (m.1.length + 2) = unglueLeaf m y := by
  rw [WordProgram.leafWord_letter _ (getD_unglueLetter m y)]
  rfl

/-- **The letter of the born wire is read forward** in every program extending the one the ungluing writes. -/
theorem unglueLeaf_forward (m : Macro) (y : ℕ) (more : WordProgram) :
    ∀ t ∈ unglueLeaf m y, (m.1 ++ unglueWords m y ++ more).getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  intro t ht
  rw [unglueLeaf, List.mem_singleton] at ht
  subst ht
  have lt : m.1.length + 2 < (m.1 ++ unglueWords m y).length := by simp [unglueWords]
  show (m.1 ++ unglueWords m y ++ more).getD (m.1.length + 2) .empty =
    .letter ((m.1.word y).headD (0, false)).1 ((m.1.word y).headD (0, false)).2
  rw [List.getD_append _ _ _ _ lt, getD_unglueLetter]
  rfl

/-- **The ungluing of the last factor keeps the leaf-labelled replay** (Section 14): it writes
no event; labelled words that carry the leaf-labelled word of the born wire on it reproduce it there. -/
theorem leafReplaysOn_unglueWriteLast {oldLetters : List ℕ} (m : Macro) (h : NamesOK m) (v : MacroVertex)
    (vb J : Expr) (κ ω x y r : ℕ) (hr : r ∉ m.2.1.map Prod.fst) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (born : L r = unglueLeaf m y) :
    LeafReplaysOn oldLetters (unglueWriteLast m v vb J κ ω x y r) L := by
  unfold unglueWriteLast
  refine (rep.extendWords h (unglueWords m y)).replaceRegion_of _ _ [] [(r, m.1.length + 2)] (by simp)
    (fun x hx hm => absurd (by simpa using hx) (fun e : x = r => hr (e ▸ hm))) (fun _ _ _ _ => rfl)
    (fun p hp _ => ?_)
  rw [List.mem_singleton] at hp
  subst hp
  show L r = (m.1 ++ unglueWords m y).leafWord (m.1.length + 2)
  rw [born, leafWord_unglueLetter]

/-- **The ungluing of the first factor keeps the leaf-labelled replay** (Section 14). -/
theorem leafReplaysOn_unglueWriteFirst {oldLetters : List ℕ} (m : Macro) (h : NamesOK m) (v : MacroVertex)
    (va J : Expr) (κ ω x y r : ℕ) (hr : r ∉ m.2.1.map Prod.fst) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L) (born : L r = unglueLeaf m y) :
    LeafReplaysOn oldLetters (unglueWriteFirst m v va J κ ω x y r) L := by
  unfold unglueWriteFirst
  refine (rep.extendWords h (unglueWords m y)).replaceRegion_of _ _ [] [(r, m.1.length + 2)] (by simp)
    (fun x hx hm => absurd (by simpa using hx) (fun e : x = r => hr (e ▸ hm))) (fun _ _ _ _ => rfl)
    (fun p hp _ => ?_)
  rw [List.mem_singleton] at hp
  subst hp
  show L r = (m.1 ++ unglueWords m y).leafWord (m.1.length + 2)
  rw [born, leafWord_unglueLetter]

end SymPlGH.Record.Direct
