module

public import SymPlGH.Paper.Section14RecordPlusClose
public import SymPlGH.Paper.Section14RecordPlusCovered

/-!
# The words of the ports of the items

The ports of a list of items, nodes of the program of the record and single letters, have the word of the items read in
the letters of the datum (`pw_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem flatMap_wl_dualWord (w : Word) : (WordNode.dualWord w).flatMap Cat.wl = WordNode.dualWord (w.flatMap Cat.wl) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have hd : WordNode.dualWord (a :: w) = WordNode.dualWord w ++ [(a.1, !a.2)] := by
        simp [WordNode.dualWord]
      rw [hd, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil, Cat.wl_dual,
        List.flatMap_cons, WordNode.dualWord_append]

theorem flatW_append (u v : Word) : Cat.flatW (u ++ v) = Cat.flatW u ++ Cat.flatW v := by
  simp [flatW]

theorem pw_leaves (L : Word) (hL : ∀ l ∈ L, l ∈ Cat.letters) :
    Cat.pw ws (L.map fun l => (Cat.leafAddr ws l, false)) = L.map P.X.letterOf := by
  induction L with
  | nil => rfl
  | cons l L ih =>
      rw [List.map_cons, pw_cons, ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))]
      simp [portW, portWordAt, Cat.word_leafAddr ws l (hL l (List.mem_cons_self ..))]

theorem pw_itemPorts (it : Item) (hit : it.InProgram ws) :
    Cat.pw ws (Cat.itemPorts ws it) = (Cat.flatW (it.word ws)).map P.X.letterOf := by
  cases it with
  | node i b =>
      simp only [itemPorts, pw, List.flatMap_cons, List.flatMap_nil, List.append_nil, portW, portWordAt]
      have hi : i < ws.length := hit
      cases b
      · simp [Cat.word_flatAddr ws i hi, Item.word, flatW]
      · simp [Cat.word_flatAddr ws i hi, Item.word, flatW, Cat.flatMap_wl_dualWord]
  | wire a =>
      simp only [itemPorts, Item.word, flatW, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact Cat.pw_leaves ws (Cat.wl a) (Cat.wl_listed a)

theorem pw_ports (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.pw ws (Cat.ports ws l) = (Cat.flatW (itemsWord ws l)).map P.X.letterOf := by
  induction l with
  | nil => rfl
  | cons it l ih =>
      simp only [ports, List.flatMap_cons] at ih ⊢
      rw [pw_append, Cat.pw_itemPorts ws it (hl it (List.mem_cons_self ..)),
        ih (fun it' h' => hl it' (List.mem_cons_of_mem _ h'))]
      simp [itemsWord, flatW_append]

/-- **The flattened words of the record's program have old names.** -/
def OldWords : Prop := ∀ i < ws.length, ∀ a ∈ (ws.word i).flatMap Cat.wl, a.1 ∈ Cat.oldNames

variable {Cat ws}

theorem portOK_flatAddr (hold : Cat.OldWords ws) (i : ℕ) (hi : i < ws.length) (b : Bool) :
    Cat.PortOK ws (Cat.flatAddr ws i, b) := by
  have hn0 : Cat.flatAddr ws i < Cat.n0 ws := Cat.flatAddr_lt ws i hi
  refine ⟨by simp only [n1]; omega, fun a ha => ?_⟩
  cases b
  · simp only [portWordAt, Bool.false_eq_true, ite_false, Cat.word_flatAddr ws i hi] at ha
    exact hold i hi a ha
  · simp only [portWordAt, ite_true, Cat.word_flatAddr ws i hi, WordNode.dualWord, List.mem_map,
      List.mem_reverse] at ha
    obtain ⟨⟨a', o⟩, hm, rfl⟩ := ha
    exact hold i hi (a', o) hm

end PlusCatalogue

end SymPlGH.Paper.Section14Record
