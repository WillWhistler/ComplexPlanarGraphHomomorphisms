module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCup

/-! Read a typed letter in a specified block of a concatenated word. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem block_word_get {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] {n : ℕ}
    (T : LiftedLetters RT n H) (f : Letter → Fin n) (Xs : List Word) (l : H)
    {t j : ℕ} {b : Fin RT.letters} (hj : j < Xs.length)
    (hs1 : ((Xs.take j).map List.length).sum ≤ t)
    (hs2 : t < ((Xs.take j).map List.length).sum + (Xs.getD j []).length)
    (hb : (T.word (Xs.flatten.map f) l)[t]? = some b) :
    (T.word ((Xs.getD j []).map f) (wordPerm T.σ ((Xs.take j).flatten.map f) * l))[
        t - ((Xs.take j).map List.length).sum]? = some b := by
  have split : Xs = Xs.take j ++ Xs.getD j [] :: Xs.drop (j + 1) := by
    rw [List.getD_eq_getElem _ _ hj, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
  rw [split, List.flatten_append, List.flatten_cons, List.map_append, List.map_append,
    T.word_append, T.word_append,
    List.getElem?_append_right (by rw [T.length_word, List.length_map, List.length_flatten]; exact hs1),
    T.length_word, List.length_map, List.length_flatten,
    List.getElem?_append_left (by rw [T.length_word, List.length_map]; omega)] at hb
  exact hb


end SymPlGH.Paper.Section14Record
