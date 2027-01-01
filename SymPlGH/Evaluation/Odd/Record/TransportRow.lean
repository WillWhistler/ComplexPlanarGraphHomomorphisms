module

public import SymPlGH.Evaluation.Odd.Record.TwistedRow
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport

/-!
# Slot permutations on word lines

Lemma 13.27 (`α_g γ_i = γ_(g(i))`, and the passages intertwine `α_g`), Section 14,
Lemma 13.27 (positions moved by the lists of the branches) and Lemma 14.37.

A slot permutation `h` moves a selected word to the word of the same letters at the moved slots
(`SelWord.move`): the positions of the moved word are the positions moved by `h` (`posOf_move`), so
`α_h ⊗ I` carries the selected part of a word into that of the moved word (`slot_selProj`). On words
of line letters the image of a line under `α_h ⊗ I` is therefore the combination of the lines of the
moved word read on the coordinates of the word (`movedLine`), with coefficients read by the lines
(`slot_line_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace SelWord

/-- **The selected word moved by a slot permutation**: the same letters at the moved slots. -/
def move (h : R.Perms) : SelWord R → SelWord R
  | [] => []
  | s :: rest => ⟨s.1, R.readerAct h s.1 s.2⟩ :: move h rest

/-- Moving a selected word keeps its letters. -/
theorem letters_move (h : R.Perms) : ∀ sw : SelWord R, (move h sw).letters = sw.letters
  | [] => rfl
  | s :: rest => by
      change s.1 :: SelWord.letters (move h rest) = s.1 :: SelWord.letters rest
      rw [letters_move h rest]

end SelWord

/-- The positions of a moved word are the moved positions. -/
theorem posOf_move (h : R.Perms) : ∀ sw : SelWord R,
    R.posOf (SelWord.move h sw) = R.movePos h sw.letters (R.posOf sw)
  | [] => rfl
  | s :: rest => by
      funext k
      cases k with
      | zero =>
          simp [SelWord.move, RecordDatum.posOf, RecordDatum.movePos, RecordDatum.moveAt]
      | succ k =>
          have h1 : (fun j => R.posOf (s :: rest) (j + 1)) = R.posOf rest := by
            funext j; simp [RecordDatum.posOf]
          have := congrFun (posOf_move h rest) k
          rw [show R.posOf (SelWord.move h (s :: rest)) (k + 1) = R.posOf (SelWord.move h rest) k by
            simp [SelWord.move, RecordDatum.posOf]]
          rw [show R.movePos h (SelWord.letters (s :: rest)) (R.posOf (s :: rest)) (k + 1) =
              R.movePos h (SelWord.letters rest) (R.posOf rest) k by
            simp only [SelWord.letters, List.map_cons, RecordDatum.movePos]; rw [h1]]
          exact this

/-- Transported readers along an equality of letter lists, on vectors. -/
theorem selAt_mulVec_cast {u u' : List (Fin R.letters)} (e : u' = u) (p : ℕ → ℕ)
    (x : R.Reg × WordIdx R.letterDim u' → L.K) :
    R.selAt laws u p *ᵥ (fun q => x (q.1,castIdx e.symm q.2)) =
      fun q => (R.selAt laws u' p *ᵥ x) (q.1,castIdx e.symm q.2) := by
  subst e
  rfl

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- A line of a selected word read on the coordinates of a word with the same letters. -/
def castLine (sw' : SelWord R) {u : List (Fin R.letters)} (e : sw'.letters = u) (b c : Fin M.blocks)
    (j : Fin (M.size b)) (k : Fin (M.size c)) : R.Reg × WordIdx R.letterDim u → L.K :=
  fun q => W.line sw' b c j k (q.1,castIdx e.symm q.2)

/-- **Expansion in the lines of a word with the same letters**: a vector selected at the positions of
`sw'` is the combination of the lines of `sw'`, read by the lines. -/
theorem sel_expand_cast (sw' : SelWord R) (hl : ∀ s ∈ sw', M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw'.letters = u) (y : R.Reg × WordIdx R.letterDim u → L.K)
    (hy : R.selAt laws u (R.posOf sw') *ᵥ y = y) :
    y = ∑ b, ∑ c, ∑ j, ∑ k, (R.inner (W.castLine sw' e b c j k) y / W.norm sw' c) • W.castLine sw' e b c j k := by
  subst e
  rw [← R.selProj_eq_selAt laws sw'] at hy
  have ex := W.sel_expand sw' hl y
  rw [hy] at ex
  exact ex

/-- Moving a selected word of lines gives a selected word of lines. -/
theorem isLine_move (h : R.Perms) {sw : SelWord R} (hl : ∀ s ∈ sw, M.isLine s.1) :
    ∀ s ∈ SelWord.move h sw, M.isLine s.1 := by
  intro s hs
  have hm : s.1 ∈ (SelWord.move h sw).letters := List.mem_map_of_mem hs
  rw [SelWord.letters_move] at hm
  obtain ⟨s',hs',e⟩ := List.mem_map.mp hm
  rw [← e]
  exact hl s' hs'

end WordLines

end SymPlGH.Evaluation.Odd.Record
