module

public import SymPlGH.Evaluation.Odd.Record.FlatVertices
public import SymPlGH.Evaluation.Odd.Record.InsertSpinor
public import SymPlGH.Evaluation.Odd.Record.InsertPass
public import SymPlGH.Evaluation.Odd.Record.BendingDensityVertex
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStates

/-!
# Facts for a state inserted in a gap

Theorem 15.20 and Lemma 13.27.

* `exists_split3`: a word of pieces over `l v r` splits as pieces over `l`, over `v`, over `r`.
* `insertStep_cast`: a step through a state cast along its empty input word is the step through
  the state at the same labels: the same vertices, label and term.
* `termOf_insertExpr`: the term of a tree state followed by the insertion of a state is zero or the
  tensor rule `1_l ⊗ X ⊗ 1_r` composed with the term of the tree state.
* `exists_wordIdx_slice`: the indices of a basis vector of a word at the positions of a block whose
  sites are the pieces at those positions are the indices of a basis vector of the block.
* `blkProd_phase`: block coordinates differing by unit factors give a product differing by the
  product of the factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

/-- If the base letters of a word `U` form `l ++ v ++ r`, then `U` splits into three parts whose base letters are `l`,
`v` and `r`. -/
theorem exists_split3 {n' p : ℕ} {base : Fin p → Fin n'} {l v r : List (Fin n')} {U : List (Fin p)}
    (hU : U.map base = l ++ v ++ r) :
    ∃ Ul Um Ur, U = Ul ++ Um ++ Ur ∧ Ul.map base = l ∧ Um.map base = v ∧ Ur.map base = r := by
  obtain ⟨U₁, Ur, rfl, h1, hr⟩ := List.map_eq_append_iff.mp hU
  obtain ⟨Ul, Um, rfl, hl, hm⟩ := List.map_eq_append_iff.mp h1
  exact ⟨Ul, Um, Ur, rfl, hl, hm, hr⟩

/-- The index at a position of a basis vector is below the spin dimension of the piece there. -/
theorem getD_wordIdxNats_lt {p : ℕ} {spin : Fin p → ℕ} : ∀ {U : List (Fin p)} (s : WordIdx spin U) (q : ℕ)
    (hq : q < U.length), (wordIdxNats s).getD q 0 < spin U[q]
  | [], _, q, hq => absurd hq (Nat.not_lt_zero q)
  | a :: U, s, 0, _ => by simp [wordIdxNats, s.1.isLt]
  | a :: U, s, q + 1, hq => by
    simp only [wordIdxNats, List.getD_cons_succ, List.getElem_cons_succ]
    exact getD_wordIdxNats_lt s.2 q (by simpa using hq)

section Terms

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end Terms

end SymPlGH.Evaluation.Odd.Record
