module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateAtoms

/-!
# Region labels read off the label strands

See Lemma 17.27: for a complete assignment one exterior fibre label is fixed and the labels are
propagated through the planar dual graph, along a tree, with every remaining edge (dual loops included) checked,
since the relative product is zero on mismatched ends; then the contraction is taken at fixed tags.

Every sort letter carries label strands whose coordinates are the transition of its wire. So a
coordinate of a letter, together with the label of the region on its left, determines the label of
the region on its right, or is a ghost (`next`). A label path of a word is **read** off a coordinate
tuple when every letter carries its labels to the next region (`Reads`); the path is determined by its
left label (`reads_unique`). The **strand blocks** of a matrix (`strandBlk`) are its entries at
coordinates read along the two label paths.

An atom is **consistent** when every nonzero entry at an input read from a label carries it to an
output read from the same label, with the same right label (`StrandConsistent`): on the label strands the
coupon letters are single-strand matrix units at real transitions, the readers project them, and an
inadmissible configuration has zero letters. Then a closed expression has its coordinate value equal
to the labelled evaluation of its strand blocks at every exterior label
(`value_eq_lvalB_strandBlk`): the consistency of the labels needs no separate check, since the
contraction itself vanishes on mismatched ends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix Kronecker BigOperators

variable {n : ℕ} {Λ : Type} {dim : Fin n → ℕ}
  (next : ∀ x : Fin n, Fin (dim x) → Λ → Option Λ)

/-- **A label path is read off a coordinate tuple**: every letter carries the label on its left to
the label on its right. -/
def Reads : ∀ w : List (Fin n), Path Λ w → WordIdx dim w → Prop
  | [], _, _ => True
  | x :: w, p, s => next x s.1 (p 0) = some (p (Fin.succ 0)) ∧ Reads w (fun i => p i.succ) s.2

variable {next}

/-- A path of a concatenation is read off a coordinate tuple exactly when its two parts are. -/
theorem reads_append : ∀ (u u' : List (Fin n)) (p : Path Λ (u ++ u')) (i : WordIdx dim (u ++ u')),
    Reads next (u ++ u') p i ↔
      Reads next u (pathL u u' p) (appendEquiv dim u u' i).1 ∧
        Reads next u' (pathR u u' p) (appendEquiv dim u u' i).2
  | [], u', p, i => by
    have hp : pathR [] u' p = p := funext fun j => congrArg p (Fin.ext (by simp))
    simp only [Reads, true_and, hp]
    rfl
  | x :: w, u', p, i => by
    obtain ⟨t, r⟩ := i
    have hL : (fun j : Fin (w.length + 1) => pathL (x :: w) u' p j.succ) =
        pathL w u' (fun j => p j.succ) := funext fun j => congrArg p (Fin.ext (by simp))
    have hR : pathR (x :: w) u' p = pathR w u' (fun j => p j.succ) :=
      funext fun j => congrArg p (Fin.ext (by simp; omega))
    have h0 : pathL (x :: w) u' p 0 = p 0 := rfl
    have h1 : pathL (x :: w) u' p (Fin.succ 0) = p (Fin.succ (0 : Fin ((w ++ u').length + 1))) := rfl
    have ih := reads_append w u' (fun j => p j.succ) r
    show (next x t (p 0) = some (p (Fin.succ (0 : Fin ((w ++ u').length + 1)))) ∧
        Reads next (w ++ u') (fun j => p j.succ) r) ↔
      ((next x t (pathL (x :: w) u' p 0) = some (pathL (x :: w) u' p (Fin.succ 0)) ∧
        Reads next w (fun j => pathL (x :: w) u' p j.succ) (appendEquiv dim w u' r).1) ∧
        Reads next u' (pathR (x :: w) u' p) (appendEquiv dim w u' r).2)
    rw [h0, h1, hL, hR, ih]
    tauto

variable {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K]
  (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)

variable (next)

variable {next M}

variable [Fintype Λ] [DecidableEq Λ]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
