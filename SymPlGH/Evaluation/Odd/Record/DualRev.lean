module

public import SymPlGH.Evaluation.Odd.Record.Mirror

/-!
# The reversed dual word by recursion

Lemmas 13.27 and 15.23. The reversed dual word `wᵛ` written by
recursion on `w` (`dualRev`, equal to `(w.reverse).map dual` by `dualRev_eq`), so that `(a :: w)ᵛ` is
`wᵛ ++ [aᵛ]` by definition, with the reversed index tuples (`dualRevIdx`), which are the reversed
tuples `revIdx` of the planar reflection read along `dualRev_eq` (`revIdx_eq_cast_dualRevIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

section Words

variable {n : ℕ} (dim : Fin n → ℕ) (dual : Fin n → Fin n)

/-- **The reversed dual word** `wᵛ`: the letters in the reverse order, each replaced by its dual. -/
def dualRev : List (Fin n) → List (Fin n)
  | [] => []
  | a :: w => dualRev w ++ [dual a]

/-- The dual reversal is the reversed word with dual letters. -/
theorem dualRev_eq : ∀ w : List (Fin n), dualRev dual w = w.reverse.map dual
  | [] => rfl
  | a :: w => by simp [dualRev, dualRev_eq w]

/-- The dual reversal of a concatenation is the concatenation of the dual reversals in reverse order. -/
theorem dualRev_append : ∀ u u' : List (Fin n), dualRev dual (u ++ u') = dualRev dual u' ++ dualRev dual u
  | [], u' => by simp [dualRev]
  | a :: u, u' => by simp [dualRev, dualRev_append u u']

/-- **The reversed index tuple** on `dualRev`. -/
def dualRevIdx (hd : ∀ a, dim (dual a) = dim a) :
    ∀ w : List (Fin n), WordIdx dim w → WordIdx dim (dualRev dual w)
  | [], _ => ()
  | a :: w, x => (appendEquiv dim (dualRev dual w) [dual a]).symm
      (dualRevIdx hd w x.2, (Fin.cast (hd a).symm x.1, ()))

/-- The inverse concatenation identification commutes with a cast of the left word. -/
theorem appendEquiv_symm_cast_left {W W' : List (Fin n)} (v : List (Fin n)) (h : W = W')
    (r : WordIdx dim W) (t : WordIdx dim v) :
    cast (congrArg (WordIdx dim) (congrArg (· ++ v) h)) ((appendEquiv dim W v).symm (r, t)) =
      (appendEquiv dim W' v).symm (cast (congrArg (WordIdx dim) h) r, t) := by
  subst h; rfl

end Words

end SymPlGH.Evaluation.Odd.Record
