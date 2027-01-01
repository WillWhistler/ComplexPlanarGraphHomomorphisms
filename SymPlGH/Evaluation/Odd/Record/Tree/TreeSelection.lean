module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocks

/-!
# The reader selection at the positions of a tree state

See Section 15.

A piece is a letter with a selection by readers: `pieceOf a rs` for the letter `a` and the slots
`rs` of the readers applied to it, outermost last. The readers of a shaped input sit on the
letters of its tree state; each position of its word is an external output of exactly one vertex,
which records the slots of the readers applied there, transported by the labels of the coupons
attached after them to their right (`stepVertices`).

* `treeReaderAt`: the reader slots recorded at a position.
* `treeSel`: the word of pieces of a tree state, position by position.
* `AllRead`: every position carries a reader slot.
* `treeSel_map`: the word of pieces lies over the word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n p : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The reader slots recorded at position `q` among the external outputs of a list of vertices. -/
def treeReaderAt (vs : List (TreeVertex S G)) (q : ℕ) : List ℕ :=
  (((vs.flatMap fun x => x.outputs.filterMap id).find? fun y => y.1 = q).map Prod.snd).getD []

/-- **The word of pieces of a tree state**: at position `q` the piece of the letter `w[q]` with
the reader slots recorded at `q`. -/
def treeSel (act : G → Fin n → ℕ → ℕ) (pieceOf : Fin n → List ℕ → Fin p) {w : List (Fin n)}
    (t : Expr S [] w) (ℓ : Expr.Labels G readers t) : List (Fin p) :=
  List.ofFn fun i : Fin w.length => pieceOf w[i] (treeReaderAt (treeVertices act t ℓ) i)

/-- **The word of pieces lies over the word.** -/
theorem treeSel_map (act : G → Fin n → ℕ → ℕ) (pieceOf : Fin n → List ℕ → Fin p)
    {base : Fin p → Fin n} (hb : ∀ a rs, base (pieceOf a rs) = a) {w : List (Fin n)}
    (t : Expr S [] w) (ℓ : Expr.Labels G readers t) : (treeSel act pieceOf t ℓ).map base = w := by
  simp [treeSel, List.map_ofFn, Function.comp_def, hb]

end SymPlGH.Evaluation.Odd.Record
