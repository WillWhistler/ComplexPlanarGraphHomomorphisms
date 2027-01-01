module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWords
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Evaluation.Odd.Record.RowsExpr
public import SymPlGH.Evaluation.Odd.Record.TransportRow
public import SymPlGH.Evaluation.Odd.Record.SelectedNodes

/-!
# Rows on selected inputs and at a twist

Lemma 14.37 (rows before restricting to
lines).

The rows of a twisted node at a column see its value at the unit only through the input lines of the selected input word,
moved by the twist, and these are selected at the moved positions: two nodes whose values agree on the selected input
have equal rows (`WordLines.fullRowOf_congr_sel`). The row of a node at a twist `h` is the row of the identity of its
input word at `h`, followed by the row of the node at the twist `1` on the moved input (`WordLines.fullRowOf_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Rows

variable {laws : R.Laws} {M : MoritaLines R laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The row of a node at a twist** (Section 14): the row of the identity of its input word at the
twist, then the row of
the node at the twist `1` on the moved input. -/
theorem WordLines.fullRowOf_twist (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (hc : R.ConsistentNode laws e ℓ) (hs : KeepsSel laws couponOut e) (h : R.Perms) (su : SelWord R)
    (eu : su.letters = u) (sv : SelWord R) (ev : sv.letters = v) (hsv : sv = outSel couponOut e ℓ (SelWord.move h su))
    (hlu : ∀ s ∈ su, M.isLine s.1) (hlv : ∀ s ∈ sv, M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c =
      M.compMap hsize (W.fullRowOf hsize (Expr.id u) 1 h su (SelWord.move h su) eu
          (by rw [SelWord.letters_move, eu]) c)
        (fun c' => W.fullRowOf hsize e ℓ 1 (SelWord.move h su) sv (by rw [SelWord.letters_move, eu]) ev c') := by
  subst hsv
  let ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.id (S := R.signature) u) e) :=
    (R.topLabel e ℓ * 1, 1, ℓ)
  have hc' : R.ConsistentNode laws (Expr.comp (Expr.id (S := R.signature) u) e) ℓ' := ⟨rfl, hc, rfl⟩
  have hu : R.unitOf laws e ℓ = R.unitOf laws (Expr.comp (Expr.id (S := R.signature) u) e) ℓ' := by
    rw [R.unitOf_comp laws _ _ ℓ' hc', R.unitOf_id laws u 1 rfl, Matrix.mul_one]
  rw [W.fullRowOf_congr hsize hu]
  have hm : (SelWord.move h su).letters = u := by rw [SelWord.letters_move, eu]
  exact W.fullRowOf_comp hsize (Expr.id u) e ℓ' hc' (keepsSel_id u) hs h su eu hm ev
    (fun s hs' => isLine_move h hlu s hs') hlv c

end Rows

end SymPlGH.Evaluation.Odd.Record
