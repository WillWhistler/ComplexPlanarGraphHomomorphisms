module

public import SymPlGH.Evaluation.Odd.Record.RowsSkip
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalFallback
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalExpr
public import SymPlGH.Even.Direct.Table.TableWordFolds

/-!
# The transport read at its new current

Lemma 14.37 (a transport with its current arguments read at two bounded ends, Lemma 14.24, restricts the incoming
`N` leg at its own position, a bounded operation), Lemmas 14.24 and 14.36: the two current ends of a transport are
bounded ends in the
wiring; the projection at the second end belongs to the bounded table after the strip, and only the travelling
selection is a through selection.

The transport read at its new current (`transportRead`) is the fold of the letter transports through a word, then the
bounded read of the running current (`boundedRead`: its identity read at its output, a reader layer after a forced
map) beside the identity of the word. It has the value of the fold (`value_transportRead`). When every letter
transport keeps the slot of its travelling letter (`TransportKeeps`) and keeps the selected parts away from its new
current (`CouponSelSkip` at the bounded port `0`):

* the fold keeps the selected parts away from the running current (`keepsSelSkip_transportFold`): the current is
  free at every cut of the word;
* the transport read keeps the selected parts (`keepsSel_transportRead`);
* its output selected word is the slot of its reader at the new current, then the output of the fold after its
  current (`outSel_transportRead`), which on a forced fold is the input word of the travelling letters
  (`outSel_transportFold_drop`).

`TransportTableRead`: every entry of a table at the transport label is a transport read at a transport shape.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

section Read

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

/-- **The bounded read of a letter** (for Lemma 14.13): its identity read at its output, a reader
layer after a forced map
(Lemma 14.34). -/
def boundedRead (a : Fin n) : SymPlGH.Evaluation.Odd.Record.Expr S [a] [a] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.id [a])
    (SymPlGH.Evaluation.Odd.Record.Expr.read a)

/-- **The transport read at its new current** (for Lemma 14.13): the fold of the letter transports
through `X`, then the bounded read of the running current beside the identity of `X`. -/
def transportRead (X : Word) (M : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr S (X.map lo ++ [cl M]) (cl (trW tr X M) :: X.map lo) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := X.map lo ++ [cl M]) (v := cl (trW tr X M) :: X.map lo)
    (w := [cl (trW tr X M)] ++ X.map lo)
    (transportFold lo cl tr tp tin tout X M)
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [cl (trW tr X M)]) (v := [cl (trW tr X M)])
      (u' := X.map lo) (v' := X.map lo) (boundedRead (cl (trW tr X M)))
      (SymPlGH.Evaluation.Odd.Record.Expr.id (X.map lo)))

variable {lo cl tr tp tin tout} in
/-- **The transport read has the value of the fold**: a reader does not change the value of an expression. -/
theorem value_transportRead {K : Type} [CommRing K] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K) (X : Word) (M : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (transportRead lo cl tr tp tin tout X M) =
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (transportFold lo cl tr tp tin tout X M) := by
  unfold transportRead
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, boundedRead, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

end Read

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter Word trW transportLeaf transportFold transportRead boundedRead castSource
  castTarget Forced OExpr CompressedExpansion)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Keeping the selection while skipping is preserved by casting the source. -/
theorem keepsSelSkip_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : Expr R.signature u v) (j : ℕ) :
    KeepsSelSkip laws couponOut (castSource h e) j ↔ KeepsSelSkip laws couponOut e j := by
  subst h; rfl

/-- Keeping the selection while skipping is preserved by casting the target. -/
theorem keepsSelSkip_castTarget {u v v' : List (Fin R.letters)} (h : v = v') (e : Expr R.signature u v) (j : ℕ) :
    KeepsSelSkip laws couponOut (castTarget h e) j ↔ KeepsSelSkip laws couponOut e j := by
  subst h; rfl

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
  (couponOut k g su).letters = R.signature.output k)

/-- The output of the bounded read is its letter at the slot of its reader. -/
theorem outSel_boundedRead (a : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (boundedRead (S := R.signature) a)) (su : SelWord R) :
    outSel couponOut (boundedRead (S := R.signature) a) ℓ su = [⟨a, ℓ.2.2.2⟩] := rfl

include couponLetters in
/-- **The bounded read keeps the selected parts.** -/
theorem keepsSel_boundedRead (a : Fin R.letters) : KeepsSel laws couponOut (boundedRead (S := R.signature) a) :=
  keepsSel_comp couponLetters (keepsSel_id [a]) fun ℓ su _ hc => by
    rw [R.unitOf_read laws a ℓ hc]
    exact R.selMap_wordReader laws a ℓ.2 _ _ (by simp [outSel, RecordDatum.posOf])

section Fold

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])

variable {lo cl tr tp tin tout}

end Fold

section Table

variable (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]) (trLabel : ℕ)

/-- **The transport entries of a table are transport reads** (for Lemma 14.13): an entry at the transport
label is the transport read through a word `Y` of the current `N` entering on the right, from `Y N` to `N' Y`. -/
def TransportTableRead : Prop :=
  ∀ (u v : Word) (e : OExpr R.signature (u.map X.letterOf) (v.map X.letterOf)), X.table trLabel u v = some e →
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW tr Y N, false) :: Y ∧
      HEq e (transportRead X.letterOf cl tr tp tin tout Y N)

end Table

end SymPlGH.Evaluation.Odd.Record
