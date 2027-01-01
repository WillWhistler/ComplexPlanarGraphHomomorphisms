module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalForced
public import SymPlGH.Even.Direct.WordProgramNodes
public import SymPlGH.Even.Direct.WordCaps

/-!
# The identity of a word of the program, node by node

Lemma 14.37.

The entry of the identity of the port word at an address and orientation (`idH`) is computed from the
node at that address:
- a concatenation splits the input selected word at the length of its first part and combines the
  entries of its two parts by the tensor step (`fullRowOf_id_append`); read dually, the parts come in
  the reversed order;
- a dual reads its child in the other orientation;
- a letter or the empty word is a leaf.
The entry is a function of the address, the orientation, the twist, the input selected word and the
column, so it is stored by these keys. It represents the full row of the identity of the port word when the
leaves represent theirs at their output words on line letters (`idH_spec_out`; `idH_spec` asks it at every
output word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt OExpr WordProgram Letter Word)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Words

/-- The port word at an address and orientation. -/
abbrev pw (ws : WordProgram) (i : ℕ) (b : Bool) : Word := portWordAt ws (i, b)

end Words

variable (lo : Letter → Fin R.letters) (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The entry of the identity of a port word**, node by node (Lemma 14.37). -/
def idH (i : ℕ) (b : Bool) (h : R.Perms) (σ : A.Sel) (c : Fin M.blocks) : T.Entry :=
  match ws.getD i .empty with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            T.tensE (fun c₁ => idH r true (1 * h) (A.take (pw ws r true).length σ) c₁)
              (idH l true h (A.drop (pw ws r true).length σ) c)
          else
            T.tensE (fun c₁ => idH l false (1 * h) (A.take (pw ws l false).length σ) c₁)
              (idH r false h (A.drop (pw ws l false).length σ) c)
        else leaf (Expr.id ((pw ws i b).map lo)) (1 : R.Perms) h (A.den σ) c
      else leaf (Expr.id ((pw ws i b).map lo)) (1 : R.Perms) h (A.den σ) c
  | .dual j =>
      if _hj : j < i then idH j (!b) h σ c
      else leaf (Expr.id ((pw ws i b).map lo)) (1 : R.Perms) h (A.den σ) c
  | _ => leaf (Expr.id ((pw ws i b).map lo)) (1 : R.Perms) h (A.den σ) c
termination_by i
decreasing_by all_goals assumption

variable {lo ws A T leaf}

/-- Full rows are invariant under an equality of the output selected words. -/
theorem WordLines.fullRowOf_sv_congr (W : WordLines M) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su : SelWord R) {sv sv' : SelWord R} (hs : sv = sv')
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e ℓ h su sv' eu (hs ▸ ev) c := by
  subst hs
  rfl

/-- **The tensor step of the identities of two words** represents the identity of their
concatenation (`fullRowOf_id_append`). -/
theorem tensE_id_step (W : WordLines M)
    {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    {w u u' : List (Fin R.letters)} (hw : w = u ++ u') (hlines : ∀ a ∈ w, M.isLine a) (h : R.Perms)
    (su : SelWord R) (eu : su.letters = w) (ev : (SelWord.move h su).letters = w) (c : Fin M.blocks)
    (x : Fin M.blocks → T.Entry) (y : T.Entry)
    (hx : ∀ c₁ (e₁ : SelWord.letters (su.take u.length) = u)
      (ev₁ : (SelWord.move (1 * h) (su.take u.length)).letters = u),
      T.Represents (x c₁) (W.fullRowOf hsize (Expr.id u) (1 : R.Perms) (1 * h) (su.take u.length)
        (SelWord.move (1 * h) (su.take u.length)) e₁ ev₁ c₁))
    (hy : ∀ (e₂ : SelWord.letters (su.drop u.length) = u')
      (ev₂ : (SelWord.move h (su.drop u.length)).letters = u'),
      T.Represents y (W.fullRowOf hsize (Expr.id u') (1 : R.Perms) h (su.drop u.length)
        (SelWord.move h (su.drop u.length)) e₂ ev₂ c)) :
    T.Represents (T.tensE x y) (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h su (SelWord.move h su) eu ev c) := by
  subst hw
  have e₁ : SelWord.letters (su.take u.length) = u := by
    rw [SelWord.letters_take, eu, List.take_left' rfl]
  have e₂ : SelWord.letters (su.drop u.length) = u' := by
    rw [SelWord.letters_drop, eu, List.drop_left' rfl]
  have f₁ : (SelWord.move (1 * h) (su.take u.length)).letters = u := by rw [SelWord.letters_move, e₁]
  have f₂ : (SelWord.move h (su.drop u.length)).letters = u' := by rw [SelWord.letters_move, e₂]
  have hsv : outSel couponOut (Expr.tensor (Expr.id (S := R.signature) u) (Expr.id u')) (idTensorLabels u u')
      (SelWord.move h su) = SelWord.move h su := by
    change SelWord.move 1 ((SelWord.move h su).take u.length) ++ (SelWord.move h su).drop u.length = _
    rw [SelWord.move_one, List.take_append_drop]
  have ev' : (outSel couponOut (Expr.tensor (Expr.id (S := R.signature) u) (Expr.id u')) (idTensorLabels u u')
      (SelWord.move h su)).letters = u ++ u' := by rw [hsv]; exact ev
  have key := W.fullRowOf_id_append hsize u u' hlines h su eu e₁ e₂ f₁ f₂ ev' c
  have bank := hbank (Expr.id (u ++ u')) (1 : R.Perms) h su (SelWord.move h su) eu ev c rfl (keepsSel_id _) hlines rfl
  rw [W.fullRowOf_sv_congr (Expr.id (u ++ u')) _ h su hsv.symm eu ev c] at bank ⊢
  change T.Represents _ (W.fullRowOf hsize (Expr.id (u ++ u')) (idLabels (u ++ u')) h su _ eu _ c)
  change InLines T.rep (W.fullRowOf hsize (Expr.id (u ++ u')) (idLabels (u ++ u')) h su _ eu _ c) at bank
  rw [key] at bank ⊢
  exact T.tensE_spec (fun c₁ => hx c₁ e₁ f₁) (hy e₂ f₂) bank

end SymPlGH.Evaluation.Odd.Record
