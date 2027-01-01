module

public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabels
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# Labelled nodes along a map of coupon types

See Lemma 14.36 (the labellings at the root of the walk), Section 15 (the record of a
closed expression depends on its coupons through their matrices), read in the labelled frame of Lemmas 13.25 and 13.27.

Along a map of coupon types keeping the words and the matrices of the coupons, the expansion of a mapped node is the
mapped expansion (`CExpr.expandVars_mapSig`), so its arities and the coordinates of its word nodes are those of the
node (`arityC_mapSig`, `wordCoords_mapSig`), and the codes of a mapped labelling are those of the labelling
(`agrees_mapSig`). A labelled node therefore maps to a labelled node, the labellings carried by `Expr.labelsMap`, when
the oracle of the image has the turns of the oracle at the node (`nodeLabelled_mapSig`, read at a visit as
`RowVisit.Labelled`):
the root of the walk of the datum with mirrors is labelled when the root of the walk of the text is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.Expr (labelsMap arity_mapSig encode_mapSig)
open PlanarCounting.Statement (ExactFieldPresentation)

section Coords

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  (X : CompressedExpansion S) (ws : WordProgram)

end Coords

section Agree

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d) (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

/-- **A mapped labelling has the codes of the labelling.** -/
theorem agrees_mapSig {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e) (ps : List ℕ)
    (y : List (Fin d)) :
    Agrees code hr (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ) ps y ↔
      Agrees code hr e ℓ ps y := by
  unfold Agrees
  rw [encode_mapSig code hr f hin hout e ℓ]

end Agree

section Labelled

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {S S' : CouponSignature n}
  (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  (hmat : ∀ k, HEq (mat' (f k)) (mat k)) {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {q d : ℕ} {CL : RecordCodeLegs R laws q} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {hrL : ∀ a, readers a ≤ d} {op : Fin q → Fin q → Fin q → Fin q} {X : CompressedExpansion S} {ws : WordProgram}
  {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} {Asel Asel' : SelAlg R} {N : ℕ}
  {O : (Fin N → Fin q) → ℕ → Asel.Sel} {O' : (Fin N → Fin q) → ℕ → Asel'.Sel} {D : (Fin N → Fin q) → Prop}

end Labelled

end SymPlGH.Record.Direct
