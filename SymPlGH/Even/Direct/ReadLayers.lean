module

public import SymPlGH.Even.Direct.StripBend
public import SymPlGH.Even.Direct.RailCopyFold
public import SymPlGH.Even.Direct.Compile.CompileDatum
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransport

/-!
# Coupons read at their output: read cups, the bent strip and the COPY fold with reader layers

Lemma 14.34 (a genuine cup is read at its output, and intertwines Theta_i with its mate), Lemmas 14.24 and 14.34 (the
coupons that carry positions; an occurrence is read at its output), Lemma 14.23 (the strip), Section 14 (COPY).

A coupon that does not carry positions (a genuine cup, a COPY coupon of a rail) enters a table entry followed
by the reader layer of its output word. The reader layer has the identity as value (`mapRep_comp_reads`), so
the values are unchanged, and the expression keeps the selected parts at every node (`Expr.SelNodes`):

* `letterCupRead`: the cup coupon of a letter followed by the readers of its two legs;
* `selNodes_wordCup`: the cup of a word nested from read letter cups;
* `selNodes_bentStrip`: the strip of the datum, from read letter cups and rail passages that carry positions;
* `oneLeafRead`, `dupLeafRead`, `selNodes_copyFold`: COPY of a rail word from read COPY coupons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- Casting the target does not change the occurrence head. -/
theorem occHead_castTarget' (carries : Fin S.coupons → Bool) {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    Expr.occHead carries (castTarget h e) = Expr.occHead carries e := by
  subst h; rfl

/-- Casting the source does not change the occurrence head. -/
theorem occHead_castSource' (carries : Fin S.coupons → Bool) {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    Expr.occHead carries (castSource h e) = Expr.occHead carries e := by
  subst h; rfl

/-- Casting the target does not change the select nodes. -/
theorem selNodes_castTarget' (carries : Fin S.coupons → Bool) {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    Expr.SelNodes carries (castTarget h e) ↔ Expr.SelNodes carries e := by
  subst h; rfl

/-- **An occurrence followed by the reader layer of its output keeps the selected parts.** -/
theorem selNodes_comp_reads (carries : Fin S.coupons → Bool) {u v : List (Fin n)} (e : OExpr S u v)
    (h : Expr.occHead carries e = true) :
    Expr.SelNodes carries (SymPlGH.Evaluation.Odd.Record.Expr.comp e (readsOn (S := S) v)) :=
  Or.inl ⟨h, isReads_readsOn v⟩

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

/-- **The reader layer of the output does not change the value.** -/
theorem mapRep_comp_reads {u v : List (Fin n)} {e : OExpr S u v} {G : List ℕ → List ℕ → K} (h : MapRep dim mat e G) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.comp e (readsOn (S := S) v)) G :=
  (mapRep_comp h (mapRep_readsOn v)).congr fun y x => lsum_delta_left v y (fun m => G m (idxList dim u x))

end Generic

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The read cup of a letter** (Section 14): the cup coupon of its datum letter followed by the readers of
its two legs. -/
def letterCupRead (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    OExpr R.signature [] [lo a, lo (dualLetter a)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (letterCupOf lo hdual a) (readsOn [lo a, lo (dualLetter a)])

/-- The read letter cup represents the cup. -/
theorem mapRep_letterCupRead (genuine : CupsGenuine R) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    MapRep R.letterDim R.signatureMat (letterCupRead lo hdual a) (cupRep 1) := by
  refine mapRep_comp_reads ?_
  unfold letterCupOf
  rw [mapRep_castTarget, mapRep_castSource]
  exact mapRep_cupCoupon R genuine (lo a)

end Datum

end SymPlGH.Record.Direct
