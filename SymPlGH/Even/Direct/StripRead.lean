module

public import SymPlGH.Even.Direct.Route.RouteTies
public import SymPlGH.Even.Direct.ReadLayers
public import SymPlGH.Even.Direct.Compile.CompileForced
public import SymPlGH.Even.Direct.ReadCap

/-!
# The strip coupon with one reader layer after its cup

Lemma 14.23 (the strip of a strand on an old word; genuine cups read at
their output), Lemmas 14.34 and 14.37.

The strip entry on `leg Y` is the read cup of `leg Y` (the genuine cup followed by one layer of readers on
`leg Y legᵛ Yᵛ`, `readCup`), followed on its dual half by the passage of the dual rail from the right
(`bentStripRead`). A reader does not change the value of an expression, so the read strip has the value of the
strip `bentStrip` and the same representation of its entries (`value_bentStripRead`,
`mapRep_bentStripRead`); it is forced up to its reader layer (`forcedR_bentStripRead`). Its reader slots are in the
order `w ++ wᵛ`, as at the genuine read cups.

The entries of the list-`1` table of the route other than the strips and the transports keep the selected parts at
every node (`RouteCoupons.routeTable_selNodesOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Bent

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
  (rr : Fin n) (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, rr]) (tout : ∀ x M, S.output (tp x M) = [rr, lo x])

/-- **The strip coupon read after its cup** (Lemmas 14.23 and 14.37): the read cup of `leg Y`, followed on its
dual half `Yᵛ legᵛ` by the passage of the dual rail `legᵛ` from the right through `Yᵛ`. A state on
`leg Y legᵛ Yᵛ`. -/
def bentStripRead (leg : Letter) (hr : lo (dualLetter leg) = rr) (Y : Word) :
    OExpr S [] ((leg :: Y ++ dualLetter leg :: WordNode.dualWord Y).map lo) :=
  castTarget (bentStrip_out lo rr leg hr Y)
    (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget (bentStrip_mid lo rr leg hr Y) (readCup lo letterCup (leg :: Y)))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id ((leg :: Y).map lo))
        (transportFold lo (fun _ => rr) (fun _ M => M) tp tin tout (WordNode.dualWord Y) 0)))

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

/-- A read selection has value one. -/
theorem value_readsOn_one (w : List (Fin n)) :
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (readsOn (S := S) w) = 1 := by
  ext y x
  have h := mapRep_readsOn (dim := dim) (mat := mat) (S := S) w y x
  rw [h]
  simp only [idxList_eq_iff, Matrix.one_apply]

end Bent

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end Forced

section Ties

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

end Ties

section Table

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The strip entries of an expansion are read strips** (Lemmas 14.23 and 14.37): every entry at the strip label
is the
read strip of its shape `leg Y legᵛ Yᵛ`, from the empty word. -/
def StripTable (X : CompressedExpansion R.signature)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (rr : Fin R.letters) (tp : Letter → ℕ → Fin R.signature.coupons)
    (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, rr])
    (tout : ∀ x M, R.signature.output (tp x M) = [rr, X.letterOf x]) (stripLabel : ℕ) : Prop :=
  ∀ (u v : Word) (e : OExpr R.signature (u.map X.letterOf) (v.map X.letterOf)), X.table stripLabel u v = some e →
    ∃ (leg : Letter) (Y : Word) (hr : X.letterOf (dualLetter leg) = rr), u = [] ∧
      v = leg :: Y ++ dualLetter leg :: WordNode.dualWord Y ∧
        HEq e (bentStripRead X.letterOf letterCup rr tp tin tout leg hr Y)

end Table

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup) (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

end RouteCoupons

end Route

end SymPlGH.Record.Direct
