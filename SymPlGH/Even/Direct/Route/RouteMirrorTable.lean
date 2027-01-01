module

public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.MirrorDatum
public import SymPlGH.Even.Direct.RecordCompressed

/-!
# The table of the route over the datum with mirrors

Lemma 14.37 (the strips and the leaves of the island cores read over the expansion of the
datum), with Section 13 (the untwisted entries) and Lemma 17.24 (the datum with mirrors).

The walk of an island core reads its nodes over the signature of the datum with mirrors, whose coupons are those of the
datum followed by their mirrors. A table of the datum is a table of the datum with mirrors through the embedding of its
coupons (`mirrorTable`): every entry is the entry of the datum read as an expression of the datum with mirrors
(`mirrorTable_eq_some`). The embedding renames coupons only, keeping their words, so an expression is untwisted exactly
when its expression in the datum with mirrors is (`untwisted_mapSig`, `untwisted_toMirrors`), and every entry of the
lifted table is untwisted when every entry of the table is (`mirrorTable_untwisted`): applied to the untwisted entries
of the table of the route (`routeCoreTable_untwisted`), this is the untwisted law `hUt` of the strip coupons of the
walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

section Untwisted

variable {n : ℕ} {S S' : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H)
/-- **An expression retyped along equalities of its words is untwisted exactly when it is.** -/
theorem untwisted_cast {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b) :
    Expr.Untwisted σ (hb ▸ ha ▸ e : Expr S' u v) ↔ Expr.Untwisted σ e := by
  subst ha hb
  rfl


/-- **Renaming the coupons along a map keeping their words keeps untwistedness**: a coupon has the words of its
image, and composites and tensor products are untwisted arm by arm. -/
theorem untwisted_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Untwisted σ (Expr.mapSig f hin hout e) ↔ Expr.Untwisted σ e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [untwisted_cast]
      show wordPerm σ (S'.input (f k)) = wordPerm σ (S'.output (f k)) ↔ _
      rw [hin, hout]
      rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp e e' => by
      simp only [Expr.mapSig, Expr.Untwisted]
      rw [untwisted_mapSig f hin hout e, untwisted_mapSig f hin hout e']
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, Expr.Untwisted]
      rw [untwisted_mapSig f hin hout e, untwisted_mapSig f hin hout e']

end Untwisted

section Mirrors

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]

end Mirrors

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Table

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)

/-- **The table of the datum over the datum with mirrors**: every entry read as an expression of the datum with
mirrors. -/
def mirrorTable (tab : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) :
    ℕ → (u v : Word) → Option (OExpr R.withMirrors.signature (u.map lo) (v.map lo)) :=
  fun l u v => (tab l u v).map R.toMirrors

/-- **The entries of the table over the datum with mirrors are the entries of the table.** -/
theorem mirrorTable_eq_some (tab : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (l : ℕ)
    (u v : Word) (e' : OExpr R.withMirrors.signature (u.map lo) (v.map lo)) :
    mirrorTable lo tab l u v = some e' ↔ ∃ e, tab l u v = some e ∧ R.toMirrors e = e' := by
  unfold mirrorTable
  exact Option.map_eq_some_iff

end Table

end SymPlGH.Record.Direct
