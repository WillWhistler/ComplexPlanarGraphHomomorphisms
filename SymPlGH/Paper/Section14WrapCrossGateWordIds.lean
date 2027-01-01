module

public import SymPlGH.Paper.Section14WrapCrossGateWordTyped
public import SymPlGH.Paper.Section14PlusCrossDualBent
public import SymPlGH.Paper.Section14PlusColourDrop

/-!
# The typed identities of a crossing wrap have the value `1` (Lemma 14.51)

The identity of the port and the identities of the dual string in the gate of a crossing wrap are expressions of
identities (`Expr.IdOnly`): replacing readers by identities keeps them so (`idOnly_dropReads`), and so does the typed
image (`typedImage_idOnly`). So at every consistent labels their typed images have the value `1`
(`unitOf_typedImage_idOnly`), as `wrapYGate_hgate` asks of the typed identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Ids

variable {n : ℕ} {S : CouponSignature n}

/-- The identities of a word are an expression of identities. -/
theorem idOnly_idsE : ∀ w : List (Fin n), Expr.IdOnly (idsE (S := S) w)
  | [] => trivial
  | [_] => trivial
  | _ :: a' :: w => ⟨trivial, idOnly_idsE (a' :: w)⟩

/-- Replacing readers keeps an expression of identities. -/
theorem idOnly_dropReads : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e →
    Expr.IdOnly (dropReads P e)
  | _, _, _, .coupon _, h => h.elim
  | _, _, _, .id _, _ => trivial
  | _, _, _, .read _, h => h.elim
  | P, _, _, .comp f g, h => ⟨idOnly_dropReads _ f h.1, idOnly_dropReads _ g h.2⟩
  | P, _, _, .tensor f g, h => ⟨idOnly_dropReads _ f h.1, idOnly_dropReads _ g h.2⟩

/-- An expression of identities is untwisted. -/
theorem untwisted_idOnly {H : Type} [Group H] (σ : Fin n → H) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → Expr.Untwisted σ e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨untwisted_idOnly σ f h.1, untwisted_idOnly σ g h.2⟩
  | _, _, .tensor f g, h => ⟨untwisted_idOnly σ f h.1, untwisted_idOnly σ g h.2⟩

/-- Casting the words keeps an expression of identities. -/
theorem castExpr_idOnly {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (h : Expr.IdOnly e) : Expr.IdOnly (Bend.castExpr hu hv e) := by
  subst hu hv
  exact h

end Ids

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The typed image of an expression of identities is an expression of identities.** -/
theorem typedImage_idOnly : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    Expr.IdOnly e → Expr.IdOnly (LiftedLetters.typedImage I ρ e h)
  | _, _, _, .coupon _, _, he => he.elim
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, he => he.elim
  | ρ, _, _, .comp f g, h, he => ⟨typedImage_idOnly ρ f h.1 he.1, typedImage_idOnly ρ g h.2 he.2⟩
  | ρ, _, _, .tensor f g, h, he => castExpr_idOnly _ _ _
      ⟨typedImage_idOnly _ f h.1 he.1, typedImage_idOnly ρ g h.2 he.2⟩

/-- **The typed image of an expression of identities on a word has the value `1`** at every consistent labels. -/
theorem unitOf_typedImage_idOnly (laws : R.Laws) (ρ : H) {w : List (Fin n)} (e : OExpr S w w)
    (h : Expr.Untwisted T.σ e) (he : Expr.IdOnly e) (ℓ : Expr.Labels R.Perms R.readerCount
      (LiftedLetters.typedImage I ρ e h)) (hc : R.ConsistentNode laws (LiftedLetters.typedImage I ρ e h) ℓ) :
    R.unitOf laws (LiftedLetters.typedImage I ρ e h) ℓ = 1 :=
  eq_of_heq (unitOf_idOnly laws _ (typedImage_idOnly I ρ e h he) ℓ hc)

end Typed

end SymPlGH.Paper.Section14Record
