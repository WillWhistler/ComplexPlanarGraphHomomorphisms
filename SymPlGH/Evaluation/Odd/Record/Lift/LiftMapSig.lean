module

public import SymPlGH.Evaluation.Odd.Record.ExprSignatureMap
public import SymPlGH.Evaluation.Odd.Record.TwistRouteMembership

/-!
# Lifted terms along a map of coupon types

Lemma 15.18 (the record of a closed expression depends on its coupons through their
matrices), Lemma 17.24, read in the labelled frame of Section 14.

A map of coupon types keeping the input and output words carries every expression to one on the same words with the
same labels (`Expr.mapSig`, `Expr.labelsMap`). When the matrix of the image of every coupon is that of the coupon, the
lifted terms at corresponding labels agree at every right lift (`Expr.liftTerm_mapSig`), hence the values at the unit
(`LiftedLetters.unitL_mapSig`). At the route, the expressions of the untyped signature read in the signature with the
mirrors of its coupon types (`RecordDatum.toMirrors`) have the values of the expressions (`routeUnitL_toMirrors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace Expr

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
  {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
  (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)

/-- The lifted term of an expression cast along equalities of its words, with a heterogeneously equal labelling, is
heterogeneously equal to the lifted term of the expression. -/
theorem liftTerm_cast (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜) (ρ : H)
    {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b)
    (ℓ : Labels G readers (hb ▸ ha ▸ e : Expr S' u v)) (ℓ' : Labels G readers e) (h : HEq ℓ ℓ') :
    HEq (liftTerm A dim σ P mat' Pi readers Θ ρ (hb ▸ ha ▸ e : Expr S' u v) ℓ)
      (liftTerm A dim σ P mat' Pi readers Θ ρ e ℓ') := by
  subst ha hb
  cases h
  rfl

/-- The lifted completion is congruent under equalities of words and heterogeneous equality of the matrix. -/
theorem liftCompletion_heq (g : G) (ρ : H) {a b a' b' : List (Fin n)} (ha : a = a') (hb : b = b')
    {M : Matrix (WordIdx dim b) (WordIdx dim a) 𝕜} {M' : Matrix (WordIdx dim b') (WordIdx dim a') 𝕜}
    (h : HEq M M') :
    HEq (resolve (Pi (nodeTwist σ a b ρ) g)
        (completion A (wordPassageAt σ P a (leftLift σ a ρ)) (wordPassageAt σ P b (leftLift σ b ρ)) M))
      (resolve (Pi (nodeTwist σ a' b' ρ) g)
        (completion A (wordPassageAt σ P a' (leftLift σ a' ρ)) (wordPassageAt σ P b' (leftLift σ b' ρ)) M')) := by
  subst ha hb
  cases h
  rfl

/-- **The lifted terms along a map of coupon types** agree at corresponding labels at every right lift, when the
matrix of every image coupon is that of the coupon. -/
theorem liftTerm_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)
    (hmat : ∀ k, HEq (mat' (f k)) (mat k)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      liftTerm A dim σ P mat' Pi readers Θ ρ (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ) =
        liftTerm A dim σ P mat Pi readers Θ ρ e ℓ
  | ρ, _, _, coupon k, g => by
    refine eq_of_heq ((liftTerm_cast A dim σ P Pi Θ mat' ρ (hin k) (hout k) (coupon (f k)) _ g
      (cast_heq _ _)).trans ?_)
    exact liftCompletion_heq A dim σ P Pi g ρ (hin k) (hout k) (hmat k)
  | _, _, _, id _, _ => rfl
  | _, _, _, read _, _ => rfl
  | ρ, _, _, comp e e', ℓ => by
    change resolve (Pi _ ℓ.1) (compNode A
        (liftTerm A dim σ P mat' Pi readers Θ ρ (mapSig f hin hout e') (labelsMap G readers f hin hout e' ℓ.2.2))
        (liftTerm A dim σ P mat' Pi readers Θ ρ (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ.2.1))) = _
    rw [liftTerm_mapSig f hin hout mat mat' hmat ρ e, liftTerm_mapSig f hin hout mat mat' hmat ρ e']
    rfl
  | ρ, _, _, tensor (v' := v') e e', ℓ => by
    change resolve (Pi _ ℓ.1) ((tensorNodeAt A _ _
        (liftTerm A dim σ P mat' Pi readers Θ (leftLift σ v' ρ) (mapSig f hin hout e)
          (labelsMap G readers f hin hout e ℓ.2.1))
        (liftTerm A dim σ P mat' Pi readers Θ ρ (mapSig f hin hout e') (labelsMap G readers f hin hout e' ℓ.2.2))
        ).submatrix _ _) = _
    rw [liftTerm_mapSig f hin hout mat mat' hmat (leftLift σ v' ρ) e, liftTerm_mapSig f hin hout mat mat' hmat ρ e']
    rfl

end Expr

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S S' : CouponSignature n} (laws : R.Laws) (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The values at the unit along a map of coupon types** agree at corresponding labels at every right lift, when the
matrix of every image coupon is that of the coupon. -/
theorem unitL_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K)
    (hmat : ∀ k, HEq (mat' (f k)) (mat k)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    T.unitL laws mat' A readers hreaders ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) =
      T.unitL laws mat A readers hreaders ρ e ℓ :=
  congrArg (atUnit (R.regAlgebra laws))
    (Expr.liftTerm_mapSig (R.regAlgebra laws) T.dim T.σ (T.passage laws) (fun t g => R.conjResolution (A t) g)
      (T.liftedReader readers hreaders) f hin hout mat mat' hmat ρ e ℓ)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)

/-- **An expression of the untyped signature of the route read in the signature with mirrors has its value** at every
right lift (Lemma 15.18 at the lifts): the coupons are kept with their words and matrices (`RecordDatum.embedIdx`). -/
theorem routeUnitL_toMirrors (ρ : Equiv.Perm R) {u v : List (Fin (2 * names.length))}
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E) :
    (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ ((C₀.datum f conj).toMirrors E)
        (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (C.datum f conj).Perms readers (C₀.datum f conj).embedIdx
          (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx E ℓ) =
      (routeLifted C f conj s).unitL laws (routeMat C₀ f conj) A readers hreaders ρ E ℓ :=
  (routeLifted C f conj s).unitL_mapSig laws A hreaders (C₀.datum f conj).embedIdx
    (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx (routeMat C₀ f conj) (routeMatM C₀ f conj)
    (C₀.datum f conj).signatureMat_embedIdx ρ E ℓ

end SymPlGH.Record.Direct
