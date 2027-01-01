module

public import SymPlGH.Evaluation.Odd.Record.TermAdjoint
public import SymPlGH.Evaluation.Odd.Record.LegsX.Record
public import SymPlGH.Evaluation.Odd.Record.CapsUseCompile
/-!
# Adjoint expressions of the coupons after the expansion of the legs (Lemmas 15.17 and 15.23)

Lemma 15.23 (the norms and kernels are tensor-tree calculations of a term with its mirror),
Lemma 15.17 (the expansions compose isometries and their adjoints into the coupons),
Lemmas 15.18 and 15.23.

An expression has adjoint expressions of its coupons (`TermAdjoints.Good`) when every coupon in it has one. Casts of the
words, identities and readers carry no coupon, so:

* `TermAdjoints.good_castExpr`, `TermAdjoints.good_readAll`: a cast and the readers on every letter keep the property;
* `TermAdjoints.good_of_capsUse`: a cap system whose caps satisfy a prescription contained in the coupons with adjoint
  expressions has the property;
* `LegsX.good_expandT`: **the expansion of the legs of any expression has the property** when the images of the coupons
  have adjoint expressions, the expansion replacing each coupon by its image and each reader layer by a reader layer;
* `LegsX.good_expandedRecord`, `ReadRecordCompilationProgram.good_expandTo`: the same for the record expressions of a
  compilation expanded into another datum;
* `ReadRecordCompilationProgram.good_of_expandedCaps`: **a compilation whose expressions are the readers on every
  letter of an expanded tree state followed by a cap system of caps of a prescription `Q`** has the property when the
  images of the coupons and the caps of `Q` have adjoint expressions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (A : R.TermAdjoints laws)

/-- **A cast of the words keeps the adjoint expressions of the coupons.** -/
theorem TermAdjoints.good_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (e : Expr R.signature u v) : A.Good (castExpr hu hv e) ↔ A.Good e := by
  subst hu hv
  exact Iff.rfl

/-- **A reader at one position keeps the adjoint expressions of the coupons.** -/
theorem TermAdjoints.good_readStep {w : List (Fin R.letters)} (q : ℕ) (t : Expr R.signature [] w) :
    A.Good (readStep q t) ↔ A.Good t := by
  by_cases hq : q < w.length
  · rw [readStep_of_lt q t hq, A.good_castExpr]
    show A.Good (castExpr rfl _ t) ∧ ((True ∧ True) ∧ True) ↔ A.Good t
    rw [A.good_castExpr]
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨trivial, trivial⟩, trivial⟩⟩
  · rw [readStep_of_not_lt q t hq]

/-- Reading a list of slots keeps an expression good exactly when the expression is good. -/
theorem TermAdjoints.good_readList {w : List (Fin R.letters)} :
    ∀ (qs : List ℕ) (t : Expr R.signature [] w), A.Good (readList qs t) ↔ A.Good t
  | [], _ => Iff.rfl
  | q :: qs, t => (TermAdjoints.good_readList qs (readStep q t)).trans (A.good_readStep q t)

/-- **The readers on every letter keep the adjoint expressions of the coupons.** -/
theorem TermAdjoints.good_readAll {w : List (Fin R.letters)} (t : Expr R.signature [] w) :
    A.Good (readAll t) ↔ A.Good t :=
  A.good_readList _ t

/-- **A cap system of caps of a prescription has adjoint expressions of its coupons** when every cap of the
prescription has one. -/
theorem TermAdjoints.good_of_capsUse {Q : Fin R.signature.coupons → Prop} (hQ : ∀ k, Q k → A.good k)
    {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : R.CapsUse Q c) : A.Good c := by
  induction hc with
  | done => trivial
  | @cap l r k hk rest hkQ _ ih =>
    refine ⟨⟨⟨trivial, ?_⟩, trivial⟩, ih⟩
    have e : ∀ (W : List (Fin R.letters)) (h : R.signature.output k = W),
        A.Good (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) W) := by
      intro W h
      subst h
      exact hQ k hkQ
    exact e [] hk

end RecordDatum

namespace LegsX

open Legs (readHead)

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws' : R'.Laws} (A : R'.TermAdjoints laws')

/-- A reader on the first letter of a middle word carries no coupon. -/
theorem good_readHead (l : List (Fin R'.letters)) :
    ∀ (W r : List (Fin R'.letters)), A.Good (readHead (S' := R'.signature) l W r)
  | [], _ => trivial
  | _ :: _, _ => (A.good_castExpr _ _ _).mpr ⟨⟨trivial, trivial⟩, trivial⟩

/-- The expanded reader layer carries no coupon. -/
theorem good_readLayerE {word : Fin R.letters → List (Fin R'.letters)} (l : List (Fin R.letters)) (a : Fin R.letters)
    (r : List (Fin R.letters)) : A.Good (readLayerE (S' := R'.signature) (word := word) l a r) :=
  (A.good_castExpr _ _ _).mpr (good_readHead A _ _ _)

/-- **The expansion of the legs keeps the adjoint expressions of the coupons** (Lemmas 15.17 and 15.23): when the image
of every coupon has an adjoint expression, so does the expansion of every expression. -/
theorem good_expandT {word : Fin R.letters → List (Fin R'.letters)} (B : ExpandSig R.signature R'.signature word)
    (hA : ∀ k, A.good (B.emb k)) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), A.Good (expandT B e)
  | _, _, .coupon k => (A.good_castExpr _ _ _).mpr (hA k)
  | _, _, .id _ => trivial
  | _, _, .read _ => trivial
  | _, _, .comp f g => by
    simp only [expandT]
    split
    · exact ⟨good_expandT B hA f, (A.good_castExpr _ _ _).mpr (good_readLayerE A _ _ _)⟩
    · exact ⟨good_expandT B hA f, good_expandT B hA g⟩
  | _, _, .tensor f g => (A.good_castExpr _ _ _).mpr ⟨good_expandT B hA f, good_expandT B hA g⟩

/-- **The readers on every letter of an expanded tree state followed by a cap system of caps of `Q`** have adjoint
expressions of their coupons when the images of the coupons and the caps of `Q` have them. -/
theorem good_readAll_expandT_comp (M : R.LegMapTo R') (hA : ∀ k, A.good (M.sig.emb k))
    {Q : Fin R'.signature.coupons → Prop} (hQ : ∀ k, Q k → A.good k) {w : List (Fin R.letters)}
    (t : Expr R.signature [] w) (c : Expr R'.signature (flatWord M.word w) []) (hc : R'.CapsUse Q c) :
    A.Good (Expr.comp (readAll (expandT M.sig t)) c) :=
  ⟨(A.good_readAll _).mpr (good_expandT A M.sig hA t), A.good_of_capsUse hQ hc⟩

end LegsX

open SymPlGH.TwoSorted

variable {q : ℕ} {P₀ : Presentation q q} {Rp : ResiduePalette P₀} {D : FramedProductData P₀ Rp} {period : ℕ}
  {L : ExactFieldPresentation} {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R R' : RecordDatum L} {root : L.K}
  {laws' : R'.Laws}

/-- **A compilation into `R'` whose expressions are the readers on every letter of an expanded tree state followed by a
cap system of caps of `Q`** (Lemmas 15.17 and 15.18) has adjoint expressions of its coupons in every expression
when the images of the coupons of `R` and the caps of `Q` have them. -/
theorem ReadRecordCompilationProgram.good_of_expandedCaps
    (C' : ReadRecordCompilationProgram (period := period) ι R' root) (M : R.LegMapTo R') (A : R'.TermAdjoints laws')
    (hA : ∀ k, A.good (M.sig.emb k)) {Q : Fin R'.signature.coupons → Prop} (hQ : ∀ k, Q k → A.good k)
    (hshape : ∀ x, ∃ (w : List (Fin R.letters)) (t : Expr R.signature [] w)
      (c : Expr R'.signature (LegsX.flatWord M.word w) []),
      C'.expr x = Expr.comp (readAll (LegsX.expandT M.sig t)) c ∧ R'.CapsUse Q c) (x) :
    A.Good (C'.expr x) := by
  obtain ⟨w, t, c, he, hc⟩ := hshape x
  rw [he]
  exact LegsX.good_readAll_expandT_comp A M hA hQ t c hc

end SymPlGH.Evaluation.Odd.Record
