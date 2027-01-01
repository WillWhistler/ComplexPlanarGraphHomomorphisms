module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapAdjSrc
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCapsPlanar
public import SymPlGH.Evaluation.Odd.Record.CapsUseCompile
public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr
public import SymPlGH.Evaluation.Odd.Record.LegsX.FuseAdjoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# Adjoint expressions of the coupons and of the letter caps (Section 15)

Lemma 15.23 (in reflection the pivotal identification `cap_(a^v)(x,y) =
conjugate(cup_a(x,y))` in the dual bases is used), Lemma 15.16 (dualizing twice is the identity and
`cap_(b^v)` is `cup_b^*` by these pairings; the reader bends at the fused datum), Lemma 15.23.

Under the pivotal relation of the bends (`PivotalBends'`: the dual is an involution and the cap of the dual letter is
the adjoint of the cup) the adjoint of the cap of a letter `a`, `[a^v, a] → []`, is the cup of the dual letter
`a^v`, `[] → [a^v, a]` (`capAdjoint`, `value_capAdjoint`). With expressions of the adjoint values for a set of other
coupons this gives adjoint expressions of all of them and of the letter caps (`TermAdjoints.withCaps`, with the
sources of its labels `AdjSources.withCaps`).

At the fused datum with rotations of a grouping of a leg expansion, every coupon of the fused datum has its partner
coupon as an expression with the adjoint value (`Grouping.fusedAdjoint`), so under the pivotal relation the coupons of
the fused datum and the letter caps have adjoint expressions (`Grouping.fusedTermAdjoints`); the images of the
coupons under the leg expansion are coupons of the fused datum (`Grouping.fusedTermAdjoints_good_emb`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (datumCup datumCap datumCup_input datumCup_output)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The letter caps of the signature**: the coupons from `coupons + letters` on, the caps `[a^v, a] → []`. -/
def IsLetterCap (k : Fin R.signature.coupons) : Prop := R.coupons + R.letters ≤ k.val

/-- The letter of a letter cap. -/
def capLetterOf (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) : Fin R.letters :=
  ⟨k.val - R.coupons - R.letters, by have := k.2; simp only [signature] at this; unfold IsLetterCap at hk; omega⟩

/-- A letter cap is not an original coupon. -/
theorem not_lt_coupons_of_isLetterCap {k : Fin R.signature.coupons} (hk : R.IsLetterCap k) : ¬ k.val < R.coupons := by
  unfold IsLetterCap at hk
  omega

/-- A letter cap is not a cup. -/
theorem not_lt_cups_of_isLetterCap {k : Fin R.signature.coupons} (hk : R.IsLetterCap k) :
    ¬ k.val < R.coupons + R.letters := by
  unfold IsLetterCap at hk
  omega

/-- **The cap of every letter is a letter cap.** -/
theorem isLetterCap_datumCap (a : Fin R.letters) : R.IsLetterCap (datumCap R a) := by
  show R.coupons + R.letters ≤ R.coupons + R.letters + a.val
  omega

/-- A letter cap coupon has empty output. -/
theorem signature_output_capLetterOf (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) :
    ([] : List (Fin R.letters)) = R.signature.output k :=
  (signature_cap_output k (not_lt_coupons_of_isLetterCap hk) (not_lt_cups_of_isLetterCap hk)).symm

/-- With pivotal bends, the output of the cup of the dual of the letter of a cap coupon is the
    input of the coupon. -/
theorem signature_input_capLetterOf (hp : R.PivotalBends') (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) :
    R.signature.output (datumCup R (R.dual (R.capLetterOf k hk))) = R.signature.input k := by
  rw [datumCup_output, hp.1, signature_cap_input k (not_lt_coupons_of_isLetterCap hk) (not_lt_cups_of_isLetterCap hk)]
  rfl

/-- **The adjoint expression of a letter cap** (Lemmas 15.23 and 15.16): the cup of the dual letter, the cap
`[a^v, a] → []` read backwards as `[] → [a^v, a^vv] = [a^v, a]`. -/
def capAdjoint (hp : R.PivotalBends') (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) :
    Expr R.signature (R.signature.output k) (R.signature.input k) :=
  castExpr ((datumCup_input R _).trans (signature_output_capLetterOf k hk)) (signature_input_capLetterOf hp k hk)
    (Expr.coupon (datumCup R (R.dual (R.capLetterOf k hk))))

/-- **The cup of the dual letter has the adjoint value of the cap** (Lemma 15.16: `cap_(b^v) = cup_b^*`). -/
theorem value_capAdjoint (laws : R.Laws) (hp : R.PivotalBends') (k : Fin R.signature.coupons) (hk : R.IsLetterCap k) :
    Expr.value R.letterDim R.signatureMat (capAdjoint hp k hk) = R.adj (R.signatureMat k) := by
  apply eq_of_heq
  refine (Bend.value_castExpr_heq R.letterDim R.signatureMat _ _ _).trans ?_
  refine (heq_signatureMat_datumCup (R.dual (R.capLetterOf k hk))).trans ?_
  refine (heq_adj_cap (laws := laws) hp (R.capLetterOf k hk)).symm.trans ?_
  exact heq_adj_congr (congrArg (WordIdx R.letterDim) (signature_output_capLetterOf k hk))
    (congrArg (WordIdx R.letterDim) (signature_cap_input k (not_lt_coupons_of_isLetterCap hk)
      (not_lt_cups_of_isLetterCap hk)).symm)
    (R.signatureMat_heq_cap k (not_lt_coupons_of_isLetterCap hk) (not_lt_cups_of_isLetterCap hk)).symm

open Classical in
/-- The expressions with the adjoint values: those given on `good₀`, and the cups of the dual letters at the letter
caps. -/
def withCapsExpr (hp : R.PivotalBends') (good₀ : Fin R.signature.coupons → Prop)
    (V₀ : ∀ k, good₀ k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (k : Fin R.signature.coupons) (hk : good₀ k ∨ R.IsLetterCap k) :
    Expr R.signature (R.signature.output k) (R.signature.input k) :=
  if h : good₀ k then V₀ k h else capAdjoint hp k (hk.resolve_left h)

/-- The value of the cap expression of a letter cap is the adjoint of its signature matrix. -/
theorem value_withCapsExpr (laws : R.Laws) (hp : R.PivotalBends') (good₀ : Fin R.signature.coupons → Prop)
    (V₀ : ∀ k, good₀ k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (hV₀ : ∀ k hk, Expr.value R.letterDim R.signatureMat (V₀ k hk) = R.adj (R.signatureMat k))
    (k : Fin R.signature.coupons) (hk : good₀ k ∨ R.IsLetterCap k) :
    Expr.value R.letterDim R.signatureMat (withCapsExpr hp good₀ V₀ k hk) = R.adj (R.signatureMat k) := by
  unfold withCapsExpr
  split_ifs with h
  · exact hV₀ k h
  · exact value_capAdjoint laws hp k _

/-- **Adjoint expressions of the coupons of `good₀` and of the letter caps** (Section 15): the given expressions with
the adjoint values on `good₀`, the cups of the dual letters at the letter caps (`TermAdjoints.ofValue`). -/
def TermAdjoints.withCaps (laws : R.Laws) (hp : R.PivotalBends') (good₀ : Fin R.signature.coupons → Prop)
    (V₀ : ∀ k, good₀ k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (hV₀ : ∀ k hk, Expr.value R.letterDim R.signatureMat (V₀ k hk) = R.adj (R.signatureMat k)) :
    R.TermAdjoints laws :=
  TermAdjoints.ofValue (fun k => good₀ k ∨ R.IsLetterCap k) (withCapsExpr hp good₀ V₀)
    (value_withCapsExpr laws hp good₀ V₀ hV₀)

/-- A coupon is good for the adjoints with caps exactly when it was good or is a letter cap. -/
theorem TermAdjoints.withCaps_good (laws : R.Laws) (hp : R.PivotalBends') (good₀ : Fin R.signature.coupons → Prop)
    (V₀ : ∀ k, good₀ k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (hV₀ : ∀ k hk, Expr.value R.letterDim R.signatureMat (V₀ k hk) = R.adj (R.signatureMat k))
    (k : Fin R.signature.coupons) :
    (TermAdjoints.withCaps laws hp good₀ V₀ hV₀).good k ↔ good₀ k ∨ R.IsLetterCap k :=
  Iff.rfl

/-- **The sources of the labels of the adjoint expressions of `TermAdjoints.withCaps`** (`AdjSources.ofValue`). -/
def AdjSources.withCaps (laws : R.Laws) (hp : R.PivotalBends') (good₀ : Fin R.signature.coupons → Prop)
    (V₀ : ∀ k, good₀ k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (hV₀ : ∀ k hk, Expr.value R.letterDim R.signatureMat (V₀ k hk) = R.adj (R.signatureMat k))
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    AdjSources (TermAdjoints.withCaps laws hp good₀ V₀ hV₀) code hr :=
  AdjSources.ofValue (fun k => good₀ k ∨ R.IsLetterCap k) (withCapsExpr hp good₀ V₀)
    (value_withCapsExpr laws hp good₀ V₀ hV₀)

namespace Grouping

variable {X : R.LegExpansion} (G : Grouping X)

/-- **The adjoint expressions at the fused datum with rotations** (Lemmas 15.23 and 15.16): the partner coupon of every
coupon of the fused datum (`fusedAdjoint`), and the cup of the dual letter at every letter cap (the pivotal relation of
the bends). -/
def fusedTermAdjoints (hconj : ∀ z, R.conj (R.conj z) = z) (lawsF : (G.fused.bendDatum G.fused_dual_dual).Laws)
    (hpF : (G.fused.bendDatum G.fused_dual_dual).PivotalBends') :
    (G.fused.bendDatum G.fused_dual_dual).TermAdjoints lawsF :=
  TermAdjoints.withCaps lawsF hpF (fun k => k.val < G.fused.coupons) G.fusedAdjoint (G.value_fusedAdjoint hconj)

/-- **The sources of the labels of the adjoint expressions at the fused datum with rotations.** -/
def fusedAdjSources (hconj : ∀ z, R.conj (R.conj z) = z) (lawsF : (G.fused.bendDatum G.fused_dual_dual).Laws)
    (hpF : (G.fused.bendDatum G.fused_dual_dual).PivotalBends') {d : ℕ}
    (code : (G.fused.bendDatum G.fused_dual_dual).Perms ↪ Fin d)
    (hr : ∀ a, (G.fused.bendDatum G.fused_dual_dual).readerCount a ≤ d) :
    AdjSources (G.fusedTermAdjoints hconj lawsF hpF) code hr :=
  AdjSources.withCaps lawsF hpF (fun k => k.val < G.fused.coupons) G.fusedAdjoint (G.value_fusedAdjoint hconj) code hr

/-- **The images of the coupons under the leg expansion followed by the fusion have adjoint expressions**: they are
coupons of the fused datum (the first block of the expanded coupons). -/
theorem fusedTermAdjoints_good_emb (hconj : ∀ z, R.conj (R.conj z) = z)
    (lawsF : (G.fused.bendDatum G.fused_dual_dual).Laws) (hpF : (G.fused.bendDatum G.fused_dual_dual).PivotalBends')
    (k : Fin R.signature.coupons) : (G.fusedTermAdjoints hconj lawsF hpF).good (G.fusedSig.emb k) :=
  (TermAdjoints.withCaps_good lawsF hpF _ _ _ _).mpr (Or.inl (expandAdj_lt X k))

/-- **The letter caps of the fused datum with rotations have adjoint expressions.** -/
theorem fusedTermAdjoints_good_cap (hconj : ∀ z, R.conj (R.conj z) = z)
    (lawsF : (G.fused.bendDatum G.fused_dual_dual).Laws) (hpF : (G.fused.bendDatum G.fused_dual_dual).PivotalBends')
    {k : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons}
    (hk : (G.fused.bendDatum G.fused_dual_dual).IsLetterCap k) : (G.fusedTermAdjoints hconj lawsF hpF).good k :=
  (TermAdjoints.withCaps_good lawsF hpF _ _ _ _).mpr (Or.inr hk)

end Grouping

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
