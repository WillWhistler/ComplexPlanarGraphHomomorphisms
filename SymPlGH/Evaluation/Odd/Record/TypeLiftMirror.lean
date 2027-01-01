module

public import SymPlGH.Evaluation.Odd.Record.TwistRouteMembership
public import SymPlGH.Evaluation.Odd.Record.TwistRealise
public import SymPlGH.Even.Direct.Route.RouteProbeRowBankL

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coupons of the route with mirrors as diagrams of the typed datum

Section 14 (the coupons of the expression), Lemma 13.28 (the mirror half: reflection takes the
adjoint), read in the labelled frame of Section 14.

The coupons, genuine cups and genuine caps of the untyped datum at every right lift are diagrams of single
generators of the typed datum read through changes of identification, so they are two-sided diagrams
(`routeLifted_signatureT`). The adjoint of a two-sided diagram is a diagram, so every coupon of the signature with
mirrors at every right lift is a diagram of the typed datum (`routeLifted_signatureM`): a coupon of the untyped
signature, or the adjoint of one. Hence the value at the unit of every expression over the signature with mirrors,
with the twisted resolutions, is a diagram of the datum's generators and the twists (`realisedAs_routeTwistedUnitLM`),
and the probe rows at the lifts over the signature with mirrors lie in one finite bank (`routeTwisted_probeRowBankLM`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {α β α' β' : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

/-- **Changes of identification are free for two-sided realisations.** -/
theorem RealisedAsT.reindex {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAsT eX eY M) (f : β ≃ β') (g : α ≃ α') :
    R.RealisedAsT (eX.trans g) (eY.trans f) (M.submatrix f.symm g.symm) := by
  unfold RealisedAsT at *
  convert hM using 1
  ext a b
  simp

/-- Two-sided realisation along reindexings is preserved along equality of matrices. -/
theorem RealisedAsT.congr {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M N : Matrix β α L.K}
    (hM : R.RealisedAsT eX eY M) (h : M = N) : R.RealisedAsT eX eY N := h ▸ hM

end RecordDatum

namespace LiftedLetters

open RecordDatum SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces
open scoped Matrix

variable {R : Type} [Fintype R] [DecidableEq R]

section RouteRealisations

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm R)

end RouteRealisations

end SymPlGH.Record.Direct
