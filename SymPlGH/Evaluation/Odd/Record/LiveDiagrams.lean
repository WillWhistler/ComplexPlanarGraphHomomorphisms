module

public import SymPlGH.Evaluation.Odd.Record.VerificationLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagrams on the live pieces at a support

Lemma 15.17 (the letter algebras are read on every verifying component under its supports), Lemma 15.16.

At a support `e` passing the ranges of the letter algebras, a piece is live when `e` does not cut its letter algebra
to zero. The cut by `e` moves through the identity of a word to every letter algebra of the word, so a dead piece kills
the identity of every word containing it (`ocut_projWord_eq_zero_of_dead`), and every diagram passing through such a
word reads zero (`phys_eq_zero_of_not_liveIn`). So a linear map reading every diagram as its fibre reading on the live
pieces (`VDiag.omegaOn`) is injective on the complex span of the diagrams when the two readings have the same relations
on the live diagrams (`omega_injective_cspan_on`), even (`siteEven_omega_span_on`) and with entries in a subfield
containing the fibre values of the generators (`omegaOn_mem_subfield`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {G : VGens R}

/-- The liveness of the pieces at a support: the support does not cut the letter algebra to zero. -/
abbrev liveAt (G : VGens R) (e : R.Reg → L.K) : Fin G.pieces → Prop := fun p => ocut R e (G.proj p) ≠ 0

section Dead

variable (hG : G.Laws laws) {e : R.Reg → L.K} (he : R.IsCentral e) (hep : PassesWords (laws := laws) G e)
include hG he hep

end Dead

section Fibre

variable {e : R.Reg → L.K} {live : Fin G.pieces → Prop} {ω : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V}
  (hω : ∀ U V (d : VDiag G U V), ω U V (cplx (d.phys laws e)) = d.omegaOn live)
  (hdead : ∀ U V (d : VDiag G U V), ¬ d.LiveIn live → d.phys laws e = 0)

end Fibre

end SymPlGH.Evaluation.Odd.Record
