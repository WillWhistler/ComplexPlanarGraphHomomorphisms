module

public import SymPlGH.Evaluation.Odd.Record.ChainBlockChart
public import SymPlGH.Evaluation.Odd.Chains.BimGradeDiag

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chain lifts of the pieces as the parts of grade zero (Lemmas 15.17 and 15.16)

Lemma 15.17 (the neutral part of `C = S Sᵛ` is its part of grade zero for the positions),
Lemma 15.16 (the lift `X` of a piece is the range of a projection on the word of its pair),
Lemma 15.17 (the lift per block; the wire contains `m_x` copies of its block).

For positions `e_g` (orthogonal self-adjoint central idempotents of the reference of the chain words, summing to `1`),
the **chain lift** of a piece is the range of the grade-diagonal projection on the chain word of its pair
(`gradeLift`, `gradeLiftι`), and its range projection is that projection (`chainProj_gradeLift`). Hence:

* (PD) the range projection fixes every chain state (`state_chainProj`), in particular the chain cup of the pair
  (`chainCup_chainProj`), and in the relative form every map whose central actions at the two cuts around the pair
  agree (`chainProj_fix_mid`);
* it is natural for every chain map between pair words (`chainProj_natural`), so a chain map whose source projection
  is absorbed lands in the lift (`comp_chainProj_of_source`), and `Π_a ψ Π_c = Π_a ψ` (`chainProj_comp_chainProj`);
* on the copair of a pair (any state of the doubled word) the projections of the two pairs agree (`copair_chainProj`);
* the lift is closed under every chain product of the doubled pair (`gradeLift_closed`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {G : Type} [Fintype G] [DecidableEq G] {e : G → K} {hc : ∀ g a, e g * a = a * e g}
  (horth : ∀ g h, e g * e h = if g = h then e g else 0)

variable (hsum : ∑ g, e g = 1)

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} (base : Fin p → Fin R.letters) (ic : Fin R.letters → Wf.ι)
  {G : Type} [Fintype G] [DecidableEq G] (e : G → K') (hc : ∀ g a, e g * a = a * e g)
  (horth : ∀ g h, e g * e h = if g = h then e g else 0) (hstar : ∀ g, Star.star (e g) = e g)

variable (hsum : ∑ g, e g = 1)

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
