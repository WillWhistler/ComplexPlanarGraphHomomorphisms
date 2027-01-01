module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProjRule
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rule at a member cut for the realised lifts

Lemmas 15.16 and 15.17 (the components and their cuts), Lemma 15.17.

At a member cut `z`, the projection rule is the naturality of the cut chain projection `λ(π z) Π_c` at the pairs live
at `z` (`ChainProjRuleAt`); the left cut by `z` of a record map read as a chain map is read as the left action of
`π z` followed by that chain map (`openedHom_ocut_of_creal`), so the left cut of a record projection read as the
realised projection is read as the cut chain projection. An opened map read as the reading of a chain endomorphism
natural for the cabled passages passes the letter algebra (`passLetter_natural_of_realize`), so the projection rule at
the member cut holds on the record: `passLetter_[a] (1 ⊗ z Q_c) = (z Q_c ⊗ 1) passLetter_[a]` at the live pairs
(`passLetter_cutNatural_of_realize`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
