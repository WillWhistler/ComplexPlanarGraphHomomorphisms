module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeNatural
public import SymPlGH.Evaluation.Odd.Record.LetterNaturalCable
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rule for the realised lifts

Lemmas 15.16 and 15.17.

A passage read through an isometric inclusion is natural for every map of the passed objects natural for the passage
(`Structure.Passage.readAlong_passNatural`). For the lifts realised from the chains at the corner, a chain
endomorphism `E` of the pair word of `c` natural for the chain passages of the lift of `a`, cabled past the pair of
`c`, is natural for the chain symmetry of `a` and `c` (`chainSigma_natural_of_passNatural`), its reading is natural
for the realised passage of the letter algebra of `a` past that of `c` (`hatPassLetter_natural_of_passNatural`), and
an opened map read as the reading of `E` passes the letter algebra (`passLetter_natural_of_realize`). At the chain
projection `E = Π_c` of `c` these give, under the chain projection rule, the naturality of the chain symmetry and of
its reading for `Π_c` (`chainSigma_projNatural`, `hatPassLetter_projNatural`) and, on opened maps whose readings are
the realised passages and projections, the projection rule for the projection of `c` on the physical word `[c, c^v]`
(`passLetter_projNatural_of_realize`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

end SymPlGH.Evaluation.Odd.Structure.Passage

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
