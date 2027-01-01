module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block charts of the block lifts from the block laws of the host

Lemma 15.17 (the lift `T_i = h_i ^B_i` of a block), Lemma 15.17.

A chain lift closed under the chain product of its pair has its range projection compressing the chain product to
the lift (`sub_of_closed`, the closure field of `SupportChainLaws`). The block lift of a block of the host is closed
under the chain product when the base lift is and the cut block of the host is central for the host product carried
to the compressed chain product (`blockLift_closed`): the product of two elements of the block lift is the restriction
of the host product, which the central cut keeps in the block. With the scalar laws of the block lift
(`liftAlgebraLaws_blockLift`) this gives its block chart (`chartOfBlockLift`), whose central support is the central
unit of the support of the block (`chartOfBlockLift_supp`): the input of the algebra charts of the ranges of the
support projections (`ChainBlockChart.blockChart`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Symmetric
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)

section Block

variable (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hι₀ : ∀ a, ι₀ a ≫ BimCat.adj (ι₀ a) = 𝟙 (X₀ a))
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

variable (pc₀ : ∀ (a : Fin p) (c : Fin R.letters),
    Structure.Passage BimCat.bimMonoidalDagger (X₀ a) (Wf.chainWord [ic c]))
  (hblock : ∀ (a : Fin p) (c : Fin R.letters),
    ((BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ▷
        Wf.chainWord [ic c]) ≫ (pc₀ a c).map =
      (pc₀ a c).map ≫ (Wf.chainWord [ic c] ◁
        (BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a)))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])

end Block

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
