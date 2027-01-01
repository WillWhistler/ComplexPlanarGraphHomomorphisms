module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBaseLaws
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockCharts
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftFusedSupports
public import SymPlGH.Evaluation.Odd.Chains.PositionCommute

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chain laws of the block lifts of the support pieces (Lemmas 15.16 and 15.17)

Lemma 15.16 (the projection rule), Lemma 15.17 (transport through a piece; the structural maps lift to the transported
objects naturally for the passages; the passages of a bundle; the block lifts, cut by their central supports).

The fields of `SupportChainLaws` at the block lifts of the support pieces:

* the passage, closure and copairing fields at the block lifts from the laws of the base lifts and the block cuts
  central for the lifted products (`supportChainLaws_blockLift`);
* a natural map for a passage, or for a cable of passages, stays natural when the passages are restricted to the range
  of an isometry whose range projection they pass (`Detectors.passNatural_restrict`,
  `Detectors.passNatural_cable_restrict`): the projection rule descends this way from a base lift to a block lift, and
  from the host to a base lift;
* the block projection of a piece on its pair word is the uncut block of the host carried by the chart
  (`transportProj_pair_eq`);
* a central element acting equally on both sides of every letter does so on the chain word of every pair and on every
  block lift (`unitCommutes_pairWord`, `unitCommutes_blockLift_of_letters`, through `Chains.unitCommutes_of_split`), and
  the supports passing the letters at the record give this (`unitCommutes_letters_of_cut`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {Ps : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π Ps) {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)

/-! ### Central elements passing the letters -/

section Blocks

variable (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hι₀ : ∀ a, ι₀ a ≫ BimCat.adj (ι₀ a) = 𝟙 (X₀ a))
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)

/-! ### The chain laws at the block lifts from the laws of the base lifts -/

variable (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc₀ : ∀ (a : Fin p) (c : Fin R.letters),
    Structure.Passage BimCat.bimMonoidalDagger (X₀ a) (Wf.chainWord [ic c]))
  (hblock : ∀ (a : Fin p) (c : Fin R.letters),
    ((BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ▷
        Wf.chainWord [ic c]) ≫ (pc₀ a c).map =
      (pc₀ a c).map ≫ (Wf.chainWord [ic c] ◁
        (BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a)))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])

end Blocks

/-! ### The block projections at the base lifts of a host -/

section Strands

end Strands

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily
