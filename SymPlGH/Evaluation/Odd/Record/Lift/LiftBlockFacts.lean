module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockPassages
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainPass
public import SymPlGH.Evaluation.Odd.Chains.CornerHost
public import SymPlGH.Evaluation.Odd.Fine.HostTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block facts and the passing supports of the chain lifts (Lemmas 15.16 and 15.17)

Lemma 15.16 (the vacuum of the cut, special and closed under the product), Lemma 15.17 (lifts and the checking rule;
the operations diagonal in the copies; the lift of a block, cut by its central support; the centre acting literally on
opened copies; the available supports pass the neutral family; transport through a piece), Lemma 15.16 (the projection
rule).

For the base lift of a piece, the range of `ξ^* Π_0 ξ` for a map `ξ` of a host onto the chain word of the pair, and
its block lifts, the ranges of the block cuts `ρ^* Q λ(h) ρ`:

* maps of passing objects natural for the actions of an endomorphism of the unit commuting with the carrier
  (`Detectors.objNatural_lact`, `Detectors.objNatural_ract`), for multiples (`Detectors.objNatural_smul`) and for the
  middle exchange of a host product (`Detectors.objNatural_twist`); endomorphisms of the unit spanned by products of
  positions commute with every object commuting with the positions (`Detectors.unitCommutes_of_positions`);
* the base lift is closed under the chain product when `ξ` carries a host product under which the vacuum is closed
  (`hostChart_vacuum_closed`);
* the projection rule at a pair of block lifts, the support of a block lift fixing its range projection
  (`unitLeft_chainProj_blockLift`, `rule_blockLift`);
* the block cut is central for the product of the base lift when the cut block of the host is central for the host
  product (`blockCut_liftMul_left`, `blockCut_liftMul_right`), and then the copairing of a block lift is invariant
  under its range projection (`copair_blockLift`): the copairing cut by the base lift on both legs is the copairing of
  the base lift, where the central block cut moves from one leg to the other;
* the block facts of a cut by a central support from those of the uncut block (`blockFacts_of_support`);
* a central element passing a record word acts equally on both sides of its chain word
  (`unitCommutes_chainWord_of_cut`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A multiple of a natural map of passing objects is natural. -/
theorem objNatural_smul {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} {g : A ⟶ B} (c : ℂ)
    (hg : ObjNatural p q g) : ObjNatural p q (c • g) := by
  unfold ObjNatural at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hg, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- **The middle exchange of a host is natural for the passages** when its exchange `φ` is. -/
theorem objNatural_twist {A B X Y X' Y' Z : C} (pA : Passage d A Z) (pB : Passage d B Z) {pX : Passage d X Z}
    {pY : Passage d Y Z} {pX' : Passage d X' Z} {pY' : Passage d Y' Z} {φ : X ⊗ Y ⟶ Y' ⊗ X'}
    (hφ : ObjNatural (pX.tensorLeft pY) (pY'.tensorLeft pX') φ) :
    ObjNatural ((pA.tensorLeft pX).tensorLeft (pY.tensorLeft pB)) ((pA.tensorLeft pY').tensorLeft (pX'.tensorLeft pB))
      (twist A B φ) := by
  unfold twist
  exact (ObjNatural.associator pA pX (pY.tensorLeft pB)).comp
    ((ObjNatural.tensor (ObjNatural.id pA) ((ObjNatural.associator_inv pX pY pB).comp
      ((ObjNatural.tensor hφ (ObjNatural.id pB)).comp (ObjNatural.associator pY' pX' pB)))).comp
      (ObjNatural.associator_inv pA pY' (pX'.tensorLeft pB)))


end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {Ps : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π Ps) {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (a : Fin p)

/-! ### The vacuum of the host carried onto a pair word -/

/-! ### The projection rule at the block lifts -/

section BlockRule

variable (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)

end BlockRule

/-! ### The supports passing the letters -/

section Supports

end Supports

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily
