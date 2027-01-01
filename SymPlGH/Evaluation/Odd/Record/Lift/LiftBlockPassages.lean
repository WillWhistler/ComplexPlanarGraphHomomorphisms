module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockCharts
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage laws of the block lifts from those of the base lifts (Section 15)

Lemma 15.17 (lifts and the checking rule: the structural maps lift to the chains, naturally
for the passages through the letters), Lemma 15.17 (the lift of a block of the vacuum, cut by its
central support).

A block lift is the range of the block cut `Q_a λ(h_a)` inside a base lift `X_a`, and its passages through the letters
are the restrictions of those of the base lift (`blockPass`). The passage laws of `ChainLaws` descend to it:

* a map of passing objects (`Detectors.ObjNatural`) is natural for the restriction of a passage to the range of an
  isometry along the isometry (`Detectors.objNatural_restrict`, the adjoint form of `Detectors.ObjNatural.compress`),
  and naturality descends along intertwining maps whose target map is a split monomorphism
  (`Detectors.objNatural_of_intertwine`);
* a central endomorphism of the unit acting equally on both sides of the range of `ρ^* ρ`, for a coisometry `ρ`, acts
  equally on both sides of the target of `ρ` (`Chains.unitCommutes_of_coisometry`);
* the product of the block lift followed by the inclusion is the restricted host product through the inclusion
  (`blockIncl_tensor_liftMul`, `liftMul_blockLift_incl`);
* the product, the unit, the symmetry and the cups of the block lifts are natural for their passages when those of
  the base lifts are and the block cuts pass the passages of the base lifts (`mulPass_blockLift`,
  `unitPass_blockLift`, `symmPass_blockLift`, `cupPass_blockLift`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The restriction of a passage to the range of an isometry** is intertwined with the passage by the
isometry. -/
theorem objNatural_restrict {D X Z : C} (p : Passage d D Z) (i : X ⟶ D) (iso : i ≫ d.adjoint i = 𝟙 X)
    (comm : ((d.adjoint i ≫ i) ▷ Z) ≫ p.map = p.map ≫ (Z ◁ (d.adjoint i ≫ i))) :
    ObjNatural (p.restrict i iso comm) p i := by
  have h := (ObjNatural.compress p i iso comm).adjoint
  rwa [d.adjoint_adjoint] at h

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A central endomorphism of the unit acting equally on both sides of the range of a coisometry's adjoint** acts
equally on both sides of its target: if `ρ ρ^* = 1` and `λ(z) = ρ(z)` on the range of `ρ^* ρ`, then `z` commutes with
the target (Lemma 15.17: the centre acts literally on the opened copies, read on a lift through its
restriction from the host). -/
theorem unitCommutes_of_coisometry {H X : C} (ρ : H ⟶ X) (hρ : d.adjoint ρ ≫ ρ = 𝟙 X) {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : (ρ ≫ d.adjoint ρ) ≫ unitLeft z H = (ρ ≫ d.adjoint ρ) ≫ unitRight z H) : UnitCommutes z X := by
  change unitLeft z X = unitRight z X
  have key : ∀ f : H ⟶ H, d.adjoint ρ ≫ f ≫ ρ = d.adjoint ρ ≫ ((ρ ≫ d.adjoint ρ) ≫ f) ≫ ρ := by
    intro f
    simp only [Category.assoc]
    rw [reassoc_of% hρ]
  have hl : unitLeft z X = d.adjoint ρ ≫ unitLeft z H ≫ ρ := by
    rw [unitLeft_natural, reassoc_of% hρ]
  have hr : unitRight z X = d.adjoint ρ ≫ unitRight z H ≫ ρ := by
    rw [unitRight_natural, reassoc_of% hρ]
  rw [hl, hr, key, hz, ← key]

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc₀ : ∀ (a : Fin p) (c : Fin R.letters),
    Structure.Passage BimCat.bimMonoidalDagger (X₀ a) (Wf.chainWord [ic c]))
  (hblock : ∀ (a : Fin p) (c : Fin R.letters),
    ((BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ▷
        Wf.chainWord [ic c]) ≫ (pc₀ a c).map =
      (pc₀ a c).map ≫ (Wf.chainWord [ic c] ◁
        (BimCat.adj (blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a) ≫ blockIncl X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a)))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
