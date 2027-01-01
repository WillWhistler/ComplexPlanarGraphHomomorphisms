module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostFaithful
public import SymPlGH.Evaluation.Odd.Fine.CutCrossings
public import SymPlGH.Evaluation.Odd.Fine.HostCableLaws

/-!
# The passages of the twisted host of the vacua through the letters (Lemmas 15.17 and 15.16)

Section 15 (the passages of the lifts are natural for the products, units and passages of
both strands, and each strand passes its unit and its product through every letter), Lemmas 15.17 and 15.16 (the
twisted vacuum and its passages, the cable of the strands).

For two braided strands with the twist of their host (`Chains.BraidedStrands`) the passage of the host through an object
`T` is the cable of the two strand passages (`hostDetector`). When each strand passes its product and its unit through
`T` and the twist passes `T`, the host passes its product and its unit through `T`
(`BraidedStrands.hostMul_mulFlip_of`, `BraidedStrands.hostUnit_unitFlip_of`); the passages of the host through any two
objects satisfy the braid relation (`BraidedStrands.hostDetector_natural_pass`). For the two vacua of the lifts with the
native twist this holds at every letter of the alphabet, in particular at the wire letters `W`, `Wᵛ`:
`liftVacuaNative_mulFlip`, `liftVacuaNative_unitFlip`, `liftVacuaNative_braid`. These are the product, unit and braid
laws of the passages of the host through the wire letters, read on the realized words of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace BraidedStrands

variable {A : Bool → FrobeniusAlgebra d} {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj}
  (B : BraidedStrands A τ)

/-- **The host passes its product through an object** through which both strands pass their products and the twist
passes: the product of the host is the twist followed by the two strand products (as `hostMul_mulFlip`, at an
arbitrary object). -/
theorem hostMul_mulFlip_of (T : C) (ft : (B.X true).MulFlip (A true).mul T)
    (ff : (B.X false).MulFlip (A false).mul T)
    (fτ : DetectorPassage.Flips (DetectorPassage.cable (B.X false) (B.X true))
      (DetectorPassage.cable (B.X true) (B.X false)) τ T) :
    B.hostDetector.MulFlip B.host.mul T := by
  have htw : DetectorPassage.Flips (DetectorPassage.cable (DetectorPassage.cable (B.X true) (B.X false))
        (DetectorPassage.cable (B.X true) (B.X false)))
      (DetectorPassage.cable (DetectorPassage.cable (B.X true) (B.X true))
        (DetectorPassage.cable (B.X false) (B.X false)))
      (SymPlGH.Evaluation.Odd.Fine.twist (A true).obj (A false).obj τ) T := by
    unfold SymPlGH.Evaluation.Odd.Fine.twist
    exact (DetectorPassage.Flips.associator_hom _ _ _ _).comp
      (((DetectorPassage.Flips.id _ _).cable ((DetectorPassage.Flips.associator_inv _ _ _ _).comp
        ((fτ.cable (DetectorPassage.Flips.id _ _)).comp
          (DetectorPassage.Flips.associator_hom _ _ _ _)))).comp
        (DetectorPassage.Flips.associator_inv _ _ _ _))
  have hR : DetectorPassage.Flips (DetectorPassage.cable (B.X true) (B.X true)) (B.X true) (A true).mul T := ft
  have hL : DetectorPassage.Flips (DetectorPassage.cable (B.X false) (B.X false)) (B.X false) (A false).mul T := ff
  exact htw.comp (DetectorPassage.Flips.cable hR hL)

/-- **The host passes its unit literally through an object** through which both strands pass their units. -/
theorem hostUnit_unitFlip_of (T : C) (ft : (B.X true).UnitFlip (A true).unit T)
    (ff : (B.X false).UnitFlip (A false).unit T) : B.hostDetector.UnitFlip B.host.unit T :=
  DetectorPassage.UnitFlip.cable ft ff

/-- **The braid relation of the passages of the host**: the passage of the host through any object is natural for
its passage through any other object. -/
theorem hostDetector_natural_pass (T : C) : B.hostDetector.Natural (B.hostDetector.pass T) :=
  B.hostDetector_natural fun p => B.strand_natural_cablePass p T

end BraidedStrands

end SymPlGH.Evaluation.Odd.Chains

/-! ### The host of the vacua of the lifts -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The twisted host of the vacua passes its product through every letter** (Lemma 15.17): each vacuum
algebra passes its product through the letter (`LiftVacuum.flipMul`) and the native twist passes every object by the
braid relations of the strands. -/
theorem liftVacuaNative_mulFlip (l : Bool ⊕ (Pk ⊕ Bool)) :
    (liftVacuaNative real ru X hru fix hut law V symm).hostDetector.MulFlip
      (liftVacuaNative real ru X hru fix hut law V symm).host.mul (FreeMonoidalCategory.of l) :=
  BraidedStrands.hostMul_mulFlip_of _ _ ((V true).flipMul real ru hru fix hut law l)
    ((V false).flipMul real ru hru fix hut law l)
    ((liftVacPassages real ru X hru fix hut law V).nativeTwist_flips
      (fun p p' T => liftStrand_braid real ru X hru fix hut law p p' T) _)

/-- **The twisted host of the vacua passes its unit literally through every letter** (Section 15). -/
theorem liftVacuaNative_unitFlip (l : Bool ⊕ (Pk ⊕ Bool)) :
    (liftVacuaNative real ru X hru fix hut law V symm).hostDetector.UnitFlip
      (liftVacuaNative real ru X hru fix hut law V symm).host.unit (FreeMonoidalCategory.of l) :=
  BraidedStrands.hostUnit_unitFlip_of _ _ ((V true).flipUnit real ru hru fix hut law l)
    ((V false).flipUnit real ru hru fix hut law l)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
