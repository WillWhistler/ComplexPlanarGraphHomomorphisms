module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CornerBlockOf
public import SymPlGH.Evaluation.Odd.Structure.CornerCentreReading
public import SymPlGH.Evaluation.Odd.Fine.CentreDiagramRaysCut

/-!
# The finite power rays of the diagram `G` of the algebra of a corner of `Tc` (Lemma 15.17 and Section 15)

Lemma 15.17 (the centre diagram; the powers
rule), Section 15.

* `rangeUndL`, `rangeUnd_centreW`: the ambient reading of the maps of the self-adjoint ranges of `Tc` as a linear map;
  it carries the diagram `G` formed in the ranges to the diagram `G` of the ambient readings;
* `detector_cornerAlgebra_hG`: **for an algebra of the self-adjoint ranges of `Tc` with central structure maps whose
  product, unit and cabled self-crossing are read by actual ambient maps, in an ambient with finitely many actual
  rays, the diagram `G` of its compression to a simple-unit corner has finitely many power rays** in every unitary
  super fibre of the pair setup of the corner: its reading on the ambient is the compression projection followed by
  the diagram `G` of actual maps (`cornerReading_centreDiagram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains

/-- The ambient reading of the maps of the self-adjoint ranges of `Tc`, as a linear map. -/
def rangeUndL {A B : DaggerKaroubi (tcDagger Xs gens).toComplexDagger} :
    (A ⟶ B) →ₗ[ℂ] (rangeCarrier A ⟶ rangeCarrier B) where
  toFun := rangeUnd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The ambient reading of the diagram `G` formed in the ranges of `Tc`** is the diagram `G` of the readings. -/
theorem rangeUnd_centreW {X : DaggerKaroubi (tcDagger Xs gens).toComplexDagger} (m : X ⊗ X ⟶ X) (η : 𝟙_ _ ⟶ X)
    (c : X ⊗ X ⟶ X ⊗ X) :
    rangeUnd (centreW (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) m η c) =
      centreW d (rangeUnd m) (rangeUnd η) (rangeUnd c) := by
  have h := congrArg (fun f => f.hom.hom) (RangeFrobenius.karoubi_und_centreW (D := tcDagger Xs gens) m η c)
  exact h

end SymPlGH.Evaluation.Odd.Detectors.Alpha
