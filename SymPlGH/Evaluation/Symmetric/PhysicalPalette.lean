module

public import SymPlGH.Evaluation.Symmetric.PaletteGenerator
public import SymPlGH.Evaluation.Frames.SectorCurl
public import SymPlGH.Evaluation.Frames.KinLine
public import SymPlGH.Evaluation.Frames.KinRegular
public import SymPlGH.Evaluation.Symmetric.CodeOpenedFinite
public import SymPlGH.Evaluation.Ordinary.StructuralCurl
public import SymPlGH.Evaluation.Structural.AtomVacuum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The symmetry inputs of the palette of a physically realized code

See Section 17. Every copy basis of the code gives a physical rule of the literal
code category (`CopyCoordinates.exists_physicalRule`). On the realization of a physical rule the
curl of every sector image is the identity (`PhysicalRule.realization_sectorCurl`) and the unit
components have finite-dimensional Hom spaces, so the palette of a unit component has the even
unitary coordinates of its symmetry inputs as soon as the curl of the strand letter is unitary
(`physicalRule_palette_evenUnitaryCoordinates`).

For the typed family of the atoms of an ordinary sheet (the normal form with physical finite raw
type) the self-crossing of the strand is the four-cycle, whose curl `G Gᵀ` is unitary
(`lift_curl_fourCycle_unitary`, Section 16), so the letter curl is unitary
(`lift_atomFamily_letterCurlUnitary`) and the palette of every unit component of every physical
realization has the even unitary coordinates (`lift_atom_palette_evenUnitaryCoordinates`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule)

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The even unitary coordinates of the palette of a physically realized code** (for Lemma 17.16):
on a unit component of the realization of a physical
rule, with the sector curl of the realization and the finite Hom spaces of its components, the
symmetry inputs of the palette hold with the unitary coordinates of the even fibre, given the
unitary curl of the strand letter. -/
theorem physicalRule_palette_evenUnitaryCoordinates {k : ℕ} {x₀ : Fin k}
    (Dr : PhysicalRule Kin k x₀) (letter : Φ.LetterCurlUnitary)
    (χ : Dr.realization.toData.ComponentDatum) (G : Dr.realization.toData.OpenedGrades χ) :
    letI := paletteMateLeftRigid χ Dr.realization_sectorCurl
    haveI := palette_isIdempotentComplete (componentRows χ)
      (Dr.realization.component_finiteDimensional χ)
    letI := paletteMateRigid χ Dr.realization_sectorCurl
    EvenUnitaryCoordinates G.paletteGrades
      (G.paletteMateBalanced χ Dr.realization_sectorCurl (componentRows χ)
        (Dr.realization.component_finiteDimensional χ)) G.palette_monodromy paletteDagger :=
  G.palette_evenUnitaryCoordinates_of_letter χ letter Dr.realization_sectorCurl
    (Dr.realization.component_finiteDimensional χ)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Ordinary
  SymPlGH.Evaluation.Parity SymPlGH.FiniteType SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (frt : OrdinaryFRT M) {C : CodeAtoms (Fin L.order)}
  {braidRight : PassageNatural (structuralAlphabet (triangleDataOfLift L hdiag)) L.order
    (fun ℓ' => structuralCross (triangleDataOfLift L hdiag) () ℓ')
    ((structuralAlphabet (triangleDataOfLift L hdiag)).read StructuralGen.four)}
  {braidLeft : NaturalLeft (structuralAlphabet (triangleDataOfLift L hdiag))
    (structuralCross (triangleDataOfLift L hdiag))
    ((structuralAlphabet (triangleDataOfLift L hdiag)).read StructuralGen.four) (.letter ())}
  {rays : CodeTransportRays (triangleDataOfLift L hdiag) C}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
