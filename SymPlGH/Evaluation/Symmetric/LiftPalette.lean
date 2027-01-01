module

public import SymPlGH.Evaluation.Symmetric.PhysicalPalette
public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening
public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass

/-!
# The symmetry inputs of the palette of an ordinary sheet

See Section 17. For
the normal form of an ordinary sheet with physical finite raw type, the code of the atoms of the
class library is the input of the first opening (`liftCodeOpeningInput`), its literal code
category has a physical rule (`lift_exists_physicalRule`), and the palette of every unit
component of the realization of every physical rule has the symmetry inputs with the unitary
coordinates of its even fibre (`lift_palette_evenUnitaryCoordinates`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)

/-- The input of the first opening of an ordinary sheet, over the passage of its typed family. -/
def liftKin : Structural.CodeOpeningInput (liftTypedFamily L hdiag scale frt).passage :=
  liftCodeOpeningInput L hdiag scale frt

/-- **The curl of the strand letter of an ordinary sheet is unitary** (for Lemma 17.16): the
self-crossing of the strand is the four-cycle, whose curl with the COPY cup is `G Gᵀ`. -/
theorem liftTypedFamily_letterCurlUnitary : (liftTypedFamily L hdiag scale frt).LetterCurlUnitary :=
  lift_curl_fourCycle_unitary L hdiag frt

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Ordinary
  SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The symmetry inputs of the palette of an ordinary sheet** (for Lemma 17.16): for the normal
form with physical finite raw type, on every unit
component of the realization of every physical rule of the code of the atoms, the palette has
the symmetry inputs with the unitary coordinates of its even fibre. -/
theorem lift_palette_evenUnitaryCoordinates {k : ℕ} {x₀ : Fin k}
    (Dr : PhysicalRule (liftKin L hdiag scale frt) k x₀)
    (χ : Dr.realization.toData.ComponentDatum) (G : Dr.realization.toData.OpenedGrades χ) :
    letI := paletteMateLeftRigid χ Dr.realization_sectorCurl
    haveI := palette_isIdempotentComplete (componentRows χ)
      (Dr.realization.component_finiteDimensional χ)
    letI := paletteMateRigid χ Dr.realization_sectorCurl
    EvenUnitaryCoordinates G.paletteGrades
      (G.paletteMateBalanced χ Dr.realization_sectorCurl (componentRows χ)
        (Dr.realization.component_finiteDimensional χ)) G.palette_monodromy paletteDagger :=
  physicalRule_palette_evenUnitaryCoordinates Dr (liftTypedFamily_letterCurlUnitary L hdiag scale frt) χ G

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
