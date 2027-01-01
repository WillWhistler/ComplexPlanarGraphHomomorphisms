module

public import SymPlGH.Evaluation.Symmetric.LiftPalette
public import SymPlGH.Evaluation.Symmetric.ExtensionCharacter
public import SymPlGH.Evaluation.Symmetric.AtomOpenedGrades
public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtensionAdjoint
public import SymPlGH.Evaluation.Frames.PhysicalLinear
public import SymPlGH.Evaluation.Frames.CopyCount
public import SymPlGH.Evaluation.Ordinary.ClassCodeAtoms
public import SymPlGH.Evaluation.Ordinary.ClassWeights
public import SymPlGH.Evaluation.Ordinary.ClassDoubleCross
public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed

/-!
# The unit components of an ordinary sheet and their symmetry inputs

See Sections 17 and 13, Theorem 13.32 and Lemmas 13.33 and 17.6. For the normal form of an ordinary sheet
with physical finite raw type:
* the copy basis of its code has as many points as atoms (`lift_copyCoordinates_k`), and carries a
  linear physical rule;
* every extension of the realized first opening by extras, in particular the extension by no
  extras (`CodeRealization.noExtrasExtension`), carries a unit character, hence a unit component;
* the opened projectors carry opened grades on every such component;
* so the palette of the component has the symmetry inputs with the unitary coordinates of its
  even fibre (`lift_exists_evenUnitaryCoordinates`), with no hypothesis beyond the data of the
  sheet.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **No extras**: the empty family of extras, passed by the code. -/
def CodeExtras.none : CodeExtras Φ Kin where
  E _ _ := Empty
  t g := g.elim
  code_passes g := g.elim

namespace CodeRealization

end CodeRealization

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open CategoryTheory SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {k : ℕ} {x₀ : Fin k}

/-- The central image of the realization of a linear rule is additive. -/
theorem PhysicalRule.realization_additive (D : PhysicalRule Kin k x₀) (h : D.IsLinear) :
    (centralImage D.realization.J).Additive :=
  D.rangeFunctor_additive h

/-- The central image of the realization of a linear rule is linear. -/
theorem PhysicalRule.realization_linear (D : PhysicalRule Kin k x₀) (h : D.IsLinear) :
    (centralImage D.realization.J).Linear ℂ :=
  D.rangeFunctor_linear h

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Ordinary
  SymPlGH.Evaluation.Parity SymPlGH.FiniteType SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)

/-- **The copy basis of the code of an ordinary sheet has as many points as atoms.** -/
theorem lift_copyCoordinates_k :
    (copyCoordinates (liftKin L hdiag scale frt)).k = (codeAtomsOf (liftCodeModel L frt)).s :=
  (copyCoordinates (liftKin L hdiag scale frt)).k_eq_of_isometry
    (SymPlGH.Evaluation.Structural.codeIso (codeAtomsOf (liftCodeModel L frt)))
    (SymPlGH.Evaluation.Structural.codeIso_isometry _) rfl

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The opened grades of every unit component of an ordinary sheet, labelled by all the points**
(Theorem 17.5), for a physical rule on the copy basis of its code. -/
theorem lift_exists_openedGrades_label {x₀ : Fin (copyCoordinates (liftKin L hdiag scale frt)).k}
    (Dr : PhysicalRule (liftKin L hdiag scale frt) _ x₀) (χ : Dr.realization.toData.ComponentDatum) :
    ∃ G : Dr.realization.toData.OpenedGrades χ, Function.Surjective G.label := by
  obtain ⟨one, two⟩ := doubleCrossCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt)
  exact atom_exists_openedGrades_label (D := triangleDataOfLift L hdiag) (C := codeAtomsOf (liftCodeModel L frt))
    (coef := endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
    (transpose := transpose_mem_code (liftCodeModel L frt))
    (ft := diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt))
    Dr.realization χ
    ((codeAlphabet _ _).gen_mem (Sum.inl StructuralGen.copy))
    ((codeAlphabet _ _).gen_mem (Sum.inl StructuralGen.unit))
    (classFlatInput L frt (liftCodeModel L frt))
    (liftCode_finiteRawType L hdiag scale frt)
    ((Fintype.card_fin _).trans (lift_copyCoordinates_k L hdiag scale frt)) one two

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
