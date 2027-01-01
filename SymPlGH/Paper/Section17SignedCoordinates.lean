module

public import SymPlGH.Tensor.Symmetry.SymmetryInputCoordinates
public import SymPlGH.Evaluation.Symmetric.PaletteGenerator
public import SymPlGH.Literature.CompactOpeningEvenUnit

/-!
# Signed coordinates of the scalar calculus of grade zero (Lemma 17.16(a))

The wires of grade zero of a graded calculus, with all its maps between them, form a full monoidal subcategory
`G.Neutral`, symmetric with the inherited passages (`GradeProjectors.neutralSymmetric`). With the inherited adjoint
(`neutralDagger`) it has signed coordinates (`exists_neutral_unitarySuperFibre`): a unitary super fibre in the sense of
`UnitarySuperFibre`, that is a space with a parity for each wire and a linear injective assignment of matrices to maps
that respects composition, juxtaposition and adjoints and carries the passage to the signed exchange, and that carries
cups satisfying the two snake equations and giving every map of their wire the same closed value on the left and on
the right to the standard cups up to one unitary on the space of the dual wire (`UnitarySuperFibre.positiveBends`,
(SC1)). The hypotheses are those of Theorem 13.32: unitary passages, positive faithful rows, finite-dimensional
spaces of maps, a scalar unit, and a wire of grade zero into a power of which every simple wire of grade zero has a
nonzero map.

For the palette of a lift, such a wire is the grade-one summand `W` of two strands
(`palette_exists_neutral_simpleRetracts`), and every hypothesis holds at the opening datum of the calculus of the
problem (`palette_neutral_unitarySuperFibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Signed

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry SymPlGH.NeutralReconstruction

universe u v w

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ)

/-- The inherited adjoint on the wires of grade zero. -/
abbrev neutralDagger (d : MonoidalDagger C) : MonoidalDagger G.Neutral :=
  d.fullSubcategory G.neutralProperty

/-- A faithful positive ambient row restricts to the wires of grade zero. -/
def neutralRowState (d : MonoidalDagger C) {X : G.Neutral} (h : d.toComplexDagger.RowState X.obj) :
    (neutralDagger G d).toComplexDagger.RowState X where
  functional := h.functional.comp (G.neutralProperty.ι.mapLinearMap ℂ)
  hermitian f := h.hermitian f.hom
  positive Y f := h.positive Y.obj f.hom
  faithful Y f eq := by
    apply G.neutralProperty.ι.map_injective
    rw [G.neutralProperty.ι.map_zero]
    exact h.faithful Y.obj f.hom eq

/-- A scalar-simple unit stays scalar-simple among the wires of grade zero. -/
theorem neutralUnit_scalarSimple (unit : ScalarSimple (𝟙_ C)) : ScalarSimple (𝟙_ G.Neutral) := by
  let I := G.neutralProperty.ι
  refine ⟨fun h => unit.id_ne_zero ((I.map_id _).symm.trans ((congrArg I.map h).trans (I.map_zero _ _))), ?_⟩
  intro f
  obtain ⟨c, eq⟩ := unit.scalar (I.map f)
  exact ⟨c, I.map_injective (by rw [I.map_smul, I.map_id]; exact eq)⟩

/-- The passages of wires of grade zero are unitary for the inherited adjoint. -/
theorem neutralBraiding_adjoint (d : MonoidalDagger C)
    (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (X Y : G.Neutral) :
    (neutralDagger G d).adjoint (β_ X Y).hom = (β_ X Y).inv :=
  G.neutralProperty.ι.map_injective (unitary X.obj Y.obj)

/-- **Signed coordinates of the scalar calculus of grade zero** (Theorem 13.32(a) and (SC1) for `G.Neutral`): a
unitary super fibre of the wires of grade zero with the inherited passages and adjoint. -/
theorem exists_neutral_unitarySuperFibre (T : G.toStructuralGrading.Balanced) (d : MonoidalDagger C)
    (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom G.Neutral)
    (unit : ScalarSimple (𝟙_ C)) (V0 : G.Neutral) (gen : SimpleRetracts V0) :
    letI := G.neutralSymmetric T
    Nonempty (UnitarySuperFibre G.Neutral (neutralDagger G d)) := by
  letI := G.neutralSymmetric T
  obtain ⟨ω, -⟩ := exists_unitarySuperFibre_of_powers (neutralDagger G d) (neutralBraiding_adjoint G d unitary)
    (fun X => neutralRowState G d (rows X.obj)) finite (neutralUnit_scalarSimple G unit) V0 gen
  exact ⟨ω⟩

/-- The underlying object of a power of a wire of grade zero. -/
theorem neutral_tensorPow_obj (V0 : G.Neutral) :
    ∀ m, (SymPlGH.tensorPow G.Neutral V0 m).obj = SymPlGH.tensorPow C V0.obj m
  | 0 => rfl
  | m + 1 => by
    change (SymPlGH.tensorPow G.Neutral V0 m).obj ⊗ V0.obj = SymPlGH.tensorPow C V0.obj m ⊗ V0.obj
    rw [neutral_tensorPow_obj V0 m]

/-- A nonzero map of a wire of grade zero into a power of a wire of grade zero is a nonzero map in `G.Neutral`. -/
theorem neutral_ne_zero_pow {Y V0 : G.Neutral} {m : ℕ} (g : Y.obj ⟶ SymPlGH.tensorPow C V0.obj m) (hg : g ≠ 0) :
    ∃ x : Y ⟶ SymPlGH.tensorPow G.Neutral V0 m, x ≠ 0 := by
  let e := neutral_tensorPow_obj G V0 m
  refine ⟨ObjectProperty.homMk (g ≫ eqToHom e.symm), fun z => hg ?_⟩
  have z' := congrArg (fun x : Y ⟶ SymPlGH.tensorPow G.Neutral V0 m => x.hom) z
  simp only [ObjectProperty.homMk_hom] at z'
  simpa using congrArg (fun x => x ≫ eqToHom e) z'

end Generic

section Palette

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric.CodeOpeningData

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (χ : K.ComponentDatum) (G : K.OpenedGrades χ)

/-- **A generator of the wires of grade zero of the palette**: the grade-one summand `W` of two strands, into a
power of which every scalar-simple wire of grade zero has a nonzero map. -/
theorem palette_exists_neutral_simpleRetracts [LeftRigidCategory (UnitPalette χ)]
    [IsIdempotentComplete (UnitPalette χ)] : ∃ V0 : G.paletteGrades.Neutral, SimpleRetracts V0 := by
  obtain ⟨W, hW, -, hA⟩ := exists_ne_zero_gradeOnePower G.paletteGrades
    (G.paletteCopy χ) (G.paletteCopyAdj χ) (G.palette_copy χ) (G.paletteCup χ) (G.paletteCap χ)
    (G.paletteCup_cap χ)
  refine ⟨⟨W, hW⟩, fun Y hY => ?_⟩
  have live : 𝟙 Y.obj ≠ 0 := fun z => hY.id_ne_zero (ObjectProperty.hom_ext _ z)
  obtain ⟨n, f, hf⟩ := palette_exists_ne_zero_strandPow χ Y.obj live
  obtain ⟨m, g, hg⟩ := hA Y.property n f hf
  obtain ⟨x, hx⟩ := neutral_ne_zero_pow G.paletteGrades (V0 := ⟨W, hW⟩) g hg
  exact ⟨m, x, hx⟩

end Palette

end SymPlGH.Paper.Section17Signed
