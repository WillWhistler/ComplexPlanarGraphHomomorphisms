module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsA

/-!
# The product of the strand at the cut is associative and unital

Lemma 17.16 (the restricted COPY product of `N`), Lemma 17.16 (the product `F'(μ) J`),
Lemma 17.27.

The product and the unit of the strand read in the range of a compiled letter equal to `A` (`mulCutAt`, `unitCutAt`)
are associative and unital (`mulCutAt_assoc`, `unitCutAt_mul`, `mulCutAt_unit`): the inclusion of the range is inverse
to the projection, and the product of the strand is associative and unital in every reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits lmulA rmulA mulReadA
  unitReadA)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The product of the strand at the cut is associative.** -/
theorem mulCutAt_assoc (c : CompiledLetter Lf.period) (hc : c = .even) :
    (mulCutAt pd Rd c hc ▷ _) ≫ mulCutAt pd Rd c hc =
      (α_ _ _ _).hom ≫ (_ ◁ mulCutAt pd Rd c hc) ≫ mulCutAt pd Rd c hc := by
  subst hc
  have hoi : cutOut pd Rd .even ≫ cutIncl pd Rd .even = 𝟙 _ := cutOut_incl (pd := pd) (Rd := Rd) .even
  change ((cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even) ▷ _ ≫
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even =
    (α_ _ _ _).hom ≫ (_ ◁ ((cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even)) ≫
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even
  have h1 : ((cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even) ▷ _ ≫
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) =
      ((cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ⊗ₘ cutIncl pd Rd .even) ≫ (mulReadA _ _ Rd ▷ _) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hoi, Category.comp_id,
      Category.id_comp, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : (_ ◁ ((cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even)) ≫
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) =
      (cutIncl pd Rd .even ⊗ₘ (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even)) ≫ (_ ◁ mulReadA _ _ Rd) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hoi, Category.comp_id,
      Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [reassoc_of% h1, reassoc_of% h2, ← associator_naturality_assoc, ← Category.assoc (mulReadA _ _ Rd ▷ _),
    Palette.mulReadA_assoc]
  simp only [Category.assoc]

/-- **The unit of the strand at the cut is a left unit.** -/
theorem unitCutAt_mul (c : CompiledLetter Lf.period) (hc : c = .even) :
    (unitCutAt pd Rd c hc ▷ _) ≫ mulCutAt pd Rd c hc = (λ_ _).hom := by
  subst hc
  have hoi : cutOut pd Rd .even ≫ cutIncl pd Rd .even = 𝟙 _ := cutOut_incl (pd := pd) (Rd := Rd) .even
  change (unitReadA _ _ Rd ≫ cutOut pd Rd .even) ▷ _ ≫
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even = _
  have hio : cutIncl pd Rd .even ≫ cutOut pd Rd .even = 𝟙 _ :=
    GeneratedReading.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z) Rd _
  have h1 : (unitReadA _ _ Rd ≫ cutOut pd Rd .even) ▷ _ ≫ (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) =
      (_ ◁ cutIncl pd Rd .even) ≫ (unitReadA _ _ Rd ▷ _) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, hoi, Category.comp_id, Category.id_comp,
      tensorHom_def']
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (unitReadA _ _ Rd ▷ _), Palette.unitReadA_mul,
    leftUnitor_naturality_assoc, hio, Category.comp_id]

/-- **The unit of the strand at the cut is a right unit.** -/
theorem mulCutAt_unit (c : CompiledLetter Lf.period) (hc : c = .even) :
    (_ ◁ unitCutAt pd Rd c hc) ≫ mulCutAt pd Rd c hc = (ρ_ _).hom := by
  subst hc
  have hoi : cutOut pd Rd .even ≫ cutIncl pd Rd .even = 𝟙 _ := cutOut_incl (pd := pd) (Rd := Rd) .even
  have hio : cutIncl pd Rd .even ≫ cutOut pd Rd .even = 𝟙 _ :=
    GeneratedReading.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z) Rd _
  change _ ◁ (unitReadA _ _ Rd ≫ cutOut pd Rd .even) ≫
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even = _
  have h1 : _ ◁ (unitReadA _ _ Rd ≫ cutOut pd Rd .even) ≫ (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) =
      (cutIncl pd Rd .even ▷ _) ≫ (_ ◁ unitReadA _ _ Rd) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, hoi, Category.comp_id, Category.id_comp,
      MonoidalCategory.tensorHom_def]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (_ ◁ unitReadA _ _ Rd), Palette.mulReadA_unit,
    rightUnitor_naturality_assoc, hio, Category.comp_id]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
