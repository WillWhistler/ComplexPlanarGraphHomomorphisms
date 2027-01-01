module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutVecUnitLawsC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBlockCut

/-!
# The unit law of the collected block for the units at the cut

Lemma 17.9 (the block is the state of its lines beside the strand),
Section 17.

The collected block reads, split, as a multiple of the state of its lines beside the strand, so every family of
operators of the letters acting at the last letter passes it on every fibre (`cutBlock_shape`). The left and the right
units of the pair fibre act at the last letter `A` of its output, so the block carries the units of its input to its
output (`cutF_unitBlock`, `hmBlock`); when the identity of the unit is zero every fibre is empty.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open Matrix

universe u v

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)

/-- **The unit law of the collected block for the units at the cut** (`hmBlock`). -/
theorem cutF_unitBlock : UnitLawBlock T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) := by
  by_cases h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) = 0
  · intro Rf w h i p q a c
    have := fibre_empty_of_unit_zero (cutReadingB pd R) h1 (cutFibreF pd R Mv)
      (ofList (someL (physLetterT T Rf)) (cutSigIn T Rf (.block w))) a c
    exact ⟨Matrix.ext fun _ j => isEmptyElim j, Matrix.ext fun _ j => isEmptyElim j⟩
  · intro Rf w h i p q a c
    exact ⟨cutBlock_shape pd R T (cutPlainF pd R Mv) (unitCut_adj_ne pd R h1) Rf w h
        (fun y a b => cutUnitLF pd R Mv x y i p q a b) a c,
      cutBlock_shape pd R T (cutPlainF pd R Mv) (unitCut_adj_ne pd R h1) Rf w h
        (fun y a b => cutUnitRF pd R Mv x y i p q a b) a c⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
