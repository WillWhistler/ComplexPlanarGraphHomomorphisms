module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionShapes

/-!
# The tags over the pairs commute with the move of the fermion

See Lemma 17.16. The move of the fermion carries the fibre of every morphism at a pair of
labels to its fibre at the partners, so the tags of the letters on the regular fibre over the labels of the pairs,
fibres of endomorphisms of the strand on `A` and identities on the other letters, commute with the move
(`cutTagFibT_moveEquivariant`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open Matrix
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- **The tags over the pairs commute with the move of the fermion.** -/
theorem cutTagFibT_moveEquivariant {n : ℕ} (T : Fin n → (R.w αA ⟶ R.w αA)) (y : PLetter Lf.period)
    (g : cutGy n y) : (cutFermionFibre pd R Mv).MoveEquivariant (cutTagFibT pd R Pl T y g) := by
  intro a c
  by_cases hy : y = cutL .even
  · subst hy
    rw [cutTagFibT_even, cutTagFibT_even]
    exact (cutReadingB pd R).fibreMor_fermionMoveMat Mv _ a c
  · rw [cutTagFibT_ne pd R Pl T hy, cutTagFibT_ne pd R Pl T hy]
    exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
