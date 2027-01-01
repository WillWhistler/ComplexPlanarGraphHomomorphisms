module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutXActLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActA
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame

/-!
# A neutral sector of the strand in the range of the letter `A` at the cut

Lemmas 17.16 and 17.27 (every compiled letter
keeps its own word). The inclusion of the range of the letter `A` of the record palette is inverse to the projection
onto it and adjoint to it. So an isometry `ι₀` into the read strand whose range is closed under the read product and
contains the read unit, followed by the projection onto the range of `A`, is an isometry into the strand of the
palette of the assembly at the cut whose range is closed under the read product `mulF` and contains the read unit
`unitF` (`cutSector_isometry`, `cutSector_mul_absorb`, `cutSector_unit_absorb`).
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette mulReadA unitReadA)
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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- The projection of the read strand onto the range of a compiled letter equal to `A`. -/
def cutOutEven (c : CompiledLetter Lf.period) (hc : c = .even) :
    Rd.w αA ⟶ (cutReadingB pd Rd).w (.letter (some c)) := by
  subst hc
  exact cutOut pd Rd .even

/-- The inclusion of the range of a compiled letter equal to `A` into the read strand. -/
def cutInclEven (c : CompiledLetter Lf.period) (hc : c = .even) :
    (cutReadingB pd Rd).w (.letter (some c)) ⟶ Rd.w αA := by
  subst hc
  exact cutIncl pd Rd .even

/-- The even outclusion followed by the even inclusion is the identity. -/
theorem cutOutEven_incl (c : CompiledLetter Lf.period) (hc : c = .even) :
    cutOutEven pd Rd c hc ≫ cutInclEven pd Rd c hc = 𝟙 _ := by
  subst hc
  exact cutOut_incl (pd := pd) (Rd := Rd) .even

/-- The adjoint of the even outclusion is the even inclusion. -/
theorem adjoint_cutOutEven (c : CompiledLetter Lf.period) (hc : c = .even) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutOutEven pd Rd c hc) = cutInclEven pd Rd c hc := by
  subst hc
  exact adjoint_cutOut (pd := pd) (Rd := Rd) .even

/-- The multiplication at the cut is the strand multiplication conjugated by the even inclusions
    and outclusion. -/
theorem mulCutAt_eq (c : CompiledLetter Lf.period) (hc : c = .even) :
    mulCutAt pd Rd c hc = (cutInclEven pd Rd c hc ⊗ₘ cutInclEven pd Rd c hc) ≫ mulReadA _ _ Rd ≫
      cutOutEven pd Rd c hc := by
  subst hc
  rfl

/-- The unit at the cut is the strand unit followed by the even outclusion. -/
theorem unitCutAt_eq (c : CompiledLetter Lf.period) (hc : c = .even) :
    unitCutAt pd Rd c hc = unitReadA _ _ Rd ≫ cutOutEven pd Rd c hc := by
  subst hc
  rfl

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
