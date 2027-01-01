module

public import SymPlGH.Paper.Section17SlotsOddWire

/-!
# Lemma 17.21 (i), the two actions, and (iv), from matrix units acting on the fibre over the pairs at the cut

Let matrix units of the blocks of the algebra of grade zero act on the fibres over the pairs at the cut of the colour
wire `A` (resolving the identity) and of the odd wire and its reverse (resolving their read projections), on the left
and on the right (`CutActs`). Then on the coordinate space of the colour wire between any two face labels the left
and the right actions commute and respect adjoints (Lemma 17.21 (i), first sentence), and on the coordinate space of
the odd wire and of its reverse between any two face labels the two actions commute, respect adjoints and give a row
slot, a multiplicity slot and a column slot (Lemma 17.21 (iv)) (`CutActsSlots`, `cutActsSlots_of`). Matrix-unit vectors
of the algebra of grade zero give such actions (`cutActs_of_vecUnits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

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

/-- **Matrix units of the algebra of grade zero acting on the fibre over the pairs at the cut**: matrix units of
blocks of one size `B` acting on the left and on the right on the fibres of the colour wire, resolving the identity,
and on those of the odd wire and its reverse, resolving their read projections. -/
def CutActs : Prop :=
  ∃ (B : ℕ) (_ : NeZero B) (Blk : Type) (_ : Fintype Blk) (_ : DecidableEq Blk)
    (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
      Matrix ((cutFibreF pd R Mv).Idx (.letter y) a b) ((cutFibreF pd R Mv).Idx (.letter y) a b) ℂ),
    MatrixUnitActs mL mR (cutL .even) ∧
      ∀ o : Bool, MatrixUnitActsP mL mR (cutL (.odd o))
        (fun l m => (cutFibreF pd R Mv).map ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ l m)

/-- **Lemma 17.21 (i), the two actions, and (iv) at the cut**: matrix units of the algebra of grade zero act on the
fibre over the pairs such that on the colour wire between any two face labels the left and the right actions commute
and respect adjoints, and on the odd wire and its reverse between any two face labels they commute, respect adjoints
and give a row slot, a multiplicity slot and a column slot. -/
def CutActsSlots : Prop :=
  ∃ (B : ℕ) (_ : NeZero B) (Blk : Type) (_ : Fintype Blk) (_ : DecidableEq Blk)
    (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
      Matrix ((cutFibreF pd R Mv).Idx (.letter y) a b) ((cutFibreF pd R Mv).Idx (.letter y) a b) ℂ)
    (hA : MatrixUnitActs mL mR (cutL .even))
    (hX : ∀ o : Bool, MatrixUnitActsP mL mR (cutL (.odd o))
        (fun l m => (cutFibreF pd R Mv).map ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ l m)),
    (∀ a b : J₀,
      (∀ s t s' t' v, (SymPlGH.Paper.Section17.actsUnitsL hA a b).E s t
          ((SymPlGH.Paper.Section17.actsUnitsR hA a b).E s' t' v) =
        (SymPlGH.Paper.Section17.actsUnitsR hA a b).E s' t'
          ((SymPlGH.Paper.Section17.actsUnitsL hA a b).E s t v)) ∧
      (SymPlGH.Paper.Section17.actsUnitsL hA a b).RespectsAdjoints ∧
      (SymPlGH.Paper.Section17.actsUnitsR hA a b).RespectsAdjoints) ∧
    ∀ (o : Bool) (a b : J₀), SymPlGH.Paper.Section17.ProjSlots _ (hX o) a b

/-- The two actions and the slots from the matrix units. -/
theorem cutActsSlots_of (h : CutActs pd R Mv) : CutActsSlots pd R Mv := by
  obtain ⟨B, hB, Blk, hf, hd, mL, mR, hA, hX⟩ := h
  exact ⟨B, hB, Blk, hf, hd, mL, mR, hA, hX,
    fun a b => ⟨SymPlGH.Paper.Section17.actsUnits_comm _ a b,
      SymPlGH.Paper.Section17.actsUnitsL_respectsAdjoints _ a b,
      SymPlGH.Paper.Section17.actsUnitsR_respectsAdjoints _ a b⟩,
    fun o a b => SymPlGH.Paper.Section17.proj_slots _ a b⟩

/-- **Matrix-unit vectors of the algebra of grade zero give matrix units acting on the fibre over the pairs**, at
palette data whose read projections are those of its chart. -/
theorem cutActs_of_vecUnits {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
    {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)) :
    CutActs pd R Mv :=
  ⟨B, inferInstance, Blk, inferInstance, inferInstance, cutUnitLF pd R Mv x, cutUnitRF pd R Mv x,
    cutF_matrixUnitActsA pd R Mv hx, fun o => cutF_matrixUnitActsX pd R Mv hx hRP o⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
