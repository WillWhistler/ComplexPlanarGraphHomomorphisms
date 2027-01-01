module

public import SymPlGH.Paper.Section17Slots
public import SymPlGH.Paper.Section17CutUnits

/-!
# Section 17.6, Lemma 17.21: the slots of a colour wire at the cut

The matrix units of the algebra of grade zero act on the coordinate space of a letter between two face labels `l`,
`m` on the left and on the right (`unitL`, `unitR`); with the indices `Blk × Fin B` and the blocks `Prod.fst` they
are actions of matrix units (`actsUnitsL`, `actsUnitsR`) that commute (`actsUnits_comm`). Taking the base point
`(j, 0)` in each block, the coordinate space is the sum of the multiplicity spaces over a row index and a column
index (`actsSlotsEquiv`, `acts_finrank_eq_sum_slots`): **row slot ⊗ multiplicity slot ⊗ column slot**, the left
units acting on the row index only and the right units on the column index only (`actsSlotsEquiv_left`,
`actsSlotsEquiv_right`). On the colour strand at the cut this holds for the units of the matrix-unit states of the
neutral algebra (`cutSlotsEquiv`, `cut_finrank_eq_sum_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon Matrix Module

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : Lab, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {y : L} (h : MatrixUnitActs ML MR y) (l m : Lab)

/-- **The left action of the matrix units** on the coordinates between `l` and `m`. -/
def actsUnitsL : Units (R.Idx (.letter y) l m → ℂ) (Prod.fst : Blk × Fin B → Blk) where
  E := unitL ML y l m
  mul := unitL_mul l m h
  off _ _ hab := unitL_off l m hab
  sum := unitL_sum l m h

/-- **The right action of the matrix units** on the coordinates between `l` and `m`. -/
def actsUnitsR : Units (R.Idx (.letter y) l m → ℂ) (Prod.fst : Blk × Fin B → Blk) where
  E := unitR MR y l m
  mul := unitR_mul l m h
  off _ _ hab := unitR_off l m hab
  sum := unitR_sum l m h

theorem actsUnits_comm (a b c d : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    (actsUnitsL h l m).E a b ((actsUnitsR h l m).E c d v) = (actsUnitsR h l m).E c d ((actsUnitsL h l m).E a b v) :=
  unitL_unitR_comm l m h a b c d v

variable [NeZero B]

/-- The base point `(j, 0)` of a block. -/
def blkBase (j : Blk) : Blk × Fin B := (j, 0)

theorem blkBase_fst (j : Blk) : (blkBase (B := B) j).1 = j := rfl

/-- **The slots of the coordinate space of a letter between two face labels**: row slot ⊗ multiplicity slot ⊗ column
slot, the multiplicity spaces `Q_{jj'} = e_{(j,0),(j,0)} V e_{(j',0),(j',0)}`. -/
def actsSlotsEquiv :
    (R.Idx (.letter y) l m → ℂ) ≃ₗ[ℂ] ((p : (Blk × Fin B) × (Blk × Fin B)) →
      corner (actsUnitsL h l m) (actsUnitsR h l m) blkBase blkBase p.1.1 p.2.1) :=
  slotEquiv blkBase_fst blkBase_fst (actsUnits_comm h l m)

/-- **The dimension of the coordinate space of a letter from its slots.** -/
theorem acts_finrank_eq_sum_slots :
    finrank ℂ (R.Idx (.letter y) l m → ℂ) = ∑ p : (Blk × Fin B) × (Blk × Fin B),
      finrank ℂ (corner (actsUnitsL h l m) (actsUnitsR h l m) blkBase blkBase p.1.1 p.2.1) :=
  finrank_eq_sum_slots blkBase_fst blkBase_fst (actsUnits_comm h l m)

/-- **The left units act on the row slot only.** -/
theorem actsSlotsEquiv_left (a b : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ)
    (p : (Blk × Fin B) × (Blk × Fin B)) :
    ((actsSlotsEquiv h l m (unitL ML y l m a b v) p : corner _ _ _ _ _ _) : R.Idx (.letter y) l m → ℂ) =
      if p.1 = a then unitL ML y l m (blkBase p.1.1) b (unitR MR y l m (blkBase p.2.1) p.2 v) else 0 :=
  slotEquiv_left blkBase_fst blkBase_fst (actsUnits_comm h l m) a b v p

/-- **The right units act on the column slot only.** -/
theorem actsSlotsEquiv_right (a b : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ)
    (p : (Blk × Fin B) × (Blk × Fin B)) :
    ((actsSlotsEquiv h l m (unitR MR y l m a b v) p : corner _ _ _ _ _ _) : R.Idx (.letter y) l m → ℂ) =
      if p.2 = a then unitL ML y l m (blkBase p.1.1) p.1 (unitR MR y l m (blkBase p.2.1) b v) else 0 :=
  slotEquiv_right blkBase_fst blkBase_fst (actsUnits_comm h l m) a b v p

end Fibre

section Cut

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette StateMatrixUnits)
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
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  (hf : StateMatrixUnits _ _ R f) (l m : Lab)

variable [NeZero B]

include hf

/-- **The slots of the colour strand at the cut** (Section 17.6, Lemma 17.21): the
coordinate space of the colour strand between two face labels is row slot ⊗ multiplicity slot ⊗ column slot for the
two actions of the matrix-unit states of the neutral algebra. -/
def cutSlotsEquiv :
    (((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) ≃ₗ[ℂ]
      ((p : (Blk × Fin B) × (Blk × Fin B)) → corner (actsUnitsL (cutMatrixUnits_A (pd := pd) Pl hf) l m)
        (actsUnitsR (cutMatrixUnits_A (pd := pd) Pl hf) l m) blkBase blkBase p.1.1 p.2.1) :=
  actsSlotsEquiv (cutMatrixUnits_A (pd := pd) Pl hf) l m

/-- **The dimension of the colour strand at the cut between two face labels from its slots.** -/
theorem cut_finrank_eq_sum_slots :
    finrank ℂ (((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) =
      ∑ p : (Blk × Fin B) × (Blk × Fin B), finrank ℂ (corner (actsUnitsL (cutMatrixUnits_A (pd := pd) Pl hf) l m)
        (actsUnitsR (cutMatrixUnits_A (pd := pd) Pl hf) l m) blkBase blkBase p.1.1 p.2.1) :=
  acts_finrank_eq_sum_slots (cutMatrixUnits_A (pd := pd) Pl hf) l m

end Cut

end SymPlGH.Paper.Section17
