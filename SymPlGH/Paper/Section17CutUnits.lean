module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutMatrixUnits

/-!
# Section 17.6, Lemma 17.21: the two actions on a colour wire at the cut

The products with the part of grade zero on the left and on the right of a wire make its coordinate space between two
face labels a left and a right module over the algebra of grade zero, and the two actions commute. At the cut the
algebra of grade zero is a sum of full matrix algebras of one size `B`, indexed by blocks `Blk`, and its matrix units
act on the fibres of a letter at every pair of labels (`MatrixUnitActs`); on the colour strand they are the fibres of
the multiplications of the strand by matrix-unit states (`cutUnitL`, `cutUnitR`, `cutMatrixUnits_A`).

Index the matrix units by `I = Blk × Fin B`, with block `Prod.fst`. For labels `l, m`:

* `unitL a b` is the left multiplication by `e_{ab}` (zero across blocks) on the coordinates between `l` and `m`;
* `unitR a b` is the right multiplication by `e_{ba}` (zero across blocks).

Both are families of matrix units, `E a b ∘ E c d = [b = c] [a, b in one block] E a d` (`unitL_mul`, `unitR_mul`), zero
across blocks (`unitL_off`, `unitR_off`), with the diagonal units summing to the identity (`unitL_sum`, `unitR_sum`),
and every left unit commutes with every right unit (`unitL_unitR_comm`). The same holds for the units on the colour
strand at the cut (`cutUnitL_mul` and the rest).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon Matrix

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : Lab, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (y : L) (l m : Lab)

/-- **The left multiplication by a matrix unit** `e_{ab}` on the coordinates between `l` and `m`, zero across
blocks. -/
def unitL (a b : Blk × Fin B) : Module.End ℂ (R.Idx (.letter y) l m → ℂ) :=
  if a.1 = b.1 then Matrix.toLin' (ML y a.1 a.2 b.2 l m) else 0

/-- **The right multiplication by a matrix unit** `e_{ba}` on the coordinates between `l` and `m`, zero across
blocks. -/
def unitR (a b : Blk × Fin B) : Module.End ℂ (R.Idx (.letter y) l m → ℂ) :=
  if a.1 = b.1 then Matrix.toLin' (MR y a.1 b.2 a.2 l m) else 0

variable {ML MR y}

theorem unitL_off {a b : Blk × Fin B} (h : a.1 ≠ b.1) : unitL ML y l m a b = 0 := by
  simp only [unitL, if_neg h]

theorem unitR_off {a b : Blk × Fin B} (h : a.1 ≠ b.1) : unitR MR y l m a b = 0 := by
  simp only [unitR, if_neg h]

variable (h : MatrixUnitActs ML MR y)
include h

/-- **The left units multiply as matrix units.** -/
theorem unitL_mul (a b c d : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitL ML y l m a b (unitL ML y l m c d v) = if b = c ∧ a.1 = b.1 then unitL ML y l m a d v else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨i₁, q⟩ := b
  obtain ⟨i₂, r⟩ := c
  obtain ⟨i₃, s⟩ := d
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : i₂ = i₃
    · subst h2
      simp only [unitL, ite_true, ← Matrix.toLin'_mul_apply, h.mulL, Prod.mk.injEq, and_true]
      by_cases e1 : i = i₂
      · subst e1
        by_cases e2 : q = r
        · simp [e2]
        · simp [e2]
      · simp [e1]
    · simp only [unitL, ite_true, if_neg h2, LinearMap.zero_apply, map_zero]
      by_cases e : i = i₂
      · subst e; simp [h2]
      · simp [e]
  · simp only [unitL, if_neg h1, LinearMap.zero_apply]
    rw [if_neg fun e => h1 e.2]

/-- **The right units multiply as matrix units** (the right multiplication by `e_{ba}`). -/
theorem unitR_mul (a b c d : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitR MR y l m a b (unitR MR y l m c d v) = if b = c ∧ a.1 = b.1 then unitR MR y l m a d v else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨i₁, q⟩ := b
  obtain ⟨i₂, r⟩ := c
  obtain ⟨i₃, s⟩ := d
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : i₂ = i₃
    · subst h2
      simp only [unitR, ite_true, ← Matrix.toLin'_mul_apply, h.mulR, Prod.mk.injEq, and_true]
      by_cases e1 : i = i₂
      · subst e1
        by_cases e2 : q = r
        · simp [e2]
        · simp [Ne.symm e2, e2]
      · simp [e1]
    · simp only [unitR, ite_true, if_neg h2, LinearMap.zero_apply, map_zero]
      by_cases e : i = i₂
      · subst e; simp [h2]
      · simp [e]
  · simp only [unitR, if_neg h1, LinearMap.zero_apply]
    rw [if_neg fun e => h1 e.2]

/-- **The diagonal left units sum to the identity.** -/
theorem unitL_sum (v : R.Idx (.letter y) l m → ℂ) : ∑ a, unitL ML y l m a a v = v := by
  simp only [unitL, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [← LinearMap.sum_apply, ← map_sum, h.sumL l m, Matrix.toLin'_one, LinearMap.id_apply]

/-- **The diagonal right units sum to the identity.** -/
theorem unitR_sum (v : R.Idx (.letter y) l m → ℂ) : ∑ a, unitR MR y l m a a v = v := by
  simp only [unitR, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [← LinearMap.sum_apply, ← map_sum, h.sumR l m, Matrix.toLin'_one, LinearMap.id_apply]

/-- **The left and the right units commute.** -/
theorem unitL_unitR_comm (a b c d : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitL ML y l m a b (unitR MR y l m c d v) = unitR MR y l m c d (unitL ML y l m a b v) := by
  unfold unitL unitR
  split_ifs
  · rw [← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, h.commLR]
  all_goals simp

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
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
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

include hf

/-- **The left units of the algebra of grade zero on the colour strand at the cut multiply as matrix units.** -/
theorem cutUnitL_mul (a b c d : Blk × Fin B)
    (v : ((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) :
    unitL (cutUnitL pd R Pl f) (cutL .even) l m a b (unitL (cutUnitL pd R Pl f) (cutL .even) l m c d v) =
      if b = c ∧ a.1 = b.1 then unitL (cutUnitL pd R Pl f) (cutL .even) l m a d v else 0 :=
  unitL_mul l m (cutMatrixUnits_A Pl hf) a b c d v

/-- **The right units of the algebra of grade zero on the colour strand at the cut multiply as matrix units.** -/
theorem cutUnitR_mul (a b c d : Blk × Fin B)
    (v : ((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) :
    unitR (cutUnitR pd R Pl f) (cutL .even) l m a b (unitR (cutUnitR pd R Pl f) (cutL .even) l m c d v) =
      if b = c ∧ a.1 = b.1 then unitR (cutUnitR pd R Pl f) (cutL .even) l m a d v else 0 :=
  unitR_mul l m (cutMatrixUnits_A Pl hf) a b c d v

/-- **The diagonal left units on the colour strand at the cut sum to the identity.** -/
theorem cutUnitL_sum (v : ((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) :
    ∑ a, unitL (cutUnitL pd R Pl f) (cutL .even) l m a a v = v :=
  unitL_sum l m (cutMatrixUnits_A Pl hf) v

/-- **The diagonal right units on the colour strand at the cut sum to the identity.** -/
theorem cutUnitR_sum (v : ((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) :
    ∑ a, unitR (cutUnitR pd R Pl f) (cutL .even) l m a a v = v :=
  unitR_sum l m (cutMatrixUnits_A Pl hf) v

/-- **The two actions of the algebra of grade zero on the colour strand at the cut commute.** -/
theorem cutUnit_comm (a b c d : Blk × Fin B)
    (v : ((cutReadingB pd R).regularFibre Pl).Idx (.letter (cutL .even)) l m → ℂ) :
    unitL (cutUnitL pd R Pl f) (cutL .even) l m a b (unitR (cutUnitR pd R Pl f) (cutL .even) l m c d v) =
      unitR (cutUnitR pd R Pl f) (cutL .even) l m c d (unitL (cutUnitL pd R Pl f) (cutL .even) l m a b v) :=
  unitL_unitR_comm l m (cutMatrixUnits_A Pl hf) a b c d v

end Cut

end SymPlGH.Paper.Section17
