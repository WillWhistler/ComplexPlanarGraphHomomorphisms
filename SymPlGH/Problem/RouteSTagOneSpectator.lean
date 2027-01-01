module

public import SymPlGH.Problem.RouteSDyadicEntrance
public import SymPlGH.Problem.Spectator.SpectatorExpandedQueries
public import SymPlGH.Problem.Spectator.SpectatorExpandedFrame
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedWordLabelProgram

/-!
# The actual tag-one resource in the spectator palette
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH.BooleanBilinear
open scoped Classical BigOperators Matrix

end SymPlGH.TwoSorted.Spectator

namespace SymPlGH.TwoSorted

open SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.TwoSorted.Spectator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation D period)

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.Spectator

open Matrix
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {m n : ℕ} {P : Presentation m n} {period : ℕ} (R : ResiduePalette P)

/-- A fixed actual mark at full tag one whose table and ordinary
one-edge response each have nonempty proper support. -/
def HasProperTagOnePair : Prop :=
  let B : Matrix (Fin m) (Fin n) P.field.K := P.block
  (∃ a : Fin P.leftFields.length, R.left_grade a = 1 ∧ P.leftFields.get a ≠ 0 ∧
    (∃ x, P.leftFields.get a x = 0) ∧
    P.leftFields.get a ᵥ* B ≠ 0 ∧ (∃ y, (P.leftFields.get a ᵥ* B) y = 0)) ∨
  (∃ a : Fin P.rightFields.length, R.right_grade a = 1 ∧ P.rightFields.get a ≠ 0 ∧
    (∃ y, P.rightFields.get a y = 0) ∧
    B *ᵥ P.rightFields.get a ≠ 0 ∧ (∃ x, (B *ᵥ P.rightFields.get a) x = 0))

variable {q : ℕ} {Q : Presentation q q} {S : ResiduePalette Q} {D : FramedProductData Q S}
  {entryPeriod : ℕ} (C : FramedCyclicPresentation D entryPeriod)

/-- The edge scaled block is invertible. -/
theorem unitary_block_isUnit :
    IsUnit (show Matrix (Fin q) (Fin q) C.field.K from
      ((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block) := by
  let B : Matrix (Fin q) (Fin q) C.field.K :=
    ((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
  have unit : IsUnit (B.map C.field.complexEmbedding) :=
    Unitary.isUnit_coe (U := ⟨B.map C.field.complexEmbedding,C.unitary⟩)
  apply (Matrix.isUnit_iff_isUnit_det B).mpr
  apply isUnit_iff_ne_zero.mpr
  intro dead
  have live := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  change (C.field.complexEmbedding.mapMatrix B).det ≠ 0 at live
  rw [← RingHom.map_det,dead,map_zero] at live
  exact live rfl

private abbrev ValueBits := valueBitEncoding C.field.toValueCodecPresentation

end SymPlGH.TwoSorted.Spectator
