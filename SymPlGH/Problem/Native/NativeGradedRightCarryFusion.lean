module

public import SymPlGH.Core.GradedRightCarryChart
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Place the balanced right carry on its original site

The coarse range and the neutral fine range are joined by the
original marked COPY. The raw table records the reciprocal square
root on the logical fusion. The fusion and its genuine adjoint
give the support projector back in the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" d "]" => (fun _ : Fin 1 => d)
local notation "pin" => singleHostNumbering colour
local notation "H" => physicalPinChart pin

/-- The two occupied ranges on the original one-shore site.
The coarse range has the chosen grade, and the fine
class range is neutral. Their transition phase is read in the
same coefficient field as the two marked projections. -/
structure NativeCarryChart (side : Bool) (R : ResiduePalette P) (colour : I ↪ Colour)
    (embed : P.field.K →+* ℂ) (d : R.PortCurrent) (J C : Type) [DecidableEq J] [DecidableEq C]
    [Fintype I] [Fintype J] [Fintype C] where
  fine : I → J
  parent : J → C
  fineWidth : ℕ
  coarseWidth : ℕ
  finePositive : 0 < fineWidth
  coarsePositive : 0 < coarseWidth
  fineCount : ∀ j, (Finset.univ.filter fun x => fine x = j).card = fineWidth
  coarseCount : ∀ c, (Finset.univ.filter fun x => parent (fine x) = c).card = coarseWidth
  finePhase : I → P.field.K
  coarsePhase : I → P.field.K
  transition : J → P.field.K
  phaseRead : ∀ x, coarsePhase x = transition (fine x) * finePhase x
  fineUnit : ∀ x, star (embed (finePhase x)) * embed (finePhase x) = 1
  coarseUnit : ∀ x, star (embed (coarsePhase x)) * embed (coarsePhase x) = 1
  transitionUnit : ∀ j, star (embed (transition j)) * embed (transition j) = 1
  coarseProj : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) p[d] p[d]
  fineProj : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) p[0] p[0]
  coarseScale : P.field.K
  fineScale : P.field.K
  coarseLive : coarseScale ≠ 0
  fineLive : fineScale ≠ 0
  coarseRead :
    let U := physicalPinChart (singleHostNumbering colour) *
      phasedClassChart (parent ∘ fine) coarseWidth (embed ∘ coarsePhase)
    coarseProj.table.map embed = embed coarseScale • (U * Uᴴ)
  fineRead :
    let D := physicalPinChart (singleHostNumbering colour) * phasedClassChart fine fineWidth (fun _ => 1)
    fineProj.table.map embed = embed fineScale • (D * Dᴴ)

namespace NativeCarryChart

variable [Fintype I] [Fintype J] [Fintype C] [DecidableEq J] [DecidableEq C]
  (T : NativeCarryChart side R colour embed d J C)

/-- The coarse class chart. -/
noncomputable abbrev coarseChart :=
  phasedClassChart (T.parent ∘ T.fine) T.coarseWidth (embed ∘ T.coarsePhase)

/-- The neutral class chart. -/
noncomputable abbrev neutralChart :=
  phasedClassChart T.fine T.fineWidth (fun _ => 1)

/-- The carry class chart. -/
noncomputable abbrev carryChart :=
  phasedClassChart T.fine T.fineWidth (embed ∘ T.finePhase)

/-- The right carry fusion. -/
noncomputable abbrev fusion :=
  rightCarryFusion T.parent (embed ∘ T.transition)

/-- The scale of the fusion. -/
abbrev fusionScale : P.field.K := T.coarseScale * T.fineScale

/-- The actual marked merge pays the raw scales on both incident
projections. Its surviving port has the original coarse current. -/
def placedFusion : MarkedRectangularOperator R (Fin.append site site) site
    (Fin.append p[d] p[0]) p[d] :=
  (T.coarseProj.mergeMarkedOutputs T.fineProj).castWordsAndCurrents rfl rfl rfl (by simp)

/-- The fusion scale is nonzero. -/
theorem fusionScale_ne_zero : T.fusionScale ≠ 0 := mul_ne_zero T.coarseLive T.fineLive

/-- The coarse chart is an isometry. -/
theorem coarseChart_isometry : T.coarseChartᴴ * T.coarseChart = 1 :=
  phasedClassChart_isometry _ _ T.coarsePositive T.coarseCount _ T.coarseUnit

/-- The neutral chart is an isometry. -/
theorem neutralChart_isometry : T.neutralChartᴴ * T.neutralChart = 1 :=
  phasedClassChart_isometry _ _ T.finePositive T.fineCount _ (by simp)

/-- The carry chart is an isometry. -/
theorem carryChart_isometry : T.carryChartᴴ * T.carryChart = 1 :=
  phasedClassChart_isometry _ _ T.finePositive T.fineCount _ T.fineUnit

/-- The fusion map is a coisometry. -/
theorem fusion_coisometry : T.fusion * T.fusionᴴ = 1 :=
  rightCarryFusion_coisometry _ _ T.transitionUnit

variable [DecidableEq I]

/-- The physical chart built from an isometry is an isometry. -/
theorem physicalChart_isometry {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix I X ℂ) (iso : Aᴴ * A = 1) : (H * A)ᴴ * (H * A) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Hᴴ,
    physicalPinChart_isometry pin, Matrix.one_mul, iso]

omit T in
private theorem numberedSandwich (A : Matrix I I ℂ) (x y : I) :
    (H * A * Hᴴ) (pin y) (pin x) = A y x := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalPinChart, (pin).injective.eq_iff,
    ite_mul, mul_ite]

omit T in
private theorem merge_row {X : Type} (A : Matrix (I × I) X ℂ) (y : I) (x : X) :
    ((coordinateCopy (C := I))ᴴ * A) y x = A (y,y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y,y)]
  · simp [coordinateCopy]
  · intro p _ off
    simp [coordinateCopy, off]
  · simp

/-- The native marked merge is the balanced fusion coefficient
on the chosen physical charts. No square root is added to the
palette field. -/
theorem placedFusion_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    T.placedFusion.table.map embed = embed T.fusionScale •
      ((H * T.carryChart) * ((balancedCopyScale T.coarseWidth)⁻¹ • T.fusion) *
        (orderedProductChart (H * T.coarseChart) (H * T.neutralChart))ᴴ) := by
  let U := T.coarseChart
  let D := T.neutralChart
  let W := T.carryChart
  let A := T.fusion
  let μ := (coordinateCopy (C := I))ᴴ
  let pair := returnAppendPins pin pin
  have pins := singleHostNumbering_complete colour complete
  have pairs := returnAppendPins_complete pin pin pins pins
  have pointU (x y : I) : embed (T.coarseProj.table (pin y) (pin x)) =
      embed T.coarseScale * (U * Uᴴ) y x := by
    have point := congrFun (congrFun T.coarseRead (pin y)) (pin x)
    change embed (T.coarseProj.table (pin y) (pin x)) =
      embed T.coarseScale * ((H * U) * (H * U)ᴴ) (pin y) (pin x) at point
    have reassoc : (H * U) * (H * U)ᴴ = H * (U * Uᴴ) * Hᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [reassoc, numberedSandwich] at point
  have pointD (x y : I) : embed (T.fineProj.table (pin y) (pin x)) =
      embed T.fineScale * (D * Dᴴ) y x := by
    have point := congrFun (congrFun T.fineRead (pin y)) (pin x)
    change embed (T.fineProj.table (pin y) (pin x)) =
      embed T.fineScale * ((H * D) * (H * D)ᴴ) (pin y) (pin x) at point
    have reassoc : (H * D) * (H * D)ᴴ = H * (D * Dᴴ) * Hᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [reassoc, numberedSandwich] at point
  have raw : (T.placedFusion.table.submatrix pin pair).map embed =
      embed T.fusionScale • (μ * ((U * Uᴴ) ⊗ₖ (D * Dᴴ))) := by
    ext y ⟨x,z⟩
    change embed (T.placedFusion.table (pin y) (Fin.append (pin x) (pin z))) = _
    rw [placedFusion, table_castWordsAndCurrents, table_mergeMarkedOutputs, map_mul, pointU, pointD]
    rw [Matrix.smul_apply, smul_eq_mul, merge_row, Matrix.kronecker_apply, fusionScale, map_mul]
    ring
  have split : μ * (U ⊗ₖ D) = (balancedCopyScale T.coarseWidth)⁻¹ • (W * A) :=
    coordinateProduct_phasedClassCharts T.fine T.parent T.fineWidth T.coarseWidth _
      _ _ (fun x => by simp only [Function.comp_apply, T.phaseRead, map_mul])
  have fused : (T.placedFusion.table.submatrix pin pair).map embed =
      embed T.fusionScale • (W * ((balancedCopyScale T.coarseWidth)⁻¹ • A) * (U ⊗ₖ D)ᴴ) := by
    rw [raw, Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, split, Matrix.conjTranspose_kronecker,
      Matrix.mul_smul]
  change T.placedFusion.table.map embed = embed T.fusionScale •
    ((H * W) * ((balancedCopyScale T.coarseWidth)⁻¹ • A) * (orderedProductChart (H * U) (H * D))ᴴ)
  rw [orderedProductChart_numbered pin pin U D]
  exact T.placedFusion.table_map_numberedCode pair pin pairs pins embed (U ⊗ₖ D) W _ _ fused

end NativeCarryChart

end SymPlGH.TwoSorted
