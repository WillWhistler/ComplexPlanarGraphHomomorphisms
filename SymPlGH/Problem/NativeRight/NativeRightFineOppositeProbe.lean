module

public import SymPlGH.Core.Checkerboard.CheckerboardCoarseClassAction
public import SymPlGH.Problem.NativeRight.NativeRightFineRegularFactor
public import SymPlGH.Problem.Native.NativeAnchoredProbeRange
public import SymPlGH.Problem.Native.NativeSupportedProbePassage
public import SymPlGH.Problem.Native.NativeBankCarrier
public import SymPlGH.Problem.CurrentMatrixHostCube

/-!
# The original opposite passage of the neutral right class

The two uniform anchors preserve the actual right-class range
on the original mirrored source. This gives the occupied left
probe with the same right-class COPY and projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {lc rc : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart true R rc emb d J C)

local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "L" => physicalPinChart (singleHostNumbering lc)
local notation "H" => physicalPinChart (singleHostNumbering rc)
local notation "D" => (H * T.neutralChart)
local notation "α" => balancedCopyScale T.fineWidth

/-- Restrict the literal mirrored source to the fixed right-class
range without changing its left probe, its cofacial cuts or its
nonzero field multiplier. -/
theorem exists_paidOppositeNeutralFineExchange
    (control : CheckerboardEncoderControl R false lc emb)
    (source : PlacedCheckerboardSource R false true lc rc emb)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightSite rightSite)).Finite) :
    ∃ X : NativeProbeExchange R emb leftSite rightSite L D,
      X.exchange = restrictProbePassage T.neutralChart (checkerboardSourceCrossing source.matrixᴴ) ∧
      X.scale = (source.mirrorSource control).scale * (control.wireScale * T.fineScale) ∧
      X.placement.table = ((control.wire.neutralParallel T.fineProj).series
        (source.mirrorSource control).placed).table := by
  let mirrored := source.mirrorSource control
  let M := checkerboardSourceCrossing mirrored.matrix
  let V := T.neutralChart
  let η : I → ℂ := fun _ => 1
  let _ : Nonempty J := ‹Nonempty I›.map T.fine
  have iso := T.neutralChart_isometry
  have laws := checkerboardSourceCrossing_blocks mirrored.hadamard
  have units := checkerboardSourceCrossing_exchangeUnits mirrored.hadamard
  have ηLive : η ≠ 0 := fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty I›))
  have αLive := balancedCopyScale_ne_zero T.fineWidth T.finePositive
  have uniform : V *ᵥ (fun _ => 1) = α⁻¹ • η :=
    phasedClassChart_neutral_uniform T.fine T.fineWidth
  have fixed : (V * Vᴴ) *ᵥ (V *ᵥ (fun _ => 1)) = V *ᵥ (fun _ => 1) := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,iso,Matrix.mul_one]
  rw [uniform,Matrix.mulVec_smul] at fixed
  have anchored : (V * Vᴴ) *ᵥ η = η :=
    (smul_right_injective (M := I → ℂ) (inv_ne_zero αLive)) fixed
  have flip (b a : I) : passageBlock M b a *ᵥ η = if b = a then η else 0 := by
    funext i
    by_cases same : b = a <;>
      simpa [M,Matrix.mulVec,dotProduct,passageBlock,η,same] using units.second i b a
  have kIso := physicalPinChart_isometry (singleHostNumbering rc)
  have lIso := physicalPinChart_isometry (singleHostNumbering lc)
  have projection : T.fineProj.table.map emb = emb T.fineScale • (H * (V*Vᴴ) * Hᴴ) := by
    rw [T.fineRead,Matrix.conjTranspose_mul]
    simp only [V,Matrix.mul_assoc]
  have keeps := keeps_of_placedAnchoredProbeRange H L kIso lIso V iso M laws.unitary.1 η ηLive anchored
    flip laws.rowSum T.fineProj control.wire mirrored.placed control.mirror emb control.conjugate
    control.compatible control.edge control.left control.right T.fineScale control.wireScale mirrored.scale
    T.fineLive control.wireScale.ne_zero mirrored.scale.ne_zero projection
    control.table_map_wireProjection mirrored.read finite
  have onto (j : J) : ∃ y, T.fine y = j := by
    obtain ⟨y,hit⟩ := Finset.card_pos.mp ((T.fineCount j).symm ▸ T.finePositive)
    exact ⟨y,(Finset.mem_filter.mp hit).2⟩
  have entry (x : I) (j : J) : V x j = if T.fine x = j then α⁻¹ else 0 := by
    simp [V,phasedClassChart,balancedCopyScale]
  have right_copy : let X := secondProbeExchange M
      MatrixPassNatural (successiveCablePassage X X) X (coordinateCopy (C := I))ᴴ := by
    dsimp only [M]
    rw [secondProbeExchange_checkerboardSourceCrossing]
    exact (matrixPassNatural_copyProduct_iff _).mpr
      (checkerboardSourceCrossing_blocks mirrored.hadamard.transpose).rowProduct
  have compressed := laws.restrictProbe V iso keeps
  let X : NativeProbeExchange R emb leftSite rightSite L D := {
    exchange := restrictProbePassage V M
    iso := compressed.unitary.1
    coiso := compressed.unitary.2
    copyLeft := (matrixPassNatural_copyProduct_iff _).mpr compressed.rowProduct
    copyRight := coarseClassPassage_copyRight T.fine onto V α⁻¹ (inv_ne_zero αLive) entry M iso keeps right_copy
    units := coarseClassPassage_units T.fine onto V α⁻¹ (inv_ne_zero αLive) entry M iso keeps laws units
    placement := (control.wire.neutralParallel T.fineProj).series mirrored.placed
    scale := mirrored.scale * (control.wireScale * T.fineScale)
    scaleLive := mul_ne_zero mirrored.scale.ne_zero (mul_ne_zero control.wireScale.ne_zero T.fineLive)
    read := table_nativeSupportedProbePassage H L kIso lIso V M
      (restrictProbePassage_block_slide V iso M keeps) control.wire T.fineProj mirrored.placed emb
      control.wireScale T.fineScale mirrored.scale control.table_map_wireProjection T.fineRead mirrored.read }
  exact ⟨X,rfl,rfl,rfl⟩

/-- The reverse exchange is the actual left-host probe of the
original right fine class. -/
theorem exists_originalOppositeRightFineProbe
    (control : CheckerboardEncoderControl R true rc emb)
    (oppositeControl : CheckerboardEncoderControl R false lc emb)
    (source : PlacedCheckerboardSource R false true lc rc emb)
    (root : P.field.K) (rootRead : emb root = α)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightSite rightSite)).Finite) :
    ∃ V : NativeProbePlacement R lc emb false rightSite D,
      V.passage = (restrictProbePassage T.neutralChart (checkerboardSourceCrossing source.matrixᴴ))ᴴ := by
  obtain ⟨X,exchange,_,_⟩ := T.exists_paidOppositeNeutralFineExchange oppositeControl source finite
  obtain ⟨V,read⟩ := T.exists_originalRightFineProbeAt control oppositeControl X root rootRead
  exact ⟨V,read.trans (congrArg Matrix.conjTranspose exchange)⟩

end SymPlGH.TwoSorted.NativeCarryChart
