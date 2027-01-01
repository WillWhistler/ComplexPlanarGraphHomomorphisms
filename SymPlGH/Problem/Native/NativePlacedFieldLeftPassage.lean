module

public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables
public import SymPlGH.Problem.Marked.MarkedCutProjection

/-!
# Place the mixed left passage on the occupied field cut

The original input projection carries the charged field. The
four-cycle acts in its actual left and right numberings and
lands in the same occupied output chart by the mixed ratio law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {embed : P.field.K →+* ℂ}
  {X : Type} [Fintype X] [DecidableEq X]
  (cut : NativePacketCut R embed rightControl p X)
  (control : CheckerboardEncoderControl R false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) embed)
  (a b : Fin period)

local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "leftPins" => leftColourEmbedding q q
local notation "rightPins" => controlEmbedding q q
local notation "H" => physicalPinChart leftPins
local notation "K" => physicalPinChart rightPins
local notation "IdHost" => (1 : Matrix (Fin q) (Fin q) ℂ)
local notation "V" => ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b)

/-- The mixed left passage uses the literal charged four-cycle
with one input projection and the exact factors of both maps. -/
def placedMixedFieldLeftPassage
    (J : Matrix (Fin q) X ℂ) (chart : cut.chart = K * J) (order : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (charge : (p 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (torsion : ∀ i j, P.block i j ^ period = 1) (unit : ∀ i j, star (embed (P.block i j)) * embed (P.block i j) = 1)
    (blocks : CheckerboardBlockProjections (restrictProbePassage J V))
    (keeps : ∀ z x, passageBlock V z x * J = J * passageBlock (restrictProbePassage J V) z x) :
    NativePacketPassage cut false LC := by
  let U := restrictProbePassage J V
  let raw := AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides charge
  have same : (fun _ : Fin 1 => p 0) = p := funext fun i => congrArg p (Subsingleton.elim _ _)
  let crossed := raw.castWordsAndCurrents rfl rfl (congrArg (Fin.append 0) same)
    (congrArg (fun z => Fin.append z 0) same)
  let input := MarkedRectangularOperator.parallel control.wire cut.projector
  let s := Units.mk0 (q : P.field.K) ((map_ne_zero embed).mp
      (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr order.ne'))
  let i₀ := orderedProductChart H K
  let o₀ := orderedProductChart K H
  let i₁ := orderedProductChart H cut.chart
  let o₁ := orderedProductChart cut.chart H
  have iIso : i₀ᴴ * i₀ = 1 := orderedProductChart_isometry _ _
    (physicalPinChart_isometry _) (physicalPinChart_isometry _)
  have inChart : i₀ * (IdHost ⊗ₖ J) = i₁ := by
    change orderedProductChart H K * (IdHost ⊗ₖ J) = orderedProductChart H cut.chart
    first | rw [chart,← physicalPinChart_returnAppendPins] | (rw [chart]; dsimp only; rw [← physicalPinChart_returnAppendPins])
    simpa only [Matrix.mul_one] using (orderedProductChart_numbered leftPins rightPins IdHost J).symm
  have outChart : o₀ * (J ⊗ₖ IdHost) = o₁ := by
    change orderedProductChart K H * (J ⊗ₖ IdHost) = orderedProductChart cut.chart H
    first | rw [chart,← physicalPinChart_returnAppendPins] | (rw [chart]; dsimp only; rw [← physicalPinChart_returnAppendPins])
    simpa only [Matrix.mul_one] using (orderedProductChart_numbered rightPins leftPins J IdHost).symm
  have full : crossed.table.map embed = embed (s : P.field.K) • (o₀ * V * i₀ᴴ) := by
    dsimp only [crossed,raw]
    rw [table_castWordsAndCurrents,table_map_leftChargedCycle embed a b leftDivides rightDivides charge torsion unit]
    change _ = embed (q : P.field.K) • (o₀ * V * i₀ᴴ)
    rw [map_natCast,Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr order.ne'),one_smul]
  have act : crossed.table.map embed * i₁ = embed (s : P.field.K) • (o₁ * U) := by
    have natural := (matrixCarrierNaturality_iff_block U V J).mpr keeps
    rw [full,Matrix.smul_mul,← inChart]
    congr 1
    calc
      _ = o₀ * (V * ((i₀ᴴ * i₀) * (IdHost ⊗ₖ J))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iIso, Matrix.one_mul,natural,← Matrix.mul_assoc,outChart]
  have inputRead : input.table.map embed = embed ((control.wireScale : P.field.K) * cut.projectorScale) • (i₁ * i₁ᴴ) :=
    table_map_parallel_projection _ _ embed H cut.chart control.wireScale cut.projectorScale
      control.table_map_wireProjection cut.projectorRead
  exact {
    operator := U
    blocks := blocks
    placed := input.series crossed
    scale := (control.wireScale * cut.projectorScale) * s
    read := table_map_inputProjection input crossed embed i₁ o₁ U _ _ inputRead act }

end SymPlGH.TwoSorted.FieldReaderCycle
