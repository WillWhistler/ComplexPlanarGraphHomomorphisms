module

public import SymPlGH.Problem.NativeRight.NativeRightPowerGram
public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Core.PoweredSourceCubeRangeOverlap

/-!
# The left probe through the original right power range

Insert the same occupied right projector at both ends of the
charged four-cycle. Its block read is the original rank-one
ratio in the chosen right chart. The unnormalized table pays
the exact three field factors of its ordered composition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {q period copies : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)

local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "cur[" z "]" => (fun _ : Fin 1 => z)
local notation "negCur" => (-(copies : R.PortCurrent))
local notation "leftSite" => site[false]
local notation "rightSite" => site[true]
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Class" => FieldReaderClass (rightPowerConjugateRows (P := P) conj copies)

/-- Compose the same right range projection on both sides of
the actual four-cycle at the original negative current. -/
def placedRightPowerLeftPassage
    (wire : MarkedRectangularOperator R leftSite leftSite cur[0] cur[0])
    (a b : Fin period) (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : negCur.2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append cur[0] cur[negCur]) (Fin.append cur[negCur] cur[0]) :=
  let G := rightPowerGram R copies mirror
  let crossed := AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides grade
  ((wire.parallel G).series crossed).series (G.parallel wire)

variable (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))]

/-- The normalized four-cycle on the occupied right chart. -/
def rightPowerLeftMatrix (a b : Fin period) : Matrix (Class × Fin q) (Fin q × Class) ℂ :=
  transportCodePassage (fieldClassInclusion chart embed)ᴴ
    ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b)

omit [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))] in
/-- The coefficient of the physically compressed four-cycle is
the left ratio required by the source-cube verification. -/
theorem rightPowerLeftMatrix_block (a b : Fin period) (k z : Fin q) :
    let J := fieldClassInclusion chart embed
    let v := Jᴴ *ᵥ poweredLeftRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) z k
    passageBlock (rightPowerLeftMatrix embed conj chart a b) k z = (q : ℂ)⁻¹ • vecMulVec v (star v) := by
  intro J v
  unfold rightPowerLeftMatrix
  rw [transportCodePassage_block, Matrix.conjTranspose_conjTranspose]
  change Jᴴ * ((q : ℂ)⁻¹ • passageBlock (leftChargedCycleMatrix embed a b) k z) * J = _
  rw [leftChargedCycleMatrix_block,Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul]
  change _ = (q : ℂ)⁻¹ • vecMulVec (Jᴴ *ᵥ leftChargedCycleVector embed a b z k)
    (star (Jᴴ *ᵥ leftChargedCycleVector embed a b z k))
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]

/-- The literal range projectors and the original four-cycle
supply the full occupied passage table in its original marked
field. There is one probe wire and one projector at each end. -/
theorem placedRightPowerLeftPassage_table
    (wire : MarkedRectangularOperator R leftSite leftSite cur[0] cur[0])
    (a b : Fin period) (qPositive : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : negCur.2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (w : P.field.K) (wireRead : wire.table.map embed = embed w • (H * Hᴴ)) :
    let J := K * fieldClassInclusion chart embed
    let mass := (q : P.field.K) * (chart.width : P.field.K)
    (placedRightPowerLeftPassage wire a b leftDivides rightDivides grade mirror).table.map embed =
      embed ((mass*w) * (q : P.field.K) * (w*mass)) •
        (orderedProductChart J H * rightPowerLeftMatrix embed conj chart a b * (orderedProductChart H J)ᴴ) := by
  intro J mass
  let V := fieldClassInclusion chart embed
  let X := orderedProductChart H K
  let Y := orderedProductChart K H
  let X' := orderedProductChart H J
  let Y' := orderedProductChart J H
  let G := rightPowerGram R copies mirror
  let crossing := AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides grade
  let S := (q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b
  have xIso : Xᴴ * X = 1 := orderedProductChart_isometry _ _ (physicalPinChart_isometry _)
    (physicalPinChart_isometry _)
  have yIso : Yᴴ * Y = 1 := orderedProductChart_isometry _ _ (physicalPinChart_isometry _)
    (physicalPinChart_isometry _)
  have project : G.table.map embed = embed mass • (J * Jᴴ) :=
    rightPowerGram_fullTable embed conj compatible mirror edge left right copies chart
  have source : (wire.parallel G).table.map embed = embed (w*mass) • (X' * X'ᴴ) :=
    table_map_parallel_projection wire G embed H J w mass wireRead project
  have target : (G.parallel wire).table.map embed = embed (mass*w) • (Y' * Y'ᴴ) :=
    table_map_parallel_projection G wire embed J H mass w project wireRead
  have crossed : crossing.table.map embed = embed (q : P.field.K) • (Y * S * Xᴴ) := by
    rw [table_map_leftChargedCycle embed a b leftDivides rightDivides grade torsion unit, map_natCast]
    change _ = (q : ℂ) • (Y * ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b) * Xᴴ)
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr qPositive.ne'),one_smul]
  have inChart : X * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ V) = X' := by
    change orderedProductChart H K * (_ ⊗ₖ V) = _
    rw [← physicalPinChart_returnAppendPins]
    simpa only [Matrix.mul_one] using
      (orderedProductChart_numbered (leftColourEmbedding q q) (controlEmbedding q q)
        (1 : Matrix (Fin q) (Fin q) ℂ) V).symm
  have outChart : Y * (V ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = Y' := by
    change orderedProductChart K H * (V ⊗ₖ _) = _
    rw [← physicalPinChart_returnAppendPins]
    simpa only [Matrix.mul_one] using
      (orderedProductChart_numbered (controlEmbedding q q) (leftColourEmbedding q q) V
        (1 : Matrix (Fin q) (Fin q) ℂ)).symm
  have enter : Xᴴ * X' = (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ V := by
    rw [← inChart, ← Matrix.mul_assoc, xIso, Matrix.one_mul]
  have exit : Y'ᴴ * Y = Vᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [← outChart, Matrix.conjTranspose_mul, Matrix.mul_assoc, yIso, Matrix.mul_one,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  change (((wire.parallel G).series crossing).series (G.parallel wire)).table.map embed = _
  rw [table_map_series,table_map_series,source,target,crossed]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul,mul_assoc]
  congr 1
  · ring
  · calc
      _ = Y' * ((Y'ᴴ * Y) * S * (Xᴴ * X')) * X'ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [enter,exit]
        simp only [rightPowerLeftMatrix,transportCodePassage,Matrix.conjTranspose_conjTranspose,V,S,X',Y']

end SymPlGH.TwoSorted.FieldReaderCycle
