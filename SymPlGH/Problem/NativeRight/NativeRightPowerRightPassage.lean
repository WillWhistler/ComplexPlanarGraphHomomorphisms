module

public import SymPlGH.Problem.NativeRight.NativeRightChargedCycle
public import SymPlGH.Problem.NativeRight.NativeRightPowerGram
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# The right probe through the original right power range

The original powered bundle takes the selected negative right
range to the positive left shore. After the actual reflected
four-cycle, its genuine adjoint returns to the same occupied
right chart. Both places retain their exact field multipliers.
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
local notation "rightSite" => site[true]
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Class" => FieldReaderClass (rightPowerConjugateRows (P := P) conj copies)

/-- A projected source bundle, its rotated right-probe crossing,
and its genuine adjoint make the right passage on the original cut. -/
def placedRightPowerRightPassage
    (wire : MarkedRectangularOperator R rightSite rightSite cur[0] cur[0])
    (a b : Fin period) (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : negCur.1 = (b.val : ZMod R.leftOrder) - (a.val : ZMod R.leftOrder))
    (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append rightSite rightSite) (Fin.append rightSite rightSite)
      (Fin.append cur[0] cur[negCur]) (Fin.append cur[negCur] cur[0]) :=
  let E := (rightPowerGram R copies mirror).series (markedSourceTurnBundle R copies)
  let cross := placedRightChargedCycle a b leftDivides rightDivides grade mirror
  ((wire.parallel E).series cross).series ((E.adjoint mirror).parallel wire)

variable (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))]

/-- The reflected passage transported to the right power chart,
with the extra denominator of the normalized bundle. -/
def rightPowerRightMatrix (a b : Fin period) : Matrix (Class × Fin q) (Fin q × Class) ℂ :=
  ((q : ℂ)^2 * (chart.width : ℂ))⁻¹ • transportCodePassage
    (leftPowerSourceMatrix embed copies * fieldClassInclusion chart embed)ᴴ (rightChargedCycleMatrix embed a b)

omit [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))] in
/-- The original right ratio first crosses the adjoint bundle
and then takes coordinates in the occupied right chart. -/
theorem rightPowerRightMatrix_block (a b : Fin period) (l w : Fin q) :
    let J := fieldClassInclusion chart embed
    let D := leftPowerSourceMatrix embed copies
    let v := Jᴴ *ᵥ (Dᴴ *ᵥ poweredRightRatio (leftPowerSourceMatrix embed a.val)
      (leftPowerSourceMatrix embed b.val) w l)
    passageBlock (rightPowerRightMatrix embed conj chart a b) l w =
      ((q : ℂ)^2 * (chart.width : ℂ))⁻¹ • vecMulVec v (star v) := by
  intro J D v
  let u := poweredRightRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) w l
  change ((q : ℂ)^2 * (chart.width : ℂ))⁻¹ • passageBlock
    (transportCodePassage (D*J)ᴴ (rightChargedCycleMatrix embed a b)) l w = _
  rw [transportCodePassage_block,Matrix.conjTranspose_conjTranspose,rightChargedCycleMatrix_block,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  change _ = ((q : ℂ)^2 * (chart.width : ℂ))⁻¹ • vecMulVec (Jᴴ *ᵥ (Dᴴ *ᵥ u)) (star (Jᴴ *ᵥ (Dᴴ *ᵥ u)))
  rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- The full marked right passage has the normalized table at
the same occupied chart used for the original left passage. -/
theorem placedRightPowerRightPassage_table
    (wire : MarkedRectangularOperator R rightSite rightSite cur[0] cur[0])
    (a b : Fin period) (qPositive : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : negCur.1 = (b.val : ZMod R.leftOrder) - (a.val : ZMod R.leftOrder))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (w : P.field.K) (wireRead : wire.table.map embed = embed w • (K * Kᴴ)) :
    let J := K * fieldClassInclusion chart embed
    let mass := (q : P.field.K) * (chart.width : P.field.K)
    let den := (q : P.field.K)^2 * (chart.width : P.field.K)
    (placedRightPowerRightPassage wire a b leftDivides rightDivides grade mirror).table.map embed =
      embed ((mass*w) * (w*mass) * den) •
        (orderedProductChart J K * rightPowerRightMatrix embed conj chart a b * (orderedProductChart K J)ᴴ) := by
  intro J mass den
  let V := fieldClassInclusion chart embed
  let D := leftPowerSourceMatrix embed copies
  let E := (rightPowerGram R copies mirror).series (markedSourceTurnBundle R copies)
  let cross := placedRightChargedCycle a b leftDivides rightDivides grade mirror
  let S := rightChargedCycleMatrix embed a b
  let Id := (1 : Matrix (Fin q) (Fin q) ℂ)
  have leftIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have rightIso := physicalPinChart_isometry (controlEmbedding q q)
  have readE : E.table.map embed = embed mass • (H * (D*V) * Jᴴ) := by
    dsimp only [E]
    rw [table_map_series,table_map_markedSourceTurnBundle,
      rightPowerGram_fullTable embed conj compatible mirror edge left right copies chart,Matrix.mul_smul]
    congr 1
    change _ * (J * Jᴴ) = _
    have seam : Kᴴ * J = V := by
      change Kᴴ * (K * V) = _
      rw [← Matrix.mul_assoc,rightIso,Matrix.one_mul]
    calc
      _ = H * D * (Kᴴ * J) * Jᴴ := by simp only [D,Matrix.mul_assoc]
      _ = _ := by rw [seam,Matrix.mul_assoc H]
  have readAdj : (E.adjoint mirror).table.map embed = embed mass • (J * (D*V)ᴴ * Hᴴ) := by
    rw [table_map_adjoint E mirror embed (fun x y => (congrArg embed (edge x y)).trans (compatible _))
      (fun m x => (congrArg embed (left m x)).trans (compatible _))
      (fun m y => (congrArg embed (right m y)).trans (compatible _)),readE]
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      mass,map_mul,map_natCast,star_mul,star_natCast,Matrix.mul_assoc]
    rw [mul_comm (chart.width : ℂ) (q : ℂ)]
  have source : (wire.parallel E).table.map embed = embed (w*mass) •
      (orderedProductChart K H * (Id ⊗ₖ (D*V)) * (orderedProductChart K J)ᴴ) :=
    table_map_parallel_supported wire E embed K K J H Id _ w mass (by simpa only [Id,Matrix.mul_one] using wireRead) readE
  have target : ((E.adjoint mirror).parallel wire).table.map embed = embed (mass*w) •
      (orderedProductChart J K * ((D*V)ᴴ ⊗ₖ Id) * (orderedProductChart H K)ᴴ) :=
    table_map_parallel_supported (E.adjoint mirror) wire embed H J K K _ Id mass w readAdj
      (by simpa only [Id,Matrix.mul_one] using wireRead)
  have crossRead : cross.table.map embed = embed 1 •
      (orderedProductChart H K * S * (orderedProductChart K H)ᴴ) := by
    simpa only [cross,S,map_one,one_smul] using
      table_map_rightChargedCycle embed conj a b leftDivides rightDivides grade mirror compatible edge left right torsion unit
  have sewn := table_map_series_supported (wire.parallel E) cross embed (orderedProductChart K J)
    (orderedProductChart K H) (orderedProductChart H K) (Id ⊗ₖ (D*V)) S (w*mass) 1
    (orderedProductChart_isometry _ _ rightIso leftIso) source crossRead
  have both := table_map_series_supported ((wire.parallel E).series cross) ((E.adjoint mirror).parallel wire)
    embed (orderedProductChart K J) (orderedProductChart H K) (orderedProductChart J K)
    (S * (Id ⊗ₖ (D*V))) ((D*V)ᴴ ⊗ₖ Id) (1*(w*mass)) (mass*w)
    (orderedProductChart_isometry _ _ leftIso rightIso) sewn target
  rw [one_mul, ← Matrix.mul_assoc ((D*V)ᴴ ⊗ₖ Id)] at both
  change (((wire.parallel E).series cross).series ((E.adjoint mirror).parallel wire)).table.map embed = _
  rw [both]
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qPositive.ne'
  have widthLive : (chart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
  simp only [rightPowerRightMatrix,transportCodePassage,D,V,S,Id,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,map_mul,den,map_pow,map_natCast]
  rw [mul_assoc _ ((q : ℂ)^2 * (chart.width : ℂ)),mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ qLive) widthLive),mul_one]

end SymPlGH.TwoSorted.FieldReaderCycle
