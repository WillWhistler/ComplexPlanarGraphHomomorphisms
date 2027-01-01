module

public import SymPlGH.Problem.NativeField.NativeFieldHostEnvelope
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# The right field passage on its original charged cut

Insert the literal reader on the input, pass the probe through the
two original rails, and return by the reader's genuine mate. The
two real normalization roots together give an integer field factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {mass : ℕ}
  {conj : P.field.K →+* P.field.K} {rows : Fin q → Fin q × Fin q → P.field.K}
  [Fintype (FieldReaderClass rows)]

local notation "embed" => P.field.complexEmbedding
local notation "X" => FieldReaderClass rows
local notation "LC" => leftFieldHostColours q
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "host" => neutralChannelWord false
local notation "H" => physicalPinChart (physicalChannelNumbering LC)
local notation "K" => physicalPinChart (singleHostNumbering RC)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed
local notation "V" => fieldRangeInclusion embed rows mass

/-- The placed mixed cable compresses onto the same occupied right
field chart, provided its blocks keep the individual matrix range. -/
def placedFieldRightPassage (cut : NativePacketCut R embed rightControl (-p) X)
    (leftControl : CheckerboardEncoderControl R false LC embed)
    (rightWire : CheckerboardEncoderControl R true RC embed)
    (A B : Source) (order : 0 < q)
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0) (M : MarkedMirrorPlacement R)
    (chart : FieldReaderClassChart conj rows mass) (positive : 0 < mass)
    (chartRead : cut.chart = K * fieldClassInclusion chart embed)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, P.block i j ^ (M.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (M.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (M.rightLabel m) j = conj (P.rightFields.get m j))
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = (q : P.field.K) * rows y x)
    (keeps : ∀ j i (v : X → ℂ), ∃ w, passageBlock
      (mixedProbePassage (checkerboardSourceCrossing A.matrix) (checkerboardSourceCrossing B.matrix)) j i *ᵥ
      (V *ᵥ v) = V *ᵥ w) : NativePacketPassage cut true RC := by
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let T := mixedProbePassage (checkerboardSourceCrossing A.matrix) (checkerboardSourceCrossing B.matrix)
  let c := leftControl.wireScale ^ 2 * A.scale * B.scale
  have neutral {n m : ℕ} : Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left,Pi.zero_apply,Pi.zero_apply]
    · rw [Fin.append_right,Pi.zero_apply,Pi.zero_apply]
  let raw := Classical.choose (exists_placedFieldSourceCable leftControl A B)
  let cable := raw.castWordsAndCurrents rfl rfl (neutral (n := 1) (m := 2)).symm (neutral (n := 2) (m := 1)).symm
  have cableRead : cable.table.map embed = embed (c : P.field.K) •
      (orderedProductChart H K * T * (orderedProductChart K H)ᴴ) := by
    dsimp only [cable]
    rw [table_castWordsAndCurrents]
    exact Classical.choose_spec (exists_placedFieldSourceCable leftControl A B)
  let U := restrictProbePassage V T
  have iso := fieldRangeInclusion_isometry chart embed positive compatible
  let E := placedFieldHostEnvelope F M
  let adj := E.adjoint M
  let wire := rightWire.wire
  let w := rightWire.wireScale
  let root : ℂ := (Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ)
  let Id := (1 : Matrix (Fin q) (Fin q) ℂ)
  let qScale := Units.mk0 (q : P.field.K) ((map_ne_zero embed).mp (by
    rw [map_natCast]; exact Nat.cast_ne_zero.mpr order.ne'))
  let massScale := Units.mk0 ((mass : P.field.K) * (chart.width : P.field.K))
    ((map_ne_zero embed).mp (by
      simp only [map_mul,map_natCast]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr chart.width_pos.ne')))
  have eRead : E.table.map embed = embed (qScale : P.field.K) •
      (H * (root • V) * cut.chartᴴ) := by
    rw [chartRead]
    exact placedFieldHostEnvelope_table F M chart positive compatible edge left right read
  have realRoot : star root = root := by
    have massRoot : star (Real.sqrt (mass : ℝ) : ℂ) = (Real.sqrt (mass : ℝ) : ℂ) := Complex.conj_ofReal _
    have widthRoot : star (Real.sqrt (chart.width : ℝ) : ℂ) = (Real.sqrt (chart.width : ℝ) : ℂ) := Complex.conj_ofReal _
    dsimp only [root]
    rw [star_mul,massRoot,widthRoot,mul_comm]
  have adjRead : adj.table.map embed = embed (qScale : P.field.K) •
      (cut.chart * (root • Vᴴ) * Hᴴ) := by
    dsimp only [adj]
    rw [table_map_adjoint E M embed (fun i j => (congrArg embed (edge i j)).trans (compatible _))
      (fun m i => (congrArg embed (left m i)).trans (compatible _))
      (fun m j => (congrArg embed (right m j)).trans (compatible _)),eRead]
    simp only [qScale,Units.val_mk0,map_natCast,star_natCast,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,realRoot,Matrix.mul_assoc]
  have wireRead : wire.table.map embed = embed (w : P.field.K) • (K * Id * Kᴴ) := by
    simpa only [wire,w,Id,Matrix.mul_one] using rightWire.table_map_wireProjection
  have first := table_map_parallel_supported wire E embed K K cut.chart H Id (root • V)
    w qScale wireRead eRead
  have last := table_map_parallel_supported adj wire embed H cut.chart K K (root • Vᴴ) Id
    qScale w adjRead wireRead
  let entry := orderedProductChart K cut.chart
  let exit := orderedProductChart cut.chart K
  let into := orderedProductChart K H
  let outof := orderedProductChart H K
  have kIso : Kᴴ * K = 1 := physicalPinChart_isometry (singleHostNumbering RC)
  have hIso : Hᴴ * H = 1 := physicalPinChart_isometry (physicalChannelNumbering LC)
  have intoIso : intoᴴ * into = 1 := orderedProductChart_isometry K H kIso hIso
  have outofIso : outofᴴ * outof = 1 := orderedProductChart_isometry H K hIso kIso
  let s₁ : P.field.K := (w : P.field.K) * (qScale : P.field.K)
  let s₂ : P.field.K := (c : P.field.K) * s₁
  let s₃ : P.field.K := (qScale : P.field.K) * (w : P.field.K)
  let firstOp := Id ⊗ₖ (root • V)
  let lastOp := (root • Vᴴ) ⊗ₖ Id
  let openLeg := MarkedRectangularOperator.parallel wire E
  let closeLeg := MarkedRectangularOperator.parallel adj wire
  let front := openLeg.series cable
  let assembled := front.series closeLeg
  have middle : front.table.map embed = embed s₂ • (outof * (T * firstOp) * entryᴴ) := by
    exact table_map_series_supported openLeg cable embed entry into outof firstOp T s₁ c
      intoIso first cableRead
  have whole : assembled.table.map embed = embed (s₃ * s₂) • (exit * (lastOp * (T * firstOp)) * entryᴴ) := by
    exact table_map_series_supported front closeLeg embed entry outof exit (T * firstOp) lastOp
      s₂ s₃ outofIso middle last
  have payment : root * root = embed (massScale : P.field.K) := by
    have square (n : ℕ) : (Real.sqrt (n : ℝ) : ℂ)^2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
    calc
      _ = (Real.sqrt (mass : ℝ) : ℂ)^2 * (Real.sqrt (chart.width : ℝ) : ℂ)^2 := by
        dsimp only [root]
        ring
      _ = _ := by simp only [square,massScale,Units.val_mk0,map_mul,map_natCast]
  have compression : (Vᴴ ⊗ₖ Id) * (T * (Id ⊗ₖ V)) = U := by
    dsimp only [U]
    rw [restrictProbePassage_eq_compression,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_assoc]
  refine {
    operator := U
    blocks := (mixedProbePassage_blocks _ _ (checkerboardSourceCrossing_blocks A.hadamard)
      (checkerboardSourceCrossing_blocks B.hadamard)).restrictProbe V iso keeps
    placed := assembled
    scale := ((qScale*w) * (c*(w*qScale))) * massScale
    read := ?_ }
  change _ = embed (↑(((qScale*w) * (c*(w*qScale))) * massScale) : P.field.K) • (exit * U * entryᴴ)
  rw [whole]
  dsimp only [firstOp,lastOp,s₃,s₂,s₁]
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    payment,compression,Units.val_mul,← map_mul]

end SymPlGH.TwoSorted.FieldReaderCycle
