module

public import SymPlGH.Problem.NativeField.NativeFieldHostEnvelope
public import SymPlGH.Problem.Native.NativeAnchoredProbeRange
public import SymPlGH.Problem.Field.FieldRangeWeightedAnchor
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# Preservation of the individual field range by its two sources

The original weighted kernel is a vector in the individual range.
When it intertwines the two source arrays, the actual host return
and the mixed cable give the required finite-ray marginal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {mass : ℕ}
  (conj : P.field.K →+* P.field.K) (A B : Matrix (Fin q) (Fin q) P.field.K)
  (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "LC" => leftFieldHostColours q
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "host" => neutralChannelWord false
local notation "H" => physicalPinChart (physicalChannelNumbering LC)
local notation "K" => physicalPinChart (singleHostNumbering RC)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed
local notation "rows" => fieldCurrentHost conj A B f
local notation "X" => FieldReaderClass rows
local notation "V" => fieldRangeInclusion embed rows mass

/-- The weighted anchor of a field in the original two source
coordinates is its pointwise square-modulus kernel. -/
def fieldWeightedAnchor : Matrix (Fin q) (Fin q) ℂ :=
  let U := fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f)
  Matrix.of fun x z => ((q : ℂ) / (mass : ℂ)) * (U x z * star (U x z))

/-- The original fixed-field placements force the mixed probe
to keep each block of the individual range. -/
theorem fieldSourceCable_keeps_of_weightedAnchor
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0) (M : MarkedMirrorPlacement R)
    (leftControl : CheckerboardEncoderControl R false LC embed)
    (rightControl' : CheckerboardEncoderControl R true RC embed)
    (S T : Source) (leftSource : S.matrix = A.map embed) (rightSource : T.matrix = B.map embed)
    (chart : FieldReaderClassChart conj rows mass) (order : 0 < q) (positive : 0 < mass)
    [Fintype X]
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, P.block i j ^ (M.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (M.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (M.rightLabel m) j = conj (P.rightFields.get m j))
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = (q : P.field.K) * rows y x)
    (live : ∃ i, f i ≠ 0)
    (intertwines : let a := fieldWeightedAnchor (mass := mass) A B f
      ∀ k i, passageBlock (checkerboardSourceCrossing S.matrix) k i * a =
        a * passageBlock (checkerboardSourceCrossing T.matrix) k i)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    let D := mixedProbePassage (checkerboardSourceCrossing S.matrix) (checkerboardSourceCrossing T.matrix)
    ∀ j i (v : X → ℂ), ∃ w, passageBlock D j i *ᵥ (V *ᵥ v) = V *ᵥ w := by
  intro D
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let a := fieldWeightedAnchor (mass := mass) A B f
  let Q := orderedFieldHostReturn F M
  let E := rightControl'.wire
  let z := (q : P.field.K)^2 * ((mass : P.field.K) * (chart.width : P.field.K))
  let s := leftControl.wireScale ^ 2 * S.scale * T.scale
  have zLive : z ≠ 0 := (map_ne_zero embed).mp (by
    simp only [z,map_mul,map_pow,map_natCast]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr order.ne'))
      (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr chart.width_pos.ne')))
  have aLive : entries a ≠ 0 := by
    intro zero
    let U := fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f)
    have leftUnit : (A.map embed).IsHadamard := leftSource ▸ S.hadamard
    have rightUnit : (B.map embed).IsHadamard := rightSource ▸ T.hadamard
    have scalarLive : (q : ℂ) / (mass : ℂ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr order.ne') (Nat.cast_ne_zero.mpr positive.ne')
    have gone (x z : Fin q) : U x z = 0 := by
      have e := congrFun zero (x,z)
      change ((q : ℂ) / (mass : ℂ)) * (U x z * star (U x z)) = 0 at e
      rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left scalarLive) with vanishes | vanishes
      · exact vanishes
      · exact star_eq_zero.mp vanishes
    obtain ⟨i,hi⟩ := live
    have sum := fieldCurrent_rowSum (A.map embed) (B.map embed) (embed ∘ f) rightUnit leftUnit i ⟨0,order⟩
    dsimp only [U] at gone
    simp only [fieldCurrent_apply,gone,mul_zero,zero_mul,Finset.sum_const_zero,Function.comp_apply] at sum
    exact (map_ne_zero embed).mpr hi sum.symm
  obtain ⟨v,hv⟩ := exists_fieldRangeWeightedAnchor embed conj compatible A B f order positive chart
  have follows : (V * Vᴴ) *ᵥ entries a = entries a := by
    change V *ᵥ v = entries a at hv
    rw [← hv,Matrix.mulVec_mulVec,Matrix.mul_assoc,fieldRangeInclusion_isometry chart embed positive compatible,
      Matrix.mul_one]
  have blocks := mixedProbePassage_blocks _ _ (checkerboardSourceCrossing_blocks S.hadamard)
    (checkerboardSourceCrossing_blocks T.hadamard)
  have flip := mixedProbePassage_intertwiningPoint (checkerboardSourceCrossing S.matrix)
    (checkerboardSourceCrossing T.matrix) a (checkerboardSourceCrossing_blocks T.hadamard) intertwines
  obtain ⟨G,readG⟩ := exists_placedFieldSourceCable leftControl S T
  exact keeps_of_placedAnchoredProbeRange H K (physicalPinChart_isometry _) (physicalPinChart_isometry _)
    V (fieldRangeInclusion_isometry chart embed positive compatible) D blocks.unitary.1 (entries a) aLive follows
    flip blocks.rowSum Q E G M embed conj compatible
    (fun i j => (congrArg embed (edge i j)).trans (compatible _))
    (fun m i => (congrArg embed (left m i)).trans (compatible _))
    (fun m j => (congrArg embed (right m j)).trans (compatible _))
    z rightControl'.wireScale s zLive rightControl'.wireScale.ne_zero s.ne_zero
    (orderedFieldHostReturn_table F M chart positive compatible edge left right read)
    rightControl'.table_map_wireProjection readG finite

end SymPlGH.TwoSorted.FieldReaderCycle
