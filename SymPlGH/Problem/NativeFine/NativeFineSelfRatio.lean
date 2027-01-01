module

public import SymPlGH.Core.PoweredSelfRatioAnchor
public import SymPlGH.Problem.Native.NativeGradedRightCarryFusion
public import SymPlGH.Problem.Native.NativePoweredSourceCrossing
public import SymPlGH.Problem.Native.NativeAnchoredProbeRange
public import SymPlGH.Problem.Native.NativeSupportedProbePassage

/-!
# The marked equal-source opposite passage on the neutral fine strand

The original four-cycle preserves the fine projection by the
two transparent units. Restricting it pays the original colour
count, one left wire, and one neutral right projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)

/-- Read the normalized opposite passage as the two original
power ratios, in its ordered full-colour chart. -/
theorem leftChargedCycle_normalizedBlock (embed : P.field.K →+* ℂ) (a b : Fin period) (z x : Fin q) :
    passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b) z x = (Fintype.card (Fin q) : ℂ)⁻¹ •
      vecMulVec (poweredLeftRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) x z)
        (star (poweredLeftRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) x z)) := by
  rw [Fintype.card_fin]
  rfl

/-- The marked four-cycle at equal labels has precisely zero
current at each port of the ordered opposite crossing. -/
def placedPoweredSelfRatioPassage (R : ResiduePalette P) (b : Fin period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite) 0 0 :=
  (AllBoundaryFourCycle.chargedPassage R b b leftDivides rightDivides (current := 0) (by simp)).castWordsAndCurrents
    rfl rfl (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)

/-- Read a single-source opposite crossing in its original shore
order, with its literal positive field multiplier. -/
theorem table_map_placedPoweredSelfRatioPassage (embed : P.field.K →+* ℂ)
    (b : Fin period) (qPositive : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1) :
    (placedPoweredSelfRatioPassage R b leftDivides rightDivides).table.map embed =
      embed (q : P.field.K) • (orderedProductChart K H *
        ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed b b) * (orderedProductChart H K)ᴴ) := by
  have neutral : (0 : R.PortCurrent).2 = (b.val : ZMod R.rightOrder) - (b.val : ZMod R.rightOrder) := by simp
  unfold placedPoweredSelfRatioPassage
  rw [table_castWordsAndCurrents, table_map_leftChargedCycle embed b b leftDivides rightDivides neutral torsion unit,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr qPositive.ne'), one_smul]

variable {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  [Nonempty (Fin q)] {embed : P.field.K →+* ℂ} {d : R.PortCurrent}

/-- On the original neutral fine chart, the equal-source crossing
has all COPY laws and the original uniform transparent state. -/
theorem exists_placedFineSelfRatioPassage
    (T : NativeCarryChart true R ⟨Sum.inr, Sum.inr_injective⟩ embed d J C)
    (b : Fin period) (bHadamard : (leftPowerSourceMatrix embed b.val).IsHadamard)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (wire : MarkedRectangularOperator R leftSite leftSite 0 0)
    (w : P.field.K) (wLive : w ≠ 0) (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, embed (P.block i j ^ (mirror.period-1)) = star (embed (P.block i j)))
    (left : ∀ m i, embed (P.leftFields.get (mirror.leftLabel m) i) = star (embed (P.leftFields.get m i)))
    (right : ∀ m j, embed (P.rightFields.get (mirror.rightLabel m) j) = star (embed (P.rightFields.get m j)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightSite rightSite)).Finite) :
    let V := T.neutralChart
    let S := restrictProbePassage V ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed b b)
    let s := (q : P.field.K) * (w * T.fineScale)
    ∃ G : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite) 0 0,
      s ≠ 0 ∧ G.table.map embed = embed s •
        (orderedProductChart (K*V) H * S * (orderedProductChart H (K*V))ᴴ) ∧
      CheckerboardBlockProjections S ∧
      (∀ z x, passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed b b) z x * V =
        V * passageBlock S z x) ∧
      ∀ i, passageBlock S i i *ᵥ (fun _ => 1) = (fun _ => 1) := by
  intro V S s
  have qPositive : 0 < q := by simpa only [Fintype.card_fin] using
    (Fintype.card_pos : 0 < Fintype.card (Fin q))
  let χ := (q : ℂ)⁻¹ • leftChargedCycleMatrix embed b b
  let B := leftPowerSourceMatrix embed b.val
  have read (z x : Fin q) : passageBlock χ z x = (Fintype.card (Fin q) : ℂ)⁻¹ •
      vecMulVec (poweredLeftRatio B B x z) (star (poweredLeftRatio B B x z)) := leftChargedCycle_normalizedBlock embed b b z x
  have fullLaws : CheckerboardBlockProjections χ :=
    powered_left_ratio_block_projections bHadamard bHadamard χ read
  have flip := poweredSelfRatioPassage_uniform B bHadamard χ read
  let η : Fin q → ℂ := fun _ => 1
  let ξ : J → ℂ := fun _ => 1
  let α := ((Real.sqrt (T.fineWidth : ℝ) : ℝ) : ℂ)⁻¹
  have live : η ≠ 0 := fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty (Fin q)›))
  have αLive : α ≠ 0 := by
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr T.finePositive))
  have lift : V *ᵥ ξ = α • η := phasedClassChart_neutral_uniform T.fine T.fineWidth
  have iso : Vᴴ * V = 1 := T.neutralChart_isometry
  have fixed : (V * Vᴴ) *ᵥ (V *ᵥ ξ) = V *ᵥ ξ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [lift, Matrix.mulVec_smul] at fixed
  have anchored : (V * Vᴴ) *ᵥ η = η := (smul_right_injective (M := Fin q → ℂ) αLive) fixed
  let G := placedPoweredSelfRatioPassage R b leftDivides rightDivides
  have readG := table_map_placedPoweredSelfRatioPassage embed b qPositive leftDivides rightDivides torsion unit
  have qLive : (q : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr qPositive.ne')
  have readQ : T.fineProj.table.map embed = embed T.fineScale • ((K*V) * (K*V)ᴴ) := T.fineRead
  have readQ' : T.fineProj.table.map embed = embed T.fineScale • (K * (V * Vᴴ) * Kᴴ) := by
    rw [readQ, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have kIso : Kᴴ * K = 1 := physicalPinChart_isometry _
  have hIso : Hᴴ * H = 1 := physicalPinChart_isometry _
  have keeps := keeps_of_placedAnchoredProbeRange K H kIso hIso V iso χ fullLaws.unitary.1 η live anchored
    flip fullLaws.rowSum T.fineProj wire G mirror embed conj compatible edge left right T.fineScale w (q : P.field.K)
    T.fineLive wLive qLive readQ' readWire readG finite
  have slide := restrictProbePassage_block_slide V iso χ keeps
  have paid := table_nativeSupportedProbePassage K H kIso hIso V χ slide
    wire T.fineProj G embed w T.fineScale q readWire readQ readG
  refine ⟨(wire.neutralParallel T.fineProj).series G,mul_ne_zero qLive (mul_ne_zero wLive T.fineLive),
    paid,fullLaws.restrictProbe V iso keeps,slide,?_⟩
  intro i
  change passageBlock S i i *ᵥ ξ = ξ
  rw [show S = restrictProbePassage V χ from rfl,restrictProbePassage_block,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,lift,Matrix.mulVec_smul,flip,ite_eq_left rfl,
    ← lift,Matrix.mulVec_mulVec,iso,Matrix.one_mulVec]

end SymPlGH.TwoSorted.FieldReaderCycle
