module

public import SymPlGH.Problem.NativeField.NativeFieldProjectionCut
public import SymPlGH.Problem.NativeField.NativeFieldRatioRestriction
public import SymPlGH.Problem.Native.NativePlacedFieldLeftPassage
public import SymPlGH.Problem.NativeField.NativeFieldDecoderFactor
public import SymPlGH.Problem.Odd.OddStarHadamard

/-!
# The literal left passage of a selected original right field

The supplied label fixes the two charged reader arms and its
occupied Gram. Finite raw type selects the full mixed ratio action
on that range, with the original field payment retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope
open scoped Matrix Classical

variable {q entry period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (control : CheckerboardEncoderControl R false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) P.field.complexEmbedding)
  (conj : P.field.K →+* P.field.K) (mirror : MarkedMirrorPlacement R)
  (mark : Fin P.rightFields.length) (a b : Fin period)

local notation "embed" => P.field.complexEmbedding
local notation "fieldRows" => rightRequestedRows conj (P.rightFields.get mark) a b
local notation "mass" => Finset.card (Finset.filter (fun j : Fin q => P.rightFields.get mark j ≠ 0) Finset.univ)
local notation "H" => Matrix.of (fun x y => embed (P.block x y))
local notation "X" => FieldReaderClass fieldRows
local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)

include control in
/-- Obtain the original field cut and its actual left passage directly
from the selected literal label and its two prescribed source units,
including the full and absent ratio tests. -/
theorem exists_placedSelectedFieldLeftPassage_withRatios
    (order : 0 < q) (entryPositive : 0 < entry) (periodPositive : 0 < period)
    (divides : entry ∣ period) (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ j x, P.leftFields.get (mirror.leftLabel j) x = conj (P.leftFields.get j x))
    (right : ∀ j y, P.rightFields.get (mirror.rightLabel j) y = conj (P.rightFields.get j y))
    (hadamard : (H).IsHadamard) (torsion : ∀ x y, P.block x y ^ entry = 1)
    (aUnit : a.val.Coprime entry) (bUnit : b.val.Coprime entry)
    (charge : ℕ) (markCharge : R.right_grade mark + charge ≡ 0 [MOD R.rightOrder])
    (source : a.val + charge ≡ b.val [MOD period]) (live : ∃ y, P.rightFields.get mark y ≠ 0)
    (unitOnSupport : ∀ y, P.rightFields.get mark y ≠ 0 → ‖embed (P.rightFields.get mark y)‖ = 1)
    (finiteR : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite)
    (finiteL : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) [Fintype X] :
    ∃ grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder],
    (∀ y t, (placedReader R a b periodPositive leftDivides rightDivides mark grade).table
      (outputEmbedding q q t) (controlEmbedding q q y) = (q : P.field.K) * fieldRows y t) ∧
    ∃ chart : FieldReaderClassChart conj fieldRows mass,
    ∃ cut : NativePacketCut R embed rightControl (-(inputCurrent R a b)) X,
    ∃ L : NativePacketPassage cut false LC,
      cut.projector = placedReaderGram (placedReader R a b periodPositive leftDivides rightDivides mark grade) mirror ∧
      (cut.projectorScale : P.field.K) = (q : P.field.K)^2 * ((mass : P.field.K) * (chart.width : P.field.K)) ∧
      cut.chart = physicalPinChart (controlEmbedding q q) * fieldClassInclusion chart embed ∧
      L.operator = restrictProbePassage (fieldClassInclusion chart embed)
          ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b) ∧
      cut.gauge = 1 ∧
      (∀ x z, let J := fieldClassInclusion chart embed
        let v := poweredLeftRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) x z
        (J * Jᴴ) *ᵥ v = v ∨ (J * Jᴴ) *ᵥ v = 0) := by
  obtain ⟨grade,read,⟨rawChart⟩⟩ := exists_fieldClasses_of_coprimePowers order entry period charge entryPositive
    periodPositive divides leftDivides rightDivides embed conj compatible hadamard torsion mirror edge left right mark
    markCharge live unitOnSupport finiteR a b aUnit bUnit source
  let F := placedReader R a b periodPositive leftDivides rightDivides mark grade
  let chart : FieldReaderClassChart conj fieldRows mass := rawChart
  let _ : Fintype (FieldReaderClass (mixedRows conj mark a b)) := ‹Fintype X›
  have positive : 0 < mass := by
    obtain ⟨j,h⟩ := live
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let cut := placedFieldProjectionCut F mirror conj (rows :=
      fieldRows) chart order positive compatible edge left right read
  have phaseRoots (i j : Fin q) : (H) i j ^ entry = 1 := by
    change embed (P.block i j) ^ entry = 1
    rw [← map_pow,torsion,map_one]
  have fullTorsion (x y : Fin q) : P.block x y ^ period = 1 := by
    obtain ⟨m,h⟩ := divides
    rw [h,pow_mul,torsion,one_pow]
  have power (k : Fin period) (live : k.val.Coprime entry) : (leftPowerSourceMatrix embed k.val).IsHadamard := by
    have exactMatrix : leftPowerSourceMatrix embed k.val = Matrix.of fun i j => (H) i j ^ k.val := by
      ext x y
      exact map_pow embed (P.block x y) k.val
    rw [exactMatrix]
    exact hadamard_entrywisePower_of_coprime _ hadamard order entry k.val entryPositive live phaseRoots
  have unit (x y : Fin q) : star (embed (P.block x y)) * embed (P.block x y) = 1 :=
    Unitary.star_mul_self_of_mem (hadamard.apply_mem x y)
  have curr : ((-(inputCurrent R a b)) 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder) := by
    change -(-(controlDegree a b : ZMod R.rightOrder)) = _
    have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((controlDegree_modEq a b source).of_dvd rightDivides)
    rw [neg_neg,z]
    have shift := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (source.of_dvd rightDivides)
    rw [Nat.cast_add] at shift
    rw [← shift,add_sub_cancel_left]
  let pay : ℝ := (q : ℝ)^2 * ((mass : ℝ) * (chart.width : ℝ))
  have paymentLive : 0 < pay := mul_pos (pow_pos (Nat.cast_pos.mpr order) _)
    (mul_pos (Nat.cast_pos.mpr positive) (Nat.cast_pos.mpr chart.width_pos))
  have projection := placedFieldGram_numberedProjection F mirror conj (rows :=
      fieldRows) chart compatible edge left right read
  simp only [map_mul,map_pow,map_natCast] at projection
  have placed : let J := fieldClassInclusion chart embed
      (cut.projector.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
        (pay : ℂ) • (J * Jᴴ) := by
    change ((placedReaderGram F mirror).table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed = _
    simpa only [pay,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast] using projection
  obtain ⟨blocks,keeps⟩ := nativeFieldLeftPassage_of_frt cut.projector a b conj mark chart compatible
    order leftDivides rightDivides curr fullTorsion (power a aUnit) (power b bUnit) live pay paymentLive placed finiteL
  let W := placedMixedFieldLeftPassage cut control a b (fieldClassInclusion chart embed) rfl order
    leftDivides rightDivides curr fullTorsion unit blocks keeps
  have ratios := nativeFieldRatioSupport_of_frt cut.projector a b conj mark chart compatible
    order leftDivides rightDivides curr fullTorsion (power a aUnit) (power b bUnit) live pay paymentLive placed finiteL
  exact ⟨grade,read,chart,cut,W,rfl,rfl,rfl,rfl,rfl,ratios⟩

end SymPlGH.TwoSorted.FieldReaderCycle
