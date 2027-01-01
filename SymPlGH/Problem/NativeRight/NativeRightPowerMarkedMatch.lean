module

public import SymPlGH.Problem.NativeRight.NativeRightPowerClassMatch
public import SymPlGH.Core.PoweredSourceRestrictedBlocks

/-!
# The marked matched column of the right power passage

The normalized occupied charts identify the two power passages.
Their literal right crossing pays the two source bundle scales,
the two physical wire factors and the original normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q period copies : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))]

local notation "Class" => FieldReaderClass (rightPowerConjugateRows (P := P) conj copies)
local notation "site" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append site site
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "negCur" => (-(copies : R.PortCurrent))
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Power[" k "]" => leftPowerSourceMatrix embed k

/-- The original right crossing witnesses its own slot at each
named class, with exact payment at the original negative grade. -/
theorem exists_placedMatchedRightPowerPassage
    (a b : Fin period) (source : a.val ≡ copies + b.val [MOD period]) (positive : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (unit : ∀ i j, star (embed (P.block i j)) * embed (P.block i j) = 1)
    (aHadamard : (Power[a.val]).IsHadamard) (bHadamard : (Power[b.val]).IsHadamard)
    (ratio :
      let J := fieldClassInclusion chart embed
      let I := ((Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)⁻¹) • (Power[copies] * J)
      PoweredRangeRatioSupports (Power[a.val]) (Power[b.val]) J I)
    (wire : MarkedRectangularOperator R site site p[0] p[0])
    (w : P.field.K) (wLive : w ≠ 0) (readWire : wire.table.map embed = embed w • (K * Kᴴ))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, P.block i j ^ (mirror.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (mirror.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (mirror.rightLabel m) j = conj (P.rightFields.get m j)) :
    let U := K * fieldClassInclusion chart embed
    let L := rightPowerLeftMatrix embed conj chart a b
    let Q := rightPowerRightMatrix embed conj chart a b
    ∃ G : MarkedRectangularOperator R two two (Fin.append p[0] p[negCur]) (Fin.append p[negCur] p[0]),
      ∃ s : P.field.K, s ≠ 0 ∧
        G.table.map embed = embed s • (orderedProductChart U K * Q * (orderedProductChart K U)ᴴ) ∧
        CheckerboardBlockProjections L ∧ CheckerboardBlockProjections Q ∧
        ∀ i, Q *ᵥ Pi.single (i,fieldReaderClass (rightPowerConjugateRows (P := P) conj copies) i) 1 =
          Pi.single (fieldReaderClass (rightPowerConjugateRows (P := P) conj copies) i,i) 1 := by
  intro U L Q
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  let J := fieldClassInclusion chart embed
  let z := (Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)
  let I := z⁻¹ • (Power[copies] * J)
  have grade : negCur.1 = (b.val : ZMod R.leftOrder) - (a.val : ZMod R.leftOrder) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (source.of_dvd leftDivides)
    change (a.val : ZMod R.leftOrder) = (copies+b.val : ℕ) at h
    change -(copies : ZMod R.leftOrder) = _
    rw [h,Nat.cast_add]
    abel
  have qLive : (q : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr positive.ne')
  have tLive : (chart.width : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr chart.width_pos.ne')
  let mass := (q : P.field.K) * (chart.width : P.field.K)
  let den := (q : P.field.K)^2 * (chart.width : P.field.K)
  have mass_live : mass ≠ 0 := mul_ne_zero qLive tLive
  have denLive : den ≠ 0 := mul_ne_zero (pow_ne_zero _ qLive) tLive
  have scale : z*z = (Fintype.card (Fin q) : ℂ) * (chart.width : ℂ) := by
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = _
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_natCast,Fintype.card_fin]
  obtain ⟨jIso,iIso,_,_,_,_⟩ := rightPowerSourceMatrix_rangePair embed conj chart compatible positive
  have reads : PoweredRangePassageReads (Power[a.val]) (Power[b.val]) (Power[copies]) J chart.width L Q :=
    ⟨fun k u => by simpa only [Fintype.card_fin] using rightPowerLeftMatrix_block embed conj chart a b k u,
      fun k u => by simpa only [Fintype.card_fin] using rightPowerRightMatrix_block embed conj chart a b k u⟩
  obtain ⟨lBlocks,qBlocks⟩ := powered_range_block_projections aHadamard bHadamard J I chart.width
    z (Complex.conj_ofReal _) scale rfl jIso iIso ratio reads
  exact ⟨placedRightPowerRightPassage wire a b leftDivides rightDivides grade mirror,
    (mass*w) * (w*mass) * den, mul_ne_zero (mul_ne_zero (mul_ne_zero mass_live wLive)
      (mul_ne_zero wLive mass_live)) denLive,
    placedRightPowerRightPassage_table embed conj chart wire a b positive leftDivides rightDivides grade
      mirror compatible edge left right torsion unit w readWire,
    lBlocks,qBlocks,rightPowerRightMatrix_at_class embed conj chart a b source positive torsion compatible
      unit bHadamard lBlocks qBlocks⟩

end SymPlGH.TwoSorted.FieldReaderCycle
