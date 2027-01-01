module

public import SymPlGH.Problem.NativeRight.NativeRightCarryChart
public import SymPlGH.Problem.NativeRight.NativeRightPowerMarkedMatch
public import SymPlGH.Problem.Native.NativeReverseEndCoarse

/-!
# An original neutral right passage from the fundamental square

The mate and the original paid square passage cross the two
opposite charged wires of the matrix cable. Its diagonal is
the neutral fine range with the same class labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (fine : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj 2) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj 2))]

local notation "label" => fieldReaderClass (rightPowerConjugateRows (P := P) conj 2)
local notation "site" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append site site
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Power[" k "]" => leftPowerSourceMatrix embed k

/-- The original fundamental paid crossing yields a neutral
fine passage with both COPY laws, both unit flips, and all
matched columns on the original fine class marks. -/
theorem exists_markedRightFineOwnPassage
    (a b : Fin period) (source : a.val ≡ 2 + b.val [MOD period]) (positive : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (unit : ∀ i j, star (embed (P.block i j)) * embed (P.block i j) = 1)
    (aHadamard : (Power[a.val]).IsHadamard) (bHadamard : (Power[b.val]).IsHadamard)
    (ratio :
      let J := fieldClassInclusion fine embed
      let I := ((Real.sqrt ((q : ℝ) * (fine.width : ℝ)) : ℂ)⁻¹) • (Power[2] * J)
      PoweredRangeRatioSupports (Power[a.val]) (Power[b.val]) J I)
    (wire : MarkedRectangularOperator R site site p[0] p[0])
    (w : P.field.K) (wLive : w ≠ 0) (readWire : wire.table.map embed = embed w • (K * Kᴴ))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, P.block i j ^ (mirror.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (mirror.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (mirror.rightLabel m) j = conj (P.rightFields.get m j))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour two two)).Finite) :
    let V := K * phasedClassChart label fine.width (fun _ => 1)
    ∃ F : NativeProbeExchange R embed site site K V,
      F.exchange = reverseEndCoarsePassage (rightPowerRightMatrix embed conj fine a b) ∧
      ∀ y, F.exchange *ᵥ Pi.single (y,label y) 1 = Pi.single (label y,y) 1 := by
  intro V
  let anchor : Fin q := ⟨0,positive⟩
  have entryLive (j : Fin q) : P.block anchor j ≠ 0 := by
    intro zero
    have val := unit anchor j
    rw [zero,map_zero,mul_zero] at val
    exact zero_ne_one val
  let T := nativeRightCarryChart (half := 1) fine fine anchor entryLive compatible mirror edge left right
  let _ : Nonempty (Fin q) := ⟨anchor⟩
  obtain ⟨G,s,sLive,table,_,laws,matched⟩ := exists_placedMatchedRightPowerPassage embed conj fine a b source
    positive leftDivides rightDivides torsion unit aHadamard bHadamard ratio wire w wLive readWire
    mirror compatible edge left right
  have labelEq (y : Fin q) : T.parent (T.fine y) = label y :=
    rightCarryParent_fineOf (half := 1) fine y
  have sameCoarse : T.coarseChart = fieldClassInclusion fine embed :=
    nativeRightCarryChart_coarseChart (half := 1) fine fine anchor entryLive compatible mirror edge left right
  have middle : T.neutralCoarseChart = V := by
    change K * phasedClassChart (rightCarryParent P conj 1 ∘ label) fine.width (fun _ => 1) = _
    rw [show rightCarryParent P conj 1 ∘ label = label from funext labelEq]
  have tableHere : G.table.map embed = embed s •
      (orderedProductChart (K * T.coarseChart) K * rightPowerRightMatrix embed conj fine a b *
      (orderedProductChart K (K * T.coarseChart))ᴴ) := by rw [sameCoarse]; exact table
  have supply := T.exists_reverseEndCoarseExchange wire G mirror conj compatible edge left right
    (rightCarryColour_complete q q) (rightPowerRightMatrix embed conj fine a b) laws w s wLive sLive readWire tableHere finite
  rw [middle] at supply
  obtain ⟨F,readF,_,_,_,point,_⟩ := supply
  exact ⟨F,readF,fun y => point y (label y) (matched y)⟩

end SymPlGH.TwoSorted.FieldReaderCycle
