module

public import SymPlGH.Problem.Native.NativeSelectedFieldPacket

/-!
# The selected field range is kept by the mixed cable

The right passage of the selected field packet is the compression of the mixed cable of its two sources to
the field range. Every block of that cable keeps the field range: through the weighted anchor when the raw
four-port return is finite, through the single reader class otherwise. This is the step of
`exists_placedSelectedFieldPacket` that makes the compression a restriction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {q entry period : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)

local notation "P" => D.presentation
local notation "R" => D.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed
local notation "return_word" => fiveRailWord rightControl leftSite (Fin.append rightControl rightControl)
local notation "H" => Matrix.of (fun x y => embed (D.presentation.block x y))
local notation "host" => neutralChannelWord false

set_option maxHeartbeats 1250000 in
/-- **The mixed cable keeps the selected field range** (Lemma 14.13 and Section 14): under the hypotheses of
`exists_placedSelectedFieldPacket`, every block of the mixed cable of the two sources maps the range of
`fieldRangeInclusion` into itself. -/
theorem selectedField_keeps
    (leftControl : CheckerboardEncoderControl R false LC embed)
    (rightControl' : CheckerboardEncoderControl R true RC embed)
    {U : Type} (sources : U → Source) (a b : U) (aPower bPower : Fin period)
    (aSource : (sources a).matrix = leftPowerSourceMatrix embed aPower.val)
    (bSource : (sources b).matrix = leftPowerSourceMatrix embed bPower.val)
    (conj : (P).field.K →+* (P).field.K) (mirror : MarkedMirrorPlacement R)
    (mark : Fin (P).rightFields.length)
    (order : 0 < q) (entryPositive : 0 < entry) (periodPositive : 0 < period)
    (divides : entry ∣ period) (leftDivides : (R).leftOrder ∣ period) (rightDivides : (R).rightOrder ∣ period)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, (P).block x y ^ (mirror.period-1) = conj (D.presentation.block x y))
    (left : ∀ j x, (P).leftFields.get (mirror.leftLabel j) x = conj ((P).leftFields.get j x))
    (right : ∀ j y, (P).rightFields.get (mirror.rightLabel j) y = conj ((P).rightFields.get j y))
    (hadamard : (H).IsHadamard) (torsion : ∀ x y, (P).block x y ^ entry = 1)
    (aUnit : aPower.val.Coprime entry) (bUnit : bPower.val.Coprime entry)
    (charge : ℕ) (markCharge : (R).right_grade mark + charge ≡ 0 [MOD (R).rightOrder])
    (difference : aPower.val + charge ≡ bPower.val [MOD period]) (live : ∃ y, (P).rightFields.get mark y ≠ 0)
    (unitOnSupport : ∀ y, (P).rightFields.get mark y ≠ 0 → ‖embed ((P).rightFields.get mark y)‖ = 1)
    (finiteR : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite)
    (finiteL : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))]
    (returnFinite :
      (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite ∨
      Subsingleton (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))) :
    let rows := rightRequestedRows conj ((P).rightFields.get mark) aPower bPower
    let mass := Finset.card (Finset.filter (fun j : Fin q => (P).rightFields.get mark j ≠ 0) Finset.univ)
    ∀ j i (v : FieldReaderClass rows → ℂ), ∃ w,
      passageBlock (mixedProbePassage (checkerboardSourceCrossing (sources a).matrix)
        (checkerboardSourceCrossing (sources b).matrix)) j i *ᵥ (fieldRangeInclusion embed rows mass *ᵥ v) =
        fieldRangeInclusion embed rows mass *ᵥ w := by
  intro rows mass
  obtain ⟨grade,read,chart,cut,L,projector,pay,named,leftRead,gauge,ratios⟩ :=
    exists_placedSelectedFieldLeftPassage_withRatios leftControl conj mirror mark aPower bPower order entryPositive
      periodPositive divides leftDivides rightDivides compatible edge left right hadamard torsion aUnit bUnit
      charge markCharge difference live unitOnSupport finiteR finiteL
  let X := FieldReaderClass rows
  let classFinite : Fintype X := ‹Fintype (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))›
  let _ : Fintype X := classFinite
  let _ : Nonempty X := ⟨fieldReaderClass rows ⟨0,order⟩⟩
  have massPositive : 0 < mass := by
    obtain ⟨i,hi⟩ := live
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let A : Matrix (Fin q) (Fin q) (P).field.K := Matrix.of fun x y => (P).block x y ^ aPower.val
  let B : Matrix (Fin q) (Fin q) (P).field.K := Matrix.of fun x y => (P).block x y ^ bPower.val
  let f := (P).rightFields.get mark
  let _ : Fintype (FieldReaderClass (fieldCurrentHost conj A B f)) := classFinite
  have aRead : (sources a).matrix = A.map embed := aSource
  have bRead : (sources b).matrix = B.map embed := bSource
  have hA : (A.map embed).IsHadamard := aRead ▸ (sources a).hadamard
  have hB : (B.map embed).IsHadamard := bRead ▸ (sources b).hadamard
  let F := placedReader R aPower bPower periodPositive leftDivides rightDivides mark grade
  let J := fieldClassInclusion chart embed
  let V := fieldRangeInclusion embed rows mass
  let T := mixedProbePassage (checkerboardSourceCrossing (sources a).matrix) (checkerboardSourceCrossing (sources b).matrix)
  have keeps : ∀ j i (v : X → ℂ), ∃ w, passageBlock T j i *ᵥ (V *ᵥ v) = V *ᵥ w := by
    rcases returnFinite with finite | single
    · have norm := fieldSupport_mass embed f unitOnSupport
      have qLive : (q : (P).field.K) ≠ 0 :=
        (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr order.ne')
      have intertwines : let anchor := fieldWeightedAnchor (mass := mass) A B f
          ∀ k i, passageBlock (checkerboardSourceCrossing (sources a).matrix) k i * anchor =
            anchor * passageBlock (checkerboardSourceCrossing (sources b).matrix) k i := by
        intro anchor k i
        rw [aRead,bRead]
        exact nativeFieldWeightedAnchor_intertwines conj A B f F mirror chart compatible edge left right
          (q : (P).field.K) qLive read order massPositive hA hB norm finite k i
      exact fieldSourceCable_keeps_of_weightedAnchor conj A B f F mirror leftControl rightControl'
        (sources a) (sources b) aRead bRead chart order massPositive compatible edge left right read live
        intertwines finite
    · let _ : Subsingleton (FieldReaderClass (fieldCurrentHost conj A B f)) := single
      simp only [T,aRead,bRead]
      exact fieldRange_keeps_of_oneClass conj A B f chart compatible order hA hB
  exact keeps

end SymPlGH.TwoSorted.FramedProductData
