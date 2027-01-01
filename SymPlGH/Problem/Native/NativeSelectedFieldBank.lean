module

public import SymPlGH.Problem.Native.NativeSelectedFieldKeeps
public import SymPlGH.Problem.NativeField.NativeFieldBankCurrent

/-!
# The selected field current is a bank member

Under the hypotheses of `exists_placedSelectedFieldPacket`, the class range of the selected field lies in the carried
atom chart of a label of `Bank_L` (the conjugate field current, Lemma 14.13 and Section 14), and every block of
the mixed cable of the two sources keeps it (Lemma 14.13). These are the two facts that make the
compression of the cable by the
label chart restrict, on the class range, to the right passage of the field packet.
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
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed
local notation "H" => Matrix.of (fun x y => embed (D.presentation.block x y))
local notation "host" => neutralChannelWord false

set_option maxHeartbeats 1250000 in
/-- **The selected field current is a member of `Bank_L`** (Lemma 14.13 and Section 14): a label `x` of the bank
whose carried atom chart contains the class range of the selected field, and the mixed cable of the two sources
keeps that range. -/
theorem selectedField_bankMember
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
    {Cb : NativeUniformCodeModel R false LC embed} (DB : NativeBankShoreData Cb)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))]
    (returnFinite :
      (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite ∨
      Subsingleton (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))) :
    let rows := rightRequestedRows conj ((P).rightFields.get mark) aPower bPower
    let mass := Finset.card (Finset.filter (fun j : Fin q => (P).rightFields.get mark j ≠ 0) Finset.univ)
    ∃ x : DB.Label,
      Cb.carriedAtomProbeChart x.selected.representative DB.root *
          (Cb.carriedAtomProbeChart x.selected.representative DB.root)ᴴ * fieldRangeInclusion embed rows mass =
        fieldRangeInclusion embed rows mass ∧
      (∀ j i (v : FieldReaderClass rows → ℂ), ∃ w,
        passageBlock (mixedProbePassage (checkerboardSourceCrossing (sources a).matrix)
          (checkerboardSourceCrossing (sources b).matrix)) j i *ᵥ (fieldRangeInclusion embed rows mass *ᵥ v) =
          fieldRangeInclusion embed rows mass *ᵥ w) ∧
      (fieldRangeInclusion embed rows mass)ᴴ * fieldRangeInclusion embed rows mass = 1 ∧
      ∀ y j : Fin q, passageBlock (restrictProbePassage (fieldRangeInclusion embed rows mass)
          (mixedProbePassage (checkerboardSourceCrossing (sources a).matrix)
            (checkerboardSourceCrossing (sources b).matrix))) j y *ᵥ
          (fun c : FieldReaderClass rows => if c = fieldReaderClass rows y then (1 : ℂ) else 0) =
        if j = y then (fun c : FieldReaderClass rows => if c = fieldReaderClass rows y then (1 : ℂ) else 0) else 0 := by
  intro rows mass
  have keeps := D.selectedField_keeps leftControl rightControl' sources a b aPower bPower aSource bSource conj mirror
    mark order entryPositive periodPositive divides leftDivides rightDivides compatible edge left right hadamard
    torsion aUnit bUnit charge markCharge difference live unitOnSupport finiteR finiteL returnFinite
  obtain ⟨grade,read,chart,-⟩ :=
    exists_placedSelectedFieldLeftPassage_withRatios leftControl conj mirror mark aPower bPower order entryPositive
      periodPositive divides leftDivides rightDivides compatible edge left right hadamard torsion aUnit bUnit
      charge markCharge difference live unitOnSupport finiteR finiteL
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have massPositive : 0 < mass := by
    obtain ⟨i,hi⟩ := live
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let A : Matrix (Fin q) (Fin q) (P).field.K := Matrix.of fun x y => (P).block x y ^ aPower.val
  let B : Matrix (Fin q) (Fin q) (P).field.K := Matrix.of fun x y => (P).block x y ^ bPower.val
  let f := (P).rightFields.get mark
  have aRead : (sources a).matrix = A.map embed := aSource
  have bRead : (sources b).matrix = B.map embed := bSource
  have hA : (A.map embed).IsHadamard := aRead ▸ (sources a).hadamard
  have hB : (B.map embed).IsHadamard := bRead ▸ (sources b).hadamard
  have qLive : (q : (P).field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr order.ne')
  have norm := fieldSupport_mass embed f unitOnSupport
  obtain ⟨x, hx⟩ := DB.exists_fieldBankLabel _ mirror conj compatible edge left right A B f (q : (P).field.K) read
    qLive order massPositive hA hB norm
  let _ : Fintype (FieldReaderClass (fieldCurrentHost conj A B f)) :=
    ‹Fintype (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))›
  refine ⟨x, hx, keeps, fieldRangeInclusion_isometry chart embed massPositive compatible, fun y j => ?_⟩
  simp only [aRead, bRead]
  exact fieldRangeRightPassage_copiedColumn conj A B f chart compatible order massPositive hA hB y j

end SymPlGH.TwoSorted.FramedProductData
