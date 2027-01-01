module

public import SymPlGH.Problem.Native.NativeSelectedFieldLeftPassage
public import SymPlGH.Problem.NativeField.NativeFieldRightPassage
public import SymPlGH.Problem.NativeField.NativeFieldSourceCube
public import SymPlGH.Problem.Field.FieldCubeRightSaturation
public import SymPlGH.Problem.Field.FieldOneClassPassage
public import SymPlGH.Problem.NativeField.NativeFieldWeightedAnchor

/-!
# The original marked field packet

The selected original label fixes the reader, its charged projector
and the unaltered field coefficients. The original powers at both
ends determine the two passages and their source-changing cube.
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

/-- A named original field has both paid passages on its literal
charged cut and the prescribed source cube. The right range uses
finite raw type of the four-port return, or a single reader class. -/
theorem exists_placedSelectedFieldPacket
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
    (finiteCube : (ResidueBoundaryGadget.rays R (operatorContour return_word return_word)).Finite)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))]
    (returnFinite :
      (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite ∨
      Subsingleton (FieldReaderClass (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))) :
    let rows := rightRequestedRows conj ((P).rightFields.get mark) aPower bPower
    let mass := Finset.card (Finset.filter (fun j : Fin q => (P).rightFields.get mark j ≠ 0) Finset.univ)
    ∃ grade : fieldDegree aPower bPower % period ≡ (R).right_grade mark [MOD (R).rightOrder],
    ∃ chart : FieldReaderClassChart conj rows mass,
    ∃ Y : NativeMarkedSourcePacket sources a b rightControl (-(inputCurrent R aPower bPower)) (FieldReaderClass rows),
      Y.cut.projector = placedReaderGram (placedReader R aPower bPower periodPositive leftDivides rightDivides mark
          grade) mirror ∧
      (Y.cut.projectorScale : (P).field.K) = (q : (P).field.K)^2 *
          ((mass : (P).field.K) * (chart.width : (P).field.K)) ∧
      Y.cut.chart = K * fieldClassInclusion chart embed ∧ Y.cut.gauge = 1 ∧
      Y.left.operator = restrictProbePassage (fieldClassInclusion chart embed)
        ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed aPower bPower) ∧
      Y.right.operator = restrictProbePassage (fieldRangeInclusion embed rows mass)
        (mixedProbePassage (checkerboardSourceCrossing (sources a).matrix)
            (checkerboardSourceCrossing (sources b).matrix)) ∧
      (Y.right.scale : (P).field.K) = (((q : (P).field.K) * rightControl'.wireScale) *
        ((leftControl.wireScale ^ 2 * (sources a).scale * (sources b).scale) * (rightControl'.wireScale * q))) *
          ((mass : (P).field.K) * (chart.width : (P).field.K)) ∧
      ∀ l y, passageBlock Y.right.operator l y *ᵥ poweredRightVerification (fieldClassInclusion chart embed) y =
        if l = y then poweredRightVerification (fieldClassInclusion chart embed) y else 0 := by
  intro rows mass
  obtain ⟨grade,read,chart,cut,L,projector,pay,named,leftRead,gauge,ratios⟩ :=
    exists_placedSelectedFieldLeftPassage_withRatios leftControl conj mirror mark aPower bPower order entryPositive
      periodPositive divides leftDivides rightDivides compatible edge left right hadamard torsion aUnit bUnit
      charge markCharge difference live unitOnSupport finiteR finiteL
  let X := FieldReaderClass rows
  let classFinite : Fintype X := ‹Fintype (FieldReaderClass
      (rightRequestedRows conj ((P).rightFields.get mark) aPower bPower))›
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
  let T := mixedProbePassage (checkerboardSourceCrossing (sources a).matrix) (checkerboardSourceCrossing
      (sources b).matrix)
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
  let W := placedFieldRightPassage (conj := conj) cut leftControl rightControl' (sources a) (sources b)
    order F mirror chart massPositive named compatible edge left right read keeps
  have Lblock (k z : Fin q) :
      let v := Jᴴ *ᵥ poweredLeftRatio (sources a).matrix (sources b).matrix z k
      passageBlock L.operator k z = (q : ℂ)⁻¹ • vecMulVec v (star v) := by
    rw [aSource, bSource,leftRead,restrictProbePassage_block]
    change Jᴴ * ((q : ℂ)⁻¹ • passageBlock (leftChargedCycleMatrix embed aPower bPower) k z) * J = _
    rw [leftChargedCycleMatrix_block,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
    rfl
  have Wcopy (l y : Fin q) : passageBlock W.operator l y *ᵥ poweredRightVerification J y =
      if l = y then poweredRightVerification J y else 0 := by
    let basis (u : X) : ℂ := if u = fieldReaderClass rows y then 1 else 0
    let s := star ((Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * embed (fieldReaderPhase conj rows mass y))
    have basisRead : poweredRightVerification J y = s • basis := by
      rw [poweredRightVerification_fieldClass conj chart y]
      funext u
      change (if u = fieldReaderClass rows y then s else 0) = s * (if u = fieldReaderClass rows y then 1 else 0)
      by_cases same : u = fieldReaderClass rows y <;> simp [same]
    have copied : passageBlock W.operator l y *ᵥ basis = if l = y then basis else 0 := by
      change passageBlock (restrictProbePassage V T) l y *ᵥ basis = _
      simp only [T,aRead,bRead]
      exact fieldRangeRightPassage_copiedColumn conj A B f chart compatible order massPositive hA hB y l
    rw [basisRead,Matrix.mulVec_smul,copied]
    split_ifs <;> simp only [smul_zero]
  have retained (z : Fin q) : ∃ x, (J * Jᴴ) *ᵥ poweredLeftRatio (sources a).matrix (sources b).matrix x z =
      poweredLeftRatio (sources a).matrix (sources b).matrix x z := by
    rw [aSource,bSource]
    let _ : Fintype (FieldReaderClass (mixedRows conj mark aPower bPower)) := classFinite
    exact exists_fieldClassInclusion_retainedRatio_at_output conj mark aPower bPower chart compatible order hA hB live z
  have resolved (x z : Fin q) :
      let v := poweredLeftRatio (sources a).matrix (sources b).matrix x z
      (J * Jᴴ) *ᵥ v = v ∨ (J * Jᴴ) *ᵥ v = 0 := by
    simpa only [aSource,bSource] using ratios x z
  let Y : NativeMarkedSourcePacket sources a b rightControl (-(inputCurrent R aPower bPower)) X :=
    ⟨cut,L,W,D.nativeFieldSourceCube_of_markedPassages order cut leftControl rightControl' (sources a) (sources b)
      L W J (fieldClassInclusion_isometry chart embed compatible) Lblock Wcopy resolved retained finiteCube⟩
  exact ⟨grade,chart,Y,projector,pay,named,gauge,leftRead,rfl,rfl,Wcopy⟩

end SymPlGH.TwoSorted.FramedProductData
