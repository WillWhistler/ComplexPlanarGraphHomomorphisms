module

public import SymPlGH.Problem.NativeRight.NativeRightFineOwnPassage
public import SymPlGH.Problem.Native.NativePoweredFRTCubicalPassages
public import SymPlGH.Problem.Native.NativeHigherRightCarryCube
public import SymPlGH.Problem.Native.NativeCarryClassReaderOfPlacement
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSealedReturn
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables
public import SymPlGH.Problem.NativeRight.NativeRightClassProjection
public import SymPlGH.Problem.Native.NativeOppositeLeftClassProjection
public import SymPlGH.Problem.Native.NativeLeftFineClassCarryReader

/-!
# The marked higher right carry and reader on the original source

The two chosen source pairs give the fundamental neutral
passage and the higher charged passage. Whole finite type
controls their original power ranges. The placed higher cube
and class reader then use the same fine and charged coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.MarkedCheckerboardWrapper
open scoped Matrix Classical Kronecker

variable {q period phasePeriod half : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "p[" d "]" => (fun _ : Fin 1 => d)
local notation "two" => Fin.append rightSite rightSite
local notation "zeroCur" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "twoZero" => Fin.append zeroCur zeroCur
local notation "qCharge" => (-((2*half : ℕ) : D.residuePalette.PortCurrent))
local notation "qPairIn" => Fin.append p[0] p[qCharge]
local notation "qPairOut" => Fin.append p[qCharge] p[0]
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Power[" k "]" => leftPowerSourceMatrix read k
local notation "source[" k "]" => checkerboardSourceCrossing (Power[k])
local notation "leftColour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)

variable (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "coarseRows" => rightPowerConjugateRows (P := D.presentation) conj (2*half)
local notation "Fine" => FieldReaderClass fineRows
local notation "Coarse" => FieldReaderClass coarseRows
local notation "mirror" => rightControl.mirror

theorem rightCarryAnchor_ne_zero
    (hadamard : D.presentation.complexMatrix.IsHadamard) (i j : Fin q) :
    D.presentation.block i j ≠ 0 := by
  intro h
  have unit := Unitary.star_mul_self_of_mem (hadamard.apply_mem i j)
  change star (read (D.presentation.block i j)) * read (D.presentation.block i j) = 1 at unit
  rw [h,map_zero,mul_zero] at unit
  exact zero_ne_one unit

/-- The original two power returns on the right encoder control. -/
def rightCarryChartForControl
    (positive : 0 < q) (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj fineRows q)
    (coarse : FieldReaderClassChart conj coarseRows q)
    [Fintype Fine] [Fintype Coarse] :
    NativeCarryChart true pal (rightCarryColour q q) read qCharge Fine Coarse := by
    have edge (i j : Fin q) :
        D.presentation.block i j ^ (rightControl.mirror.period-1) = conj (D.presentation.block i j) :=
      (read).injective ((rightControl.edge i j).trans (rightControl.compatible (D.presentation.block i j)).symm)
    have left (m : Fin D.presentation.leftFields.length) (i : Fin q) :
        D.presentation.leftFields.get (rightControl.mirror.leftLabel m) i = conj (D.presentation.leftFields.get m i) :=
      (read).injective ((rightControl.left m i).trans
        (rightControl.compatible (D.presentation.leftFields.get m i)).symm)
    have right (m : Fin D.presentation.rightFields.length) (i : Fin q) :
        D.presentation.rightFields.get (rightControl.mirror.rightLabel m) i =
            conj (D.presentation.rightFields.get m i) :=
      (read).injective ((rightControl.right m i).trans
        (rightControl.compatible (D.presentation.rightFields.get m i)).symm)
    exact nativeRightCarryChart (R := pal) (embed := read) (half := half) fine coarse ⟨0,positive⟩
      (D.rightCarryAnchor_ne_zero hadamard ⟨0,positive⟩) rightControl.compatible mirror edge left right

/-- The original right carry has the prescribed two-source cube,
with exact placed own and opposite passages and a marked reader
at every original fine label. -/
theorem exists_nativeRightCarryCubeWithReader
    (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false leftColour
      D.presentation.field.complexEmbedding)
    (a b a₀ b₀ : Fin period)
    (source : a.val ≡ (2*half) + b.val [MOD period])
    (fundamental : a₀.val ≡ 2 + b₀.val [MOD period])
    (positive : 0 < q) (phasePositive : 0 < phasePeriod)
    (aUnit : a.val.Coprime phasePeriod) (bUnit : b.val.Coprime phasePeriod)
    (a₀Unit : a₀.val.Coprime phasePeriod) (b₀Unit : b₀.val.Coprime phasePeriod)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj fineRows q)
    (coarse : FieldReaderClassChart conj coarseRows q)
    [Fintype Fine] [Fintype Coarse]
    (finiteL : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => true)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite)
    (finitePower : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite)
    (finiteFine : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite) :
    let T := D.rightCarryChartForControl (half := half) rightControl positive hadamard fine coarse
    let W := K * T.carryChart
    let B := K * T.neutralChart
    let L := rightCarryPassage T.parent (read ∘ T.transition)
      (successiveCarrierPassage (rightPowerLeftMatrix read conj coarse a b)
        (restrictProbePassage T.neutralChart ((q : ℂ)⁻¹ • leftChargedCycleMatrix read b b)))
    let U := rightCarryPassage T.parent (read ∘ T.transition)
      (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
        (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀)))
    ∃ G : MarkedRectangularOperator pal (Fin.append leftSite rightSite)
        (Fin.append rightSite leftSite) qPairIn qPairOut,
      ∃ F : MarkedRectangularOperator pal two two qPairIn qPairOut,
        ∃ s g : D.presentation.field.K, s ≠ 0 ∧ g ≠ 0 ∧
          G.table.map read = read s • (orderedProductChart W H * L * (orderedProductChart H W)ᴴ) ∧
          F.table.map read = read g • (orderedProductChart W K * U * (orderedProductChart K W)ᴴ) ∧
          CheckerboardBlockProjections L ∧ CheckerboardBlockProjections U ∧
          L = restrictProbePassage T.carryChart ((q : ℂ)⁻¹ • leftChargedCycleMatrix read a b) ∧
          (∀ i, U *ᵥ Pi.single (i,T.fine i) 1 = Pi.single (T.fine i,i) 1) ∧
          CheckerboardBlockProjections (rightCarryClassPassage T.neutralChart U) ∧
          (∀ (leftFine : FieldReaderClassChart conj (leftPowerRows D.presentation 2) q)
            [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))],
            let V := phasedClassChart (fieldReaderClass (leftPowerRows D.presentation 2)) leftFine.width
              (fun _ => (1 : ℂ))
            let Q := V * Vᴴ
            L * (Q ⊗ₖ (1 : Matrix Fine Fine ℂ)) = ((1 : Matrix Fine Fine ℂ) ⊗ₖ Q) * L ∧
            LeftFineClassCarryReader T conj leftFine L G s mirror) ∧
          successiveCablePassage L U * (source[Fin.val a] ⊗ₖ (1 : Matrix Fine Fine ℂ)) =
            ((1 : Matrix Fine Fine ℂ) ⊗ₖ source[Fin.val b]) * successiveCablePassage U L ∧
          let V := T.placedClassPassage F mirror
          let scale := T.classPassageScale conj g
          scale ≠ 0 ∧ ∀ j : Fine,
            ((orderedProductChart W B)ᴴ * V.table.map read * orderedProductChart B W) *ᵥ Pi.single (j,j) 1 =
              read scale • Pi.single (j,j) 1 := by
  intro T W B L U
  let anchor : Fin q := ⟨0,positive⟩
  let _ : Nonempty (Fin q) := ⟨anchor⟩
  have e (i j : Fin q) : D.presentation.block i j ^ (rightControl.mirror.period-1) = conj (D.presentation.block i j) :=
    (read).injective ((rightControl.edge i j).trans (rightControl.compatible _).symm)
  have eL (m : Fin D.presentation.leftFields.length) (i : Fin q) :
      D.presentation.leftFields.get (rightControl.mirror.leftLabel m) i = conj (D.presentation.leftFields.get m i) :=
    (read).injective ((rightControl.left m i).trans (rightControl.compatible _).symm)
  have eR (m : Fin D.presentation.rightFields.length) (i : Fin q) :
      D.presentation.rightFields.get (rightControl.mirror.rightLabel m) i = conj (D.presentation.rightFields.get m i) :=
    (read).injective ((rightControl.right m i).trans (rightControl.compatible _).symm)
  have periodPositive : 0 < period := Nat.zero_le a.val |>.trans_lt a.isLt
  have phaseRoots (i j : Fin q) : D.presentation.complexMatrix i j ^ phasePeriod = 1 := by
    change read (D.presentation.block i j) ^ phasePeriod = 1
    rw [← map_pow, phaseTorsion, map_one]
  have powers (k : ℕ) (coprime : k.Coprime phasePeriod) : (Power[k]).IsHadamard := by
    have h : Power[k] = Matrix.of fun i j => D.presentation.complexMatrix i j ^ k := by
      ext i j
      exact map_pow read (D.presentation.block i j) k
    rw [h]
    exact hadamard_entrywisePower_of_coprime _ hadamard positive phasePeriod k phasePositive coprime phaseRoots
  have unit (i j : Fin q) : star (read (D.presentation.block i j)) * read (D.presentation.block i j) = 1 :=
    Unitary.star_mul_self_of_mem (hadamard.apply_mem i j)
  have highRatio := poweredRangeRatioSupports_of_frt coarse a.val b.val source periodPositive positive
    leftDivides rightDivides rightControl.compatible torsion phasePositive aUnit phaseTorsion hadamard
    mirror e eL eR finiteL finiteR
  have baseRatio := poweredRangeRatioSupports_of_frt fine a₀.val b₀.val fundamental periodPositive positive
    leftDivides rightDivides rightControl.compatible torsion phasePositive a₀Unit phaseTorsion hadamard
    mirror e eL eR finiteL finiteR
  have lRead : leftControl.wire.table.map read = read leftControl.wireScale • (H * Hᴴ) :=
    leftControl.table_map_wireProjection
  have rRead : rightControl.wire.table.map read = read rightControl.wireScale • (K * Kᴴ) :=
    rightControl.table_map_wireProjection
  let lc := leftControl.conjugate ((leftControl.wireScale : D.presentation.field.K)^2)
  let rc := conj ((rightControl.wireScale : D.presentation.field.K)^2)
  have lcLive : lc ≠ 0 := (map_ne_zero leftControl.conjugate).mpr (pow_ne_zero _ leftControl.wireScale.ne_zero)
  have rcLive : rc ≠ 0 := (map_ne_zero conj).mpr (pow_ne_zero _ rightControl.wireScale.ne_zero)
  have copyL : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank leftSite (Fin.append leftSite
      leftSite) zeroCur twoZero
      H (orderedProductChart H H) :=
    ⟨checkerboardControlCopy leftControl,lc,lcLive,table_map_checkerboardControlCopy leftControl⟩
  have copyR : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank rightSite two zeroCur twoZero
      K (orderedProductChart K K) :=
    ⟨checkerboardControlCopy rightControl,rc,rcLive,table_map_checkerboardControlCopy rightControl⟩
  let C := (checkerboardControlCopy rightControl).castWordsAndCurrents rfl rfl rfl
    (show twoZero = (0 : Fin 2 → (pal).PortCurrent) from by funext i; fin_cases i <;> rfl)
  have copyRead : C.table.map read = read rc • (orderedProductChart K K * coordinateCopy (C := Fin q) * Kᴴ) := by
    rw [show C.table = (checkerboardControlCopy rightControl).table from table_castWordsAndCurrents _ _ _ _ _]
    exact table_map_checkerboardControlCopy rightControl
  have finiteOne : (ResidueBoundaryGadget.rays pal (operatorContour rightSite rightSite)).Finite := by
    rw [show operatorContour rightSite rightSite = (fun _ : Fin 2 => true) from by funext i; fin_cases i <;> rfl]
    exact finiteR
  have split : (qCharge).2 = (b.val : ZMod (pal).rightOrder) - (a.val : ZMod (pal).rightOrder) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (source.of_dvd rightDivides)
    change (a.val : ZMod (pal).rightOrder) = ((2*half) + b.val : ℕ) at h
    change -((2*half : ℕ) : ZMod (pal).rightOrder) = _
    rw [h,Nat.cast_add]
    abel
  obtain ⟨F,fRead,fPoint⟩ := exists_markedRightFineOwnPassage read conj fine a₀ b₀ fundamental positive
    leftDivides rightDivides torsion unit (powers _ a₀Unit) (powers _ b₀Unit) baseRatio
    rightControl.wire rightControl.wireScale rightControl.wireScale.ne_zero rRead mirror
    rightControl.compatible e eL eR finiteTwo
  obtain ⟨G,g,gLive,gRead,_,gBlocks,gPoint⟩ := exists_placedMatchedRightPowerPassage read conj coarse a b
    source positive leftDivides rightDivides torsion unit (powers _ aUnit) (powers _ bUnit) highRatio
    rightControl.wire rightControl.wireScale rightControl.wireScale.ne_zero rRead mirror
    rightControl.compatible e eL eR
  have chart := nativeRightCarryChart_coarseChart (half := half) fine coarse anchor
    (D.rightCarryAnchor_ne_zero hadamard anchor) rightControl.compatible mirror e eL eR
  have sameChart : T.coarseChart = fieldClassInclusion coarse read := chart
  have label (j : Fin q) : T.parent (T.fine j) = fieldReaderClass coarseRows j :=
    rightCarryParent_fineOf fine j
  have point (j : Fin q) :
      rightPowerRightMatrix read conj coarse a b *ᵥ Pi.single (j,T.parent (T.fine j)) 1 =
        Pi.single (T.parent (T.fine j),j) 1 := by
    rw [label]
    exact gPoint j
  have nativeOwn : G.table.map read = read g •
      (orderedProductChart (K * T.coarseChart) K * rightPowerRightMatrix read conj coarse a b *
        (orderedProductChart K (K * T.coarseChart))ᴴ) := by rw [sameChart]; exact gRead
  have powerCube := D.checkerboardSourceCube_of_markedPowerRange conj coarse a b source positive
    leftDivides rightDivides torsion unit (powers _ aUnit) (powers _ bUnit) highRatio leftControl.wire
    rightControl.wire leftControl.wireScale rightControl.wireScale leftControl.wireScale.ne_zero
    rightControl.wireScale.ne_zero lRead rRead copyL copyR mirror e eL eR rightControl.compatible finitePower
  have opposite : restrictProbePassage T.coarseChart ((q : ℂ)⁻¹ • leftChargedCycleMatrix read a b) =
      rightPowerLeftMatrix read conj coarse a b := by
    rw [sameChart,restrictProbePassage_eq_compression]
    simp only [rightPowerLeftMatrix,transportCodePassage,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,Matrix.mul_assoc]
  have firstCube :
      let L := restrictProbePassage T.coarseChart ((q : ℂ)⁻¹ • leftChargedCycleMatrix read a b)
      let U := rightPowerRightMatrix read conj coarse a b
      successiveCablePassage L U * (source[Fin.val a] ⊗ₖ (1 : Matrix Coarse Coarse ℂ)) =
        ((1 : Matrix Coarse Coarse ℂ) ⊗ₖ source[Fin.val b]) * successiveCablePassage U L := by
    dsimp only
    rw [opposite]
    exact powerCube
  have occupied (z x : Fin q) :
      let v := poweredLeftRatio (Power[Fin.val a]) (Power[Fin.val b]) x z
      (T.coarseChart * T.coarseChartᴴ) *ᵥ v = v ∨ (T.coarseChart * T.coarseChartᴴ) *ᵥ v = 0 := by
    dsimp only
    rw [sameChart]
    exact highRatio.left x z
  obtain ⟨gLeft,gRight,sL,sR,readL,readR,blocksL,blocksR,rawL,matchR,cube⟩ := D.exists_markedHigherRightCarryCube
    T F fPoint a b positive (powers _ aUnit) (powers _ bUnit) (rightPowerRightMatrix read conj coarse a b)
    gBlocks point G g gLive nativeOwn occupied firstCube leftDivides rightDivides split torsion unit
    leftControl.wire rightControl.wire leftControl.wireScale rightControl.wireScale leftControl.wireScale.ne_zero
    rightControl.wireScale.ne_zero lRead rRead copyL C rc rcLive copyRead mirror conj rightControl.compatible
    e eL eR finiteOne finiteTwo finiteFine
  simp only [fRead,opposite] at readL readR blocksL blocksR rawL matchR cube
  have reader := T.nativeClassReader_at_matched_of_placedOwn gRight mirror conj rightControl.compatible
    rightControl.edge rightControl.left rightControl.right (rightCarryColour_complete q q) _ _ sR readR matchR
  have rightClass := T.rightClassReader_laws_of_frt U blocksR matchR gRight _ sR readR
    mirror conj rightControl.compatible rightControl.edge rightControl.left rightControl.right
    (rightCarryColour_complete q q) finiteOne
  have finiteLeft : (ResidueBoundaryGadget.rays pal (operatorContour leftSite leftSite)).Finite := by
    rw [show operatorContour leftSite leftSite = (fun _ : Fin 2 => false) from by funext i; fin_cases i <;> rfl]
    exact finiteL
  let leftPayment := ((leftControl.wireScale : D.presentation.field.K) * T.carryIdentityScale conj) *
    (q : D.presentation.field.K)
  have leftClass (leftFine : FieldReaderClassChart conj (leftPowerRows D.presentation 2) q)
      [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))] :
      let V := phasedClassChart (fieldReaderClass (leftPowerRows D.presentation 2)) leftFine.width
        (fun _ => (1 : ℂ))
      let Q := V * Vᴴ
      L * (Q ⊗ₖ (1 : Matrix Fine Fine ℂ)) = ((1 : Matrix Fine Fine ℂ) ⊗ₖ Q) * L ∧
      LeftFineClassCarryReader T conj leftFine L gLeft leftPayment mirror := by
    have preserves := higherOpposite_preserves_leftFineClassProjection_of_frt conj leftFine fine T rfl a b source
      positive (powers _ aUnit) (powers _ bUnit) torsion unit L blocksL rawL gLeft _ sL readL
      mirror rightControl.compatible e eL eR finiteLeft
    exact ⟨preserves,leftFineClassCarryReader_of_placed T conj leftFine positive L blocksL gLeft
      leftPayment sL readL mirror rightControl.compatible e eL eR preserves⟩
  exact ⟨gLeft,gRight,leftPayment,_,sL,sR,readL,readR,blocksL,blocksR,rawL,matchR,rightClass.2.1,leftClass,cube,reader⟩

end SymPlGH.TwoSorted.FramedProductData
