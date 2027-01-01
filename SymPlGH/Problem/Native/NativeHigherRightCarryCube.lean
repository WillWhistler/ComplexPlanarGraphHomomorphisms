module

public import SymPlGH.Problem.Native.NativeHigherOwnCarry
public import SymPlGH.Problem.Native.NativeHigherOppositeCarry
public import SymPlGH.Problem.NativeFine.NativeFineSourceCube

/-!
# The prescribed cube on the marked higher right carry

The original power-range cube composes with the neutral fine
cube at its target source. Both compositions preserve the
same balanced cut, so the two placed passages satisfy the cube
on the original marked higher carry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {d : D.residuePalette.PortCurrent}

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "two" => Fin.append rightSite rightSite
local notation
    "twoZero" => Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "return_word" => fiveRailWord rightSite leftSite rightSite
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "rightColour" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "χ[" a "," b "]" => ((q : ℂ)⁻¹ • leftChargedCycleMatrix read a b)
local notation "source[" a "]" => checkerboardSourceCrossing (leftPowerSourceMatrix read (Fin.val a))
local notation "Id[" X "]" => (1 : Matrix X X ℂ)

private theorem rightColour_complete (x : Fin q ⊕ Fin q) (typed : shoreSide x = true) :
    x ∈ Set.range rightColour := by
  rcases x with i | i
  · cases typed
  · exact ⟨i,rfl⟩

/-- Both passages retain the exact original graded carry chart,
with ordinary and opposite port order and the prescribed two
source exchanges. The own matched columns remain literal. -/
theorem exists_markedHigherRightCarryCube
    (T : NativeCarryChart true pal rightColour read d J C)
    (F : NativeProbeExchange pal read rightSite rightSite K (K * T.neutralChart))
    (fineMatch : ∀ y, F.exchange *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (a b : Fin period) (positive : 0 < q)
    (aHadamard : (leftPowerSourceMatrix read a.val).IsHadamard)
    (bHadamard : (leftPowerSourceMatrix read b.val).IsHadamard)
    (R₁ : Matrix (C × Fin q) (Fin q × C) ℂ) (powerLaws : CheckerboardBlockProjections R₁)
    (powerMatch : ∀ y, R₁ *ᵥ Pi.single (y,T.parent (T.fine y)) 1 = Pi.single (T.parent (T.fine y),y) 1)
    (G : MarkedRectangularOperator pal two two (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (g : D.presentation.field.K) (gLive : g ≠ 0)
    (readG : G.table.map read = read g •
      (orderedProductChart (K * T.coarseChart) K * R₁ * (orderedProductChart K (K * T.coarseChart))ᴴ))
    (coarse : ∀ z x,
      let v := poweredLeftRatio (leftPowerSourceMatrix read a.val) (leftPowerSourceMatrix read b.val) x z
      (T.coarseChart * T.coarseChartᴴ) *ᵥ v = v ∨ (T.coarseChart * T.coarseChartᴴ) *ᵥ v = 0)
    (powerCube :
      let L₁ := restrictProbePassage T.coarseChart χ[a,b]
      successiveCablePassage L₁ R₁ * (source[a] ⊗ₖ Id[C]) =
        (Id[C] ⊗ₖ source[b]) * successiveCablePassage R₁ L₁)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (grade : d.2 = (b.val : ZMod (pal).rightOrder) - (a.val : ZMod (pal).rightOrder))
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (unit : ∀ i j, star (read (D.presentation.block i j)) * read (D.presentation.block i j) = 1)
    (wireL : MarkedRectangularOperator pal leftSite leftSite p[0] p[0])
    (wireR : MarkedRectangularOperator pal rightSite rightSite p[0] p[0])
    (l r : D.presentation.field.K) (lLive : l ≠ 0) (rLive : r ≠ 0)
    (readL : wireL.table.map read = read l • (H * Hᴴ))
    (readR : wireR.table.map read = read r • (K * Kᴴ))
    (copyL : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank leftSite (Fin.append leftSite leftSite)
      p[0] twoZero H (orderedProductChart H H))
    (copyR : MarkedRectangularOperator pal rightSite two 0 0)
    (c : D.presentation.field.K) (cLive : c ≠ 0)
    (copyRead : copyR.table.map read = read c •
      (orderedProductChart K K * coordinateCopy (C := Fin q) * Kᴴ))
    (mirror : MarkedMirrorPlacement pal)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, read (conj z) = star (read z))
    (edge : ∀ i j, D.presentation.block i j ^ (mirror.period-1) = conj (D.presentation.block i j))
    (left : ∀ m i, D.presentation.leftFields.get (mirror.leftLabel m) i = conj (D.presentation.leftFields.get m i))
    (right : ∀ m j, D.presentation.rightFields.get (mirror.rightLabel m) j = conj (D.presentation.rightFields.get m j))
    (finiteOne : (ResidueBoundaryGadget.rays pal (operatorContour rightSite rightSite)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite)
    (finiteReturn : (ResidueBoundaryGadget.rays pal (operatorContour return_word return_word)).Finite) :
    let W := K * T.carryChart
    let L := rightCarryPassage T.parent (read ∘ T.transition)
      (successiveCarrierPassage (restrictProbePassage T.coarseChart χ[a,b])
        (restrictProbePassage T.neutralChart χ[b,b]))
    let U := rightCarryPassage T.parent (read ∘ T.transition) (successiveCarrierPassage R₁ F.exchange)
    let sL := (l * T.carryIdentityScale conj) * (q : D.presentation.field.K)
    let sR := T.passageScale conj r g F.scale
    ∃ Lsym : MarkedRectangularOperator pal (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
        (Fin.append p[0] p[d]) (Fin.append p[d] p[0]),
      ∃ Rsym : MarkedRectangularOperator pal two two (Fin.append p[0] p[d]) (Fin.append p[d] p[0]),
      sL ≠ 0 ∧ sR ≠ 0 ∧
      Lsym.table.map read = read sL • (orderedProductChart W H * L * (orderedProductChart H W)ᴴ) ∧
      Rsym.table.map read = read sR • (orderedProductChart W K * U * (orderedProductChart K W)ᴴ) ∧
      CheckerboardBlockProjections L ∧ CheckerboardBlockProjections U ∧
      L = restrictProbePassage T.carryChart χ[a,b] ∧
      (∀ y, U *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1) ∧
      successiveCablePassage L U * (source[a] ⊗ₖ Id[J]) =
        (Id[J] ⊗ₖ source[b]) * successiveCablePassage U L := by
  intro W L U sL sR
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  have e (i j) := (congrArg read (edge i j)).trans (compatible _)
  have eL (m i) := (congrArg read (left m i)).trans (compatible _)
  have eR (m i) := (congrArg read (right m i)).trans (compatible _)
  have realCopy : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank rightSite two
      p[0] twoZero K (orderedProductChart K K) := by
    let same : (0 : Fin 2 → (pal).PortCurrent) = twoZero := by funext i; fin_cases i <;> rfl
    exact ⟨copyR.castWordsAndCurrents rfl rfl rfl same,c,cLive,by rw [table_castWordsAndCurrents]; exact copyRead⟩
  obtain ⟨_,_,_,fineBlocks,fineSlide,fineCube⟩ :=
    D.checkerboardSourceCube_of_markedFineStrand T F (NativeCarryChart.probeExchange_blocks F)
      b positive bHadamard leftDivides rightDivides torsion unit wireL wireR l r lLive rLive readL readR
      copyL realCopy mirror conj compatible e eL eR finiteOne finiteReturn
  obtain ⟨Ls,liveL,tableL,lBlocks,rawL,keepL⟩ := exists_placedHigherOppositeCarry T a b positive
    aHadamard bHadamard coarse fineSlide fineBlocks leftDivides rightDivides grade torsion unit
    wireL l lLive readL mirror conj compatible e eL eR
  obtain ⟨Rs,liveR,tableR,rBlocks,matched,keepR⟩ := T.exists_placedHigherOwnCarry rightColour_complete R₁
    powerLaws powerMatch G g gLive readG F fineMatch wireR r rLive readR copyR c cLive copyRead mirror conj
    compatible edge left right finiteOne finiteTwo
  exact ⟨Ls,Rs,liveL,liveR,tableL,tableR,lBlocks,rBlocks,rawL,matched,
    checkerboardSourceCube_balancedCarry T.parent (read ∘ T.transition) T.transitionUnit
      (source[a]) (source[b]) (restrictProbePassage T.coarseChart χ[a,b]) R₁
      (restrictProbePassage T.neutralChart χ[b,b]) F.exchange powerCube fineCube keepL keepR⟩

end SymPlGH.TwoSorted.FramedProductData
