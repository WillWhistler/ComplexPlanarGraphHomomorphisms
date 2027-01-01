module

public import SymPlGH.Problem.CurrentTransparentHostCube
public import SymPlGH.Problem.NativeFine.NativeFineSelfRatio
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid

/-!
# The source-preserving cube on the original neutral fine strand

The original fine own exchange and equal-source four-cycle share
the same transparent uniform state. The five-rail return uses the
literal fine projector and keeps both source powers at the same label.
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
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "zeroCur" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "twoZero" => Fin.append zeroCur zeroCur
local notation "return_word" => fiveRailWord rightSite leftSite rightSite
local notation "Id[" X "]" => (1 : Matrix X X ℂ)
local notation "rightColour" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)

/-- The source-preserving fine cube is based on the exact neutral
reader used beside the higher carry, with the original fielded
opposite passage as the other side. -/
theorem checkerboardSourceCube_of_markedFineStrand
    (T : NativeCarryChart true pal rightColour read d J C)
    (F : NativeProbeExchange pal read rightSite rightSite K (K * T.neutralChart))
    (fineBlocks : CheckerboardBlockProjections F.exchange)
    (b : Fin period) (positive : 0 < q) (bHadamard : (leftPowerSourceMatrix read b.val).IsHadamard)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (unit : ∀ i j, star (read (D.presentation.block i j)) * read (D.presentation.block i j) = 1)
    (wireL : MarkedRectangularOperator pal leftSite leftSite zeroCur zeroCur)
    (wireR : MarkedRectangularOperator pal rightSite rightSite zeroCur zeroCur)
    (l r : D.presentation.field.K) (lLive : l ≠ 0) (rLive : r ≠ 0)
    (readL : wireL.table.map read = read l • (H * Hᴴ))
    (readR : wireR.table.map read = read r • (K * Kᴴ))
    (copyL : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank leftSite (Fin.append leftSite leftSite)
      zeroCur twoZero H (orderedProductChart H H))
    (copyR : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank rightSite (Fin.append rightSite rightSite)
      zeroCur twoZero K (orderedProductChart K K))
    (mirror : MarkedMirrorPlacement pal)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, read (conj z) = star (read z))
    (edge : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ m i, read (D.presentation.leftFields.get (mirror.leftLabel m) i) =
      star (read (D.presentation.leftFields.get m i)))
    (right : ∀ m j, read (D.presentation.rightFields.get (mirror.rightLabel m) j) =
      star (read (D.presentation.rightFields.get m j)))
    (finiteOne : (ResidueBoundaryGadget.rays pal (operatorContour rightSite rightSite)).Finite)
    (finiteReturn : (ResidueBoundaryGadget.rays pal (operatorContour return_word return_word)).Finite) :
    let S := restrictProbePassage T.neutralChart ((q : ℂ)⁻¹ • leftChargedCycleMatrix read b b)
    let s := (q : D.presentation.field.K) * (l * T.fineScale)
    let crossing := checkerboardSourceCrossing (leftPowerSourceMatrix read b.val)
    ∃ G : MarkedRectangularOperator pal (Fin.append leftSite rightSite) (Fin.append rightSite leftSite) 0 0,
      s ≠ 0 ∧ G.table.map read = read s •
        (orderedProductChart (K * T.neutralChart) H * S * (orderedProductChart H (K * T.neutralChart))ᴴ) ∧
      CheckerboardBlockProjections S ∧
      (∀ z x, passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix read b b) z x * T.neutralChart =
        T.neutralChart * passageBlock S z x) ∧
      successiveCablePassage S F.exchange * (crossing ⊗ₖ Id[J]) =
        (Id[J] ⊗ₖ crossing) * successiveCablePassage F.exchange S := by
  intro S s crossing
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  let U := K * T.neutralChart
  let ξ : J → ℂ := fun _ => 1
  have live : ξ ≠ 0 := fun h => one_ne_zero (congrFun h (T.fine ⟨0,positive⟩))
  have point (i : Fin q) : passageBlock F.exchange i i *ᵥ ξ = ξ := by
    funext v
    simpa [Matrix.mulVec, dotProduct, passageBlock, ξ] using F.units.second v i i
  obtain ⟨G,scaleLive,readG,blocks,slide,oppositePoint⟩ :=
    exists_placedFineSelfRatioPassage T b bHadamard leftDivides rightDivides torsion unit wireL l lLive
      readL mirror conj compatible edge left right finiteOne
  have qLive : (q : D.presentation.field.K) ≠ 0 :=
    (map_ne_zero read).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr positive.ne')
  have exchange : crossing ∈ D.currentCodeMapBank (Fin.append rightSite leftSite) (Fin.append leftSite rightSite)
      twoZero twoZero (orderedProductChart K H) (orderedProductChart H K) :=
    ⟨placedPoweredSourceCrossing b leftDivides rightDivides mirror,(q : D.presentation.field.K),qLive,
      table_map_placedPoweredSourceCrossing read b positive leftDivides rightDivides mirror edge left right torsion unit⟩
  let sz : (0 : Fin 2 → (pal).PortCurrent) = twoZero := by funext i; fin_cases i <;> rfl
  have opposite : S ∈ D.currentCodeMapBank (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      twoZero twoZero (orderedProductChart H U) (orderedProductChart U H) := by
    refine ⟨G.castWordsAndCurrents rfl rfl sz sz, s, scaleLive,?_⟩
    rw [table_castWordsAndCurrents]
    exact readG
  have own : F.exchange ∈ D.currentCodeMapBank (Fin.append rightSite rightSite) (Fin.append rightSite rightSite)
      twoZero twoZero (orderedProductChart K U) (orderedProductChart U K) := by
    refine ⟨F.placement.castWordsAndCurrents rfl rfl sz sz, F.scale, F.scaleLive,?_⟩
    rw [table_castWordsAndCurrents]
    exact F.read
  have idL : Id[Fin q] ∈ D.currentCodeMapBank leftSite leftSite zeroCur zeroCur H H :=
    ⟨wireL,l,lLive,by simpa only [Matrix.mul_one] using readL⟩
  have idR : Id[Fin q] ∈ D.currentCodeMapBank rightSite rightSite zeroCur zeroCur K K :=
    ⟨wireR,r,rLive,by simpa only [Matrix.mul_one] using readR⟩
  have idF : Id[J] ∈ D.currentCodeMapBank rightSite rightSite zeroCur zeroCur U U :=
    ⟨T.fineProj,T.fineScale,T.fineLive,by rw [Matrix.mul_one]; exact T.fineRead⟩
  have uIso : Uᴴ * U = 1 := NativeCarryChart.physicalChart_isometry (colour := rightColour) _ T.neutralChart_isometry
  exact ⟨G,scaleLive,readG,blocks,slide,D.checkerboardSourceCube_of_markedTransparentCarrier
    (physicalPinChart_isometry _) (physicalPinChart_isometry _) uIso bHadamard blocks fineBlocks
    ξ live oppositePoint point exchange own opposite copyR copyL idR idL idF mirror edge left right conj compatible
    finiteReturn⟩

end SymPlGH.TwoSorted.FramedProductData
