module

public import SymPlGH.Core.Checkerboard.CheckerboardFieldSourceCube
public import SymPlGH.Problem.CurrentDoubledHostCube
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSealedReturn
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# The field cube on the two original placed passages

The marked projector closes the doubled field line. The two source
controls give the original COPY and identity coupons. The five-rail
return then supplies the doubled host identity for the ratio tests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.MarkedCheckerboardWrapper Matrix
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀) {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

local notation "P" => D.presentation
local notation "R" => D.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "zero" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "twoZero" => Fin.append zero zero
local notation "H" => physicalPinChart (singleHostNumbering LC)
local notation "K" => physicalPinChart (singleHostNumbering RC)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed
local notation "return_word" => fiveRailWord rightSite leftSite (Fin.append rightSite rightSite)

/-- The field source cube follows from the actual passages on
their original occupied cut and the finite five-rail contour. -/
theorem nativeFieldSourceCube_of_markedPassages
    (order : 0 < q) {p : Fin 1 → (R).PortCurrent}
    (cut : NativePacketCut R embed rightSite p X)
    (leftControl : CheckerboardEncoderControl R false LC embed)
    (rightControl : CheckerboardEncoderControl R true RC embed)
    (A B : Source) (L : NativePacketPassage cut false LC) (W : NativePacketPassage cut true RC)
    (J : Matrix (Fin q) X ℂ) (iso : Jᴴ * J = 1)
    (leftBlock : ∀ k z,
      let v := Jᴴ *ᵥ poweredLeftRatio A.matrix B.matrix z k
      passageBlock L.operator k z = (q : ℂ)⁻¹ • vecMulVec v (star v))
    (right_copy : ∀ l w, passageBlock W.operator l w *ᵥ poweredRightVerification J w =
      if l = w then poweredRightVerification J w else 0)
    (ratioCases : ∀ z k, let r := poweredLeftRatio A.matrix B.matrix z k
      (J * Jᴴ) *ᵥ r = r ∨ (J * Jᴴ) *ᵥ r = 0)
    (retained : ∀ f, ∃ x, (J * Jᴴ) *ᵥ poweredLeftRatio A.matrix B.matrix x f = poweredLeftRatio A.matrix B.matrix x f)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour return_word return_word)).Finite) :
    NativeSourceCube (checkerboardSourceCrossing A.matrix) (checkerboardSourceCrossing B.matrix)
      L.operator W.operator := by
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let l := leftControl.conjugate ((leftControl.wireScale : (P).field.K)^2)
  let w := rightControl.conjugate ((rightControl.wireScale : (P).field.K)^2)
  have lLive : l ≠ 0 := (map_ne_zero leftControl.conjugate).mpr (pow_ne_zero _ leftControl.wireScale.ne_zero)
  have wLive : w ≠ 0 := (map_ne_zero rightControl.conjugate).mpr (pow_ne_zero _ rightControl.wireScale.ne_zero)
  have copyL : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank leftSite (Fin.append leftSite leftSite)
      zero twoZero H (orderedProductChart H H) :=
    ⟨checkerboardControlCopy leftControl,l,lLive,table_map_checkerboardControlCopy leftControl⟩
  have copyR : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank rightSite (Fin.append rightSite rightSite)
      zero twoZero K (orderedProductChart K K) :=
    ⟨checkerboardControlCopy rightControl,w,wLive,table_map_checkerboardControlCopy rightControl⟩
  have nativeL : L.operator ∈ D.currentCodeMapBank (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append zero p) (Fin.append p zero) (orderedProductChart H cut.chart) (orderedProductChart cut.chart H) :=
    ⟨L.placed,(L.scale : (P).field.K),L.scale.ne_zero,L.read⟩
  have nativeR : W.operator ∈ D.currentCodeMapBank (Fin.append rightSite rightSite) (Fin.append rightSite rightSite)
      (Fin.append zero p) (Fin.append p zero) (orderedProductChart K cut.chart) (orderedProductChart cut.chart K) :=
    ⟨W.placed,(W.scale : (P).field.K),W.scale.ne_zero,W.read⟩
  have exchange : checkerboardSourceCrossing A.matrix ∈ D.currentCodeMapBank
      (Fin.append rightSite leftSite) (Fin.append leftSite rightSite) twoZero twoZero
      (orderedProductChart K H) (orderedProductChart H K) := by
    have z : twoZero = (0 : Fin 2 → (R).PortCurrent) := by funext i; fin_cases i <;> rfl
    exact ⟨A.placed.castWordsAndCurrents rfl rfl z.symm z.symm,(A.scale : (P).field.K),A.scale.ne_zero,
      by rw [table_castWordsAndCurrents]; exact A.read⟩
  have wireL : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.currentCodeMapBank leftSite leftSite zero zero H H :=
    ⟨leftControl.wire,(leftControl.wireScale : (P).field.K),leftControl.wireScale.ne_zero,
      by simpa only [Matrix.mul_one] using leftControl.table_map_wireProjection⟩
  have wireR : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.currentCodeMapBank rightSite rightSite zero zero K K :=
    ⟨rightControl.wire,(rightControl.wireScale : (P).field.K),rightControl.wireScale.ne_zero,
      by simpa only [Matrix.mul_one] using rightControl.table_map_wireProjection⟩
  have wire : (1 : Matrix X X ℂ) ∈ D.currentCodeMapBank rightSite rightSite p p cut.chart cut.chart :=
    ⟨cut.projector,(cut.projectorScale : (P).field.K),cut.projectorScale.ne_zero,
      by simpa only [Matrix.mul_one] using cut.projectorRead⟩
  have real {I Y : Type} [DecidableEq Y] (number : I ↪ Y) :
      (physicalPinChart number).map star = physicalPinChart number := by
    ext i j
    change star (if i = number j then (1 : ℂ) else 0) = (if i = number j then 1 else 0)
    by_cases same : i = number j <;> simp [same]
  have host := D.checkerboardMatrixHostCube_of_markedOneSitePassages
    (physicalPinChart_isometry _) (physicalPinChart_isometry _) cut.isometry (real _) (real _)
    A.hadamard L.blocks W.blocks exchange nativeR nativeL copyR copyL wireR wireL wire
    leftControl.mirror leftControl.edge leftControl.left leftControl.right leftControl.conjugate leftControl.compatible
        finite
  exact checkerboardFieldSourceCube_of_ratioTests J iso A.matrix B.matrix A.hadamard B.hadamard
    L.operator W.operator (fun k z => by simpa only [Fintype.card_fin] using leftBlock k z)
    W.blocks.hermitian right_copy ratioCases retained host

end SymPlGH.TwoSorted.FramedProductData
