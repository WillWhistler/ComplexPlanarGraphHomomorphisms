module

public import SymPlGH.Problem.NativeSeam.NativeSeamCouponTensor
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededQuery
public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireScale
public import SymPlGH.Problem.BlackFace.BlackFaceNativeContractionChart

/-!
# Exact reads at the printed checkerboard wires

The printed signed edge keeps its two fine colours. The printed
face reads the matrix row and column of each visit, in the
original order, and receives one wire-cap scale per visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {S : Type} {shore : S → Bool} {word : Fin n → Bool}

/-- The socket tensor of a gadget with named sockets is its boundary tensor at the pins. -/
theorem nameSockets_socketTensor (G : ResidueBoundaryGadget R word) (order : Fin n ≃ S)
    (typed : word = shore ∘ order) (pins : S → Fin l ⊕ Fin r) :
    (nameSockets G order typed).socketTensor pins = G.tensor (pins ∘ order) := by
  cases typed
  rfl

end SymPlGH.TwoSorted.NativeOrderedRailPiece

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {left_grade right_grade leaf edgeIn edgeOut : R.PortCurrent}
    (left : CheckerboardSiteCouponMenu R false false left_grade leaf)
    (right : CheckerboardSiteCouponMenu R true false right_grade leaf)
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (input : EvenCheckerboardInput R)

abbrev BlackFaceNativeSeededWireRead.graph := input.val.source.graph
open BlackFaceNativeSeededWireRead
abbrev BlackFaceNativeSeededWireRead.width := checkerboardNativeFaceWidth (graph input) input.val.seed
abbrev Neg_blackFaceNativeSeededWireRead := PublicNegativeEdge (graph input) input.val.success
abbrev BlackFaceNativeSeededWireRead.Coupon := CheckerboardNativeCoupon (graph input) input.val.success input.val.seed
abbrev BlackFaceNativeSeededWireRead.Wire := CheckerboardNativeWire (graph input) input.val.success
private abbrev blackSide := checkerboardNativeWireShore (graph input) input.val.success
abbrev traceFace := CheckerboardNativeFace (graph input) input.val.seed

@[instance_reducible] def BlackFaceNativeSeededWireRead.couponFintype : Fintype (Coupon input) := by
  change Fintype ((Fin (graph input).val.leftVertices ⊕ Fin (graph input).val.rightVertices) ⊕
    ({e : Fin (graph input).val.edges.length // computedPublicNegativeEdge (graph input) input.val.success e = true} ⊕
      Option (PublicCheckerboardTrace (graph input) input.val.seed)))
  infer_instance

@[instance_reducible] def BlackFaceNativeSeededWireRead.wireFintype : Fintype (Wire input) := by
  change Fintype (({e : Fin (graph input).val.edges.length //
    computedPublicNegativeEdge (graph input) input.val.success e = true} × Bool) ⊕
    ({d : Fin (publicBlockFaceMap (graph input)).dartCount //
      computedCheckerboardBit (publicBlockFaceMap (graph input)) d = true} × Fin 2))
  infer_instance

attribute [local instance] couponFintype wireFintype

variable (well : (publicBlockFaceMap (graph input)).WellFormed)
variable (state : CheckerboardNativeNamedColours input.val)

local notation "Pieces" => checkerboardNativeSeededPieces left right edge cap perLeft perRight compensated
  input.val well (And.left input.property) (And.right input.property)
local notation "Sewing" => checkerboardNativeSeamGraph (graph input) input.val.success input.val.seed R Pieces
local notation "one[" a "]" => (fun _ : Fin 1 => a)

attribute [local irreducible] checkerboardNativeSeededPieces publicExteriorRawShapeProgram
  numberedCheckerboardProgram MapCode.orbitPortList otherBlackFaceRoots

abbrev leftArm (e : Neg_blackFaceNativeSeededWireRead input) : Fin l := state.1 ⟨.inl (e,true),rfl⟩
abbrev rightArm (e : Neg_blackFaceNativeSeededWireRead input) : Fin r := state.2 ⟨.inl (e,false),rfl⟩

/-- The weight of an original coupon at the shared state, after
summing only the colours private to that coupon. -/
def checkerboardNativeSeededCouponValue (c : Coupon input) : P.field.K :=
  ∑ a : (Sewing).PrivateAssignment c, (Sewing).localFactor state c a

local notation "CouponValue" =>
  checkerboardNativeSeededCouponValue left right edge cap perLeft perRight compensated input well state

/-- The seeded coupon value is the socket tensor. -/
theorem checkerboardNativeSeededCouponValue_eq_socketTensor (c : Coupon input) :
    CouponValue c =
      (Pieces c).socketTensor ((Sewing).sharedColour state ∘
        checkerboardNativeSocketWire (graph input) input.val.success input.val.seed c) :=
  NativeSeamGraph.sum_localFactor_eq_socketTensor
    (checkerboardNativeSocketWire (graph input) input.val.success input.val.seed) (blackSide input) Pieces state c

/-- The actual native edge is read at both original fine wire
coordinates, with the left output and the right input. -/
theorem checkerboardNativeSeeded_signedRead (e : Neg_blackFaceNativeSeededWireRead input) :
    CouponValue (.inr (.inl e)) =
    edge.table one[.inl (leftArm input state e)] one[.inr (rightArm input state e)] := by
  refine (checkerboardNativeSeededCouponValue_eq_socketTensor left right edge cap perLeft perRight compensated input well state (.inr (.inl e))).trans ?_
  unfold checkerboardNativeSeededPieces
  change (checkerboardNativeSignedPiece (graph input) input.val.success input.val.seed e edgeIn edgeOut edge).socketTensor
    ((Sewing).sharedColour state ∘ checkerboardNativeSocketWire (graph input) input.val.success input.val.seed
      (.inr (.inl e))) = _
  unfold checkerboardNativeSignedPiece
  rw [nameSockets_socketTensor]
  change _ = edge.gadget.tensor (operatorContour one[.inr (rightArm input state e)] one[.inl (leftArm input state e)])
  apply congrArg edge.gadget.tensor
  funext i
  fin_cases i
  · exact (Sewing).sharedColour_right state ⟨.inl (e,false),rfl⟩
  · exact (Sewing).sharedColour_left state ⟨.inl (e,true),rfl⟩

/-- Read either rail at the literal occurrence on a black face. -/
def checkerboardNativeFaceColour (f : traceFace input) (j : Fin (width input f)) (k : Fin 2) : Fin l :=
  state.1 ⟨checkerboardNativeSocketWire (graph input) input.val.success input.val.seed (.inr (.inr f)) (j,k),rfl⟩

/-- Bundle the two matrix rails of a visit, without changing either fine colour. -/
def checkerboardNativeFacePins (basis : Domain d ≃ Fin l × Fin l) (f : traceFace input)
    (j : Fin (width input f)) : Domain d :=
  basis.symm (checkerboardNativeFaceColour input state f j 0,
    checkerboardNativeFaceColour input state f j 1)

variable (basis : Domain d ≃ Fin l × Fin l) (scale : P.field.K)
    (capRead : ∀ x y : Fin l, cap.tensor ![.inl x,.inl y] = scale * (if x = y then 1 else 0))

include capRead in
/-- A face in the printed query has exactly the ordered
matrix-unit trace on its original visits. -/
theorem checkerboardNativeSeeded_faceRead (f : traceFace input) :
    CouponValue (.inr (.inr f)) =
    scale^(width input f) * numberedFaceTrace basis (checkerboardNativeFacePins input state basis f) := by
  let n := width input f
  let W := nativeFaceWireTrace cap leaf compensated n
  let pins := checkerboardNativeFacePins input state basis f
  let matrixPins : Fin (n*2) → Fin l ⊕ Fin r := Sum.inl ∘ (faceMatrixPins (Prod.fst ∘ basis ∘ pins) (Prod.snd ∘ basis ∘ pins) ∘
    Fin.cast (Nat.mul_comm n 2))
  refine (checkerboardNativeSeededCouponValue_eq_socketTensor left right edge cap perLeft perRight compensated input well state (.inr (.inr f))).trans ?_
  unfold checkerboardNativeSeededPieces
  change (checkerboardNativeFacePiece (graph input) input.val.success input.val.seed f
    (nativeFaceWireCurrent leaf n) W).socketTensor
      ((Sewing).sharedColour state ∘ checkerboardNativeSocketWire (graph input) input.val.success input.val.seed
        (.inr (.inr f))) = _
  unfold checkerboardNativeFacePiece
  rw [nameSockets_socketTensor]
  refine Eq.trans ?_ (table_nativeFaceWireTrace_matrixUnits cap leaf compensated scale capRead basis n pins)
  change _ = W.gadget.tensor (operatorContour matrixPins Fin.elim0)
  apply congrArg W.gadget.tensor
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
  let k := (Fin.castAdd 0 j : Fin (n*2+0)).rev
  let slot := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).symm k
  have typed : (Sewing).side
      (checkerboardNativeSocketWire (graph input) input.val.success input.val.seed (.inr (.inr f)) slot) = false := rfl
  change (Sewing).sharedColour state
    (checkerboardNativeSocketWire (graph input) input.val.success input.val.seed (.inr (.inr f)) slot) =
      operatorContour matrixPins Fin.elim0 (Fin.castAdd 0 j)
  rw [(Sewing).sharedColour_left state ⟨_,typed⟩,operatorContour,Fin.append_left]
  change Sum.inl (checkerboardNativeFaceColour input state f slot.1 slot.2) = matrixPins j.rev
  have kEq : k = j.rev := Fin.ext (by rfl)
  have kSlot : j.rev = finProdFinEquiv slot := kEq.symm.trans (finProdFinEquiv.apply_symm_apply k).symm
  rw [kSlot]
  apply congrArg (Sum.inl : Fin l → Fin l ⊕ Fin r)
  rcases slot with ⟨visit,rail⟩
  have side : rail = 0 ∨ rail = 1 := by omega
  rcases side with rfl | rfl
  · change _ = faceMatrixPins _ _ (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (visit,(0 : Fin 2))))
    have index : Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (visit,(0 : Fin 2))) = matrixRowPort visit := by
      apply Fin.ext
      simp only [Fin.val_cast,finProdFinEquiv_apply_val,matrixRowPort,Fin.val_zero,zero_add]
    rw [index,faceMatrixPins_row]
    let colours := (checkerboardNativeFaceColour input state f visit 0,
      checkerboardNativeFaceColour input state f visit 1)
    change colours.1 = (basis (basis.symm colours)).1
    exact (congrArg Prod.fst (basis.apply_symm_apply colours)).symm
  · change _ = faceMatrixPins _ _ (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (visit,(1 : Fin 2))))
    have index : Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (visit,(1 : Fin 2))) = matrixColumnPort visit := by
      apply Fin.ext
      simp only [Fin.val_cast,finProdFinEquiv_apply_val,matrixColumnPort,Fin.val_one]
      exact Nat.add_comm _ _
    rw [index,faceMatrixPins_column]
    let colours := (checkerboardNativeFaceColour input state f visit 0,
      checkerboardNativeFaceColour input state f visit 1)
    change colours.2 = (basis (basis.symm colours)).2
    exact (congrArg Prod.snd (basis.apply_symm_apply colours)).symm

end SymPlGH.Record
