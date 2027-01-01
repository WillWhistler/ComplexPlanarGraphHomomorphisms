module

public import SymPlGH.Problem.Ordinary.OrdinaryUnitaryHostChannel
public import SymPlGH.Problem.Ordinary.OrdinaryHalfPassage
public import SymPlGH.Problem.Ordinary.OrdinaryMatrixHostProduct

/-!
# A planar ordinary channel at the left host

The first site's input and output remain in the same order.
Rotate each three-slot contour to expose the four ancillary
ends as a common interval, and join the original and its
coefficient conjugate there. The surviving four host ends
give the normalized Kraus channel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K] [Nonempty C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "Slots" => Fin 3 → C
local notation "PairSlots" => Fin 2 → C
local notation "ancillaryCut" => (finAddFlip : Fin (2+4) ≃ Fin (4+2))
local notation "hostCut" => (finAddFlip : Fin (3+1) ≃ Fin (1+3))

omit [Fintype C] [Field K] [Nonempty C] in
theorem hostChannel_leftPorts (x y : PairSlots) (z : Fin 4 → C) :
    Fin.append (fun i : Fin 2 => (operatorContour x y ∘ hostCut) (Fin.castAdd 2 i)) z ∘ ancillaryCut =
      operatorContour ![x 0, z 3, z 2] ![y 0, z 0, z 1] := by
  funext i
  fin_cases i <;> rfl

omit [Fintype C] [Field K] [Nonempty C] in
theorem hostChannel_rightPorts (x y : PairSlots) (z : Fin 4 → C) :
    Fin.append (fun j : Fin 2 => (operatorContour x y ∘ hostCut) (Fin.natAdd 2 j.rev)) z ∘ ancillaryCut =
      operatorContour ![x 1, z 3, z 2] ![y 1, z 0, z 1] := by
  funext i
  fin_cases i <;> rfl

omit [Field K] in
theorem hostChannel_sum (T : Matrix Triple Triple ℂ) (x y : PairSlots) :
    (∑ z : Fin 4 → C, T (y 0,(z 0,z 1)) (x 0,(z 3,z 2)) *
        star (T (y 1,(z 0,z 1)) (x 1,(z 3,z 2)))) =
      (Fintype.card Pair : ℂ) * unitaryHostChannel T (y 0,y 1) (x 0,x 1) := by
  let e := (ordinaryFourSlotEquiv C).trans
    ((Equiv.refl Pair).prodCongr (Equiv.prodComm C C))
  have live : (Fintype.card Pair : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = ∑ z : Pair × Pair, T (y 0,z.1) (x 0,z.2) * star (T (y 1,z.1) (x 1,z.2)) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      change _ = (Fintype.card Pair : ℂ) * ((Fintype.card Pair : ℂ)⁻¹ *
        ∑ z : Pair × Pair, T (y 0,z.1) (x 0,z.2) * star (T (y 1,z.1) (x 1,z.2)))
      rw [← mul_assoc, mul_inv_cancel₀ live, one_mul]

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

/-- Glue the two contiguous ancillary cuts of the literal tensor
and its conjugate. Each of the four exposed host positions is
kept, and the scale includes the exact ancillary dimension. -/
def PlacedRectangular.leftHostChannel (T : Matrix Triple Triple ℂ)
    (F : PlacedRectangular L embed (T.submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C)))
    (G : PlacedRectangular L embed
      ((T.map (starRingEnd ℂ)).submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C))) :
    PlacedRectangular L embed
      ((unitaryHostChannel T).submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C)) := by
  let first := ordinaryRectangularTensor (a := 3) (b := 3) F.table
  let second := ordinaryRectangularTensor (a := 3) (b := 3) G.table
  let front (p : Fin 6 → C) := first (p ∘ ancillaryCut)
  let back (p : Fin 6 → C) := second (p ∘ ancillaryCut)
  have frontActual : front ∈ L.values 6 :=
    L.rotateBlocks (a := 2) (b := 4) F.actual
  have backActual : back ∈ L.values 6 :=
    L.rotateBlocks (a := 2) (b := 4) G.actual
  let glued := boundarySeamContraction (a := 2) (b := 4) (c := 2) front back
  have gluedActual : glued ∈ L.values 4 :=
    L.joinSeam (a := 2) (b := 4) (c := 2) frontActual backActual
  let result (p : Fin 4 → C) := glued (p ∘ hostCut)
  have actual : result ∈ L.values 4 :=
    L.rotateBlocks (a := 3) (b := 1) gluedActual
  let mass : ℂ := Fintype.card Pair
  refine ⟨ordinaryRectangularTable (a := 2) (b := 2) result,
    L.rectangular_of_boundary (a := 2) (b := 2) result actual,
    (F.scale * G.scale) * mass,
    mul_ne_zero (mul_ne_zero F.nonzero G.nonzero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ?_⟩
  ext y x
  let p := operatorContour x y ∘ hostCut
  change embed (glued p) = (F.scale * G.scale * mass) * unitaryHostChannel T (y 0,y 1) (x 0,x 1)
  unfold glued boundarySeamContraction
  rw [map_sum]
  have summand (z : Fin 4 → C) :
      embed (front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
        back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z)) =
        (F.scale * G.scale) *
          (T (y 0,(z 0,z 1)) (x 0,(z 3,z 2)) * star (T (y 1,(z 0,z 1)) (x 1,(z 3,z 2)))) := by
    change embed (first (Fin.append (fun i => p (Fin.castAdd 2 i)) z ∘ ancillaryCut) *
      second (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z ∘ ancillaryCut)) = _
    rw [hostChannel_leftPorts x y z, hostChannel_rightPorts x y z, map_mul]
    dsimp only [first, second]
    rw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour]
    have firstRead := congrArg (fun M : Matrix Slots Slots ℂ => M ![y 0,z 0,z 1] ![x 0,z 3,z 2]) F.read
    have secondRead := congrArg (fun M : Matrix Slots Slots ℂ => M ![y 1,z 0,z 1] ![x 1,z 3,z 2]) G.read
    change embed (F.table _ _) = F.scale * T (y 0,(z 0,z 1)) (x 0,(z 3,z 2)) at firstRead
    change embed (G.table _ _) = G.scale * star (T (y 1,(z 0,z 1)) (x 1,(z 3,z 2))) at secondRead
    rw [firstRead, secondRead]
    ring
  simp_rw [summand]
  rw [← Finset.mul_sum, hostChannel_sum]
  simp only [mass, mul_assoc]

/-- Turn the actual adjoint at the same three slots to provide
the coefficient conjugate at the required ancillary cut. -/
def PlacedRectangular.leftHostChannelOfAdjoint (T : Matrix Triple Triple ℂ)
    (F : PlacedRectangular L embed (T.submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C)))
    (mate : PlacedRectangular L embed
      ((T.submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C))ᴴ)) :
    PlacedRectangular L embed
      ((unitaryHostChannel T).submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C)) :=
  PlacedRectangular.leftHostChannel T F (mate.transpose.congr rfl)

variable {tables : Set (Matrix C C K)}

variable {M : Matrix C C K}

end SymPlGH
