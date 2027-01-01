module

public import SymPlGH.Problem.CurrentMatrixHostCube

/-!
# The marked source cube on a transparent carrier

The same nonzero transparent vector anchors both marked passages.
The five-rail return acts directly on the original carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {C X : Type} [Fintype C] [Fintype X] [DecidableEq C] [DecidableEq X] [Nonempty C]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) C ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) C ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
  {pCur : Fin a → D.residuePalette.PortCurrent} {qCur : Fin b → D.residuePalette.PortCurrent}
  {xCur : Fin n → D.residuePalette.PortCurrent}

local notation "read" => D.presentation.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)

/-- Common transparent carrier vectors permit the two physical
five-rail return projections to be unrailed on the same source. -/
theorem checkerboardSourceCube_of_markedTransparentCarrier
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    {S : Matrix C C ℂ} (hadamard : S.IsHadamard)
    {L R : Matrix (X × C) (C × X) ℂ}
    (lBlocks : CheckerboardBlockProjections L) (rBlocks : CheckerboardBlockProjections R)
    (ξ : X → ℂ) (live : ξ ≠ 0)
    (pointL : ∀ i, passageBlock L i i *ᵥ ξ = ξ)
    (pointR : ∀ i, passageBlock R i i *ᵥ ξ = ξ)
    (exchange : checkerboardSourceCrossing S ∈ D.currentCodeMapBank (Fin.append p q) (Fin.append q p)
      (Fin.append pCur qCur) (Fin.append qCur pCur) (orderedProductChart J K) (orderedProductChart K J))
    (rightCable : R ∈ D.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append pCur xCur) (Fin.append xCur pCur) (orderedProductChart J H) (orderedProductChart H J))
    (leftCable : L ∈ D.currentCodeMapBank (Fin.append q x) (Fin.append x q)
      (Fin.append qCur xCur) (Fin.append xCur qCur) (orderedProductChart K H) (orderedProductChart H K))
    (copyR : coordinateCopy (C := C) ∈ D.currentCodeMapBank p (Fin.append p p) pCur (Fin.append pCur pCur)
      J (orderedProductChart J J))
    (copyL : coordinateCopy (C := C) ∈ D.currentCodeMapBank q (Fin.append q q) qCur (Fin.append qCur qCur)
      K (orderedProductChart K K))
    (wireR : Id[C] ∈ D.currentCodeMapBank p p pCur pCur J J)
    (wireL : Id[C] ∈ D.currentCodeMapBank q q qCur qCur K K)
    (wireHost : Id[X] ∈ D.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ i a, read (D.presentation.leftFields.get (mirror.leftLabel i) a) =
      star (read (D.presentation.leftFields.get i a)))
    (right : ∀ i b, read (D.presentation.rightFields.get (mirror.rightLabel i) b) =
      star (read (D.presentation.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fiveRailWord p q x) (fiveRailWord p q x))).Finite) :
    successiveCablePassage L R *
        (checkerboardSourceCrossing S ⊗ₖ Id[X]) =
      (Id[X] ⊗ₖ checkerboardSourceCrossing S) *
        successiveCablePassage R L := by
  let cross := checkerboardSourceCrossing S
  have firstCopy : MatrixPassNatural (successiveCablePassage cross cross) cross (coordinateCopy (C := C))ᴴ :=
    (matrixPassNatural_copyProduct_iff _).mpr (checkerboardSourceCrossing_blocks hadamard).rowProduct
  have secondCopy : MatrixPassNatural (successiveCablePassage (secondProbeExchange cross) (secondProbeExchange cross))
      (secondProbeExchange cross) (coordinateCopy (C := C))ᴴ := by
    dsimp only [cross]
    rw [secondProbeExchange_checkerboardSourceCrossing]
    exact (matrixPassNatural_copyProduct_iff _).mpr (checkerboardSourceCrossing_blocks hadamard.transpose).rowProduct
  have right_copy := (matrixPassNatural_copyProduct_iff _).mpr rBlocks.rowProduct
  have leftCopy := (matrixPassNatural_copyProduct_iff _).mpr lBlocks.rowProduct
  have iso := checkerboardSourceCrossing_unitary hadamard
  have braid := D.probeHalfBraid_of_currentHost ji ki hi cross R L iso.1 iso.2
    rBlocks.unitary.2 lBlocks.unitary.2 firstCopy secondCopy right_copy leftCopy
    (checkerboardSourceCrossing_exchangeUnits hadamard) ξ live pointR pointL
    exchange rightCable leftCable copyR copyL wireR wireL wireHost
    mirror edges left right conj compatible finite
  exact (probeHalfBraid_iff_cableNatural cross R L).mp braid

end SymPlGH.TwoSorted.FramedProductData
