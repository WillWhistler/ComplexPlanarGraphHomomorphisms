module

public import SymPlGH.Problem.CurrentFiveRailReturn
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# The first-source cube on the original marked matrix host

The matrix identity is the common transparent vector. The
five-rail construction acts on the placed doubled passages,
keeping the two host currents separate at the fixed contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]

omit [Nonempty C] in
/-- Reading the second probe of the source crossing uses the
transposed original Hadamard table. -/
theorem secondProbeExchange_checkerboardSourceCrossing (S : Matrix C C ℂ) :
    secondProbeExchange (checkerboardSourceCrossing S) = checkerboardSourceCrossing Sᵀ := by
  ext ⟨u,v⟩ ⟨z,w⟩
  simp only [secondProbeExchange,Matrix.submatrix_apply,Equiv.prodComm_apply,
    checkerboardSourceCrossing,Matrix.of_apply,checkerboardEncoderPhase_apply,Matrix.transpose_apply,
    Prod.swap_prod_mk,star_mul,star_star]
  ring

/-- The two unit flips follow from the Hadamard row sum in the
corresponding orientation of the source crossing. -/
theorem checkerboardSourceCrossing_exchangeUnits {S : Matrix C C ℂ} (hadamard : S.IsHadamard) :
    ProbeExchangeUnits (checkerboardSourceCrossing S) := by
  constructor
  · intro u v z
    have h := congrArg (fun M : Matrix C C ℂ => M u z) (checkerboardSourceCrossing_probeUnit hadamard v)
    simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using h
  · intro u v w
    change (∑ z, secondProbeExchange (checkerboardSourceCrossing S) (v,u) (z,w)) = _
    rw [secondProbeExchange_checkerboardSourceCrossing]
    have h := congrArg (fun M : Matrix C C ℂ => M v w)
      (checkerboardSourceCrossing_probeUnit hadamard.transpose u)
    simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using h

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {C X : Type} [Fintype C] [Fintype X] [DecidableEq C] [DecidableEq X] [Nonempty C] [Nonempty X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) C ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) C ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) (X × X) ℂ}
  {pCur : Fin a → D.residuePalette.PortCurrent} {qCur : Fin b → D.residuePalette.PortCurrent}
  {xCur : Fin n → D.residuePalette.PortCurrent}

local notation "read" => D.presentation.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)

/-- The original marked cable placements and the source exchange
supply the source-preserving cube on the occupied matrix host. -/
theorem checkerboardMatrixHostCube_of_markedCables
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    {S : Matrix C C ℂ} (hadamard : S.IsHadamard)
    {L R : Matrix (X × C) (C × X) ℂ}
    (lBlocks : CheckerboardBlockProjections L) (rBlocks : CheckerboardBlockProjections R)
    (exchange : checkerboardSourceCrossing S ∈ D.currentCodeMapBank (Fin.append p q) (Fin.append q p)
      (Fin.append pCur qCur) (Fin.append qCur pCur) (orderedProductChart J K) (orderedProductChart K J))
    (rightCable : mixedProbePassage R R ∈ D.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append pCur xCur) (Fin.append xCur pCur) (orderedProductChart J H) (orderedProductChart H J))
    (leftCable : mixedProbePassage L L ∈ D.currentCodeMapBank (Fin.append q x) (Fin.append x q)
      (Fin.append qCur xCur) (Fin.append xCur qCur) (orderedProductChart K H) (orderedProductChart H K))
    (copyR : coordinateCopy (C := C) ∈ D.currentCodeMapBank p (Fin.append p p) pCur (Fin.append pCur pCur)
      J (orderedProductChart J J))
    (copyL : coordinateCopy (C := C) ∈ D.currentCodeMapBank q (Fin.append q q) qCur (Fin.append qCur qCur)
      K (orderedProductChart K K))
    (wireR : Id[C] ∈ D.currentCodeMapBank p p pCur pCur J J)
    (wireL : Id[C] ∈ D.currentCodeMapBank q q qCur qCur K K)
    (wireHost : Id[X × X] ∈ D.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ i a, read (D.presentation.leftFields.get (mirror.leftLabel i) a) =
      star (read (D.presentation.leftFields.get i a)))
    (right : ∀ i b, read (D.presentation.rightFields.get (mirror.rightLabel i) b) =
      star (read (D.presentation.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fiveRailWord p q x) (fiveRailWord p q x))).Finite) :
    successiveCablePassage (mixedProbePassage L L) (mixedProbePassage R R) *
        (checkerboardSourceCrossing S ⊗ₖ Id[X × X]) =
      (Id[X × X] ⊗ₖ checkerboardSourceCrossing S) *
        successiveCablePassage (mixedProbePassage R R) (mixedProbePassage L L) := by
  let cross := checkerboardSourceCrossing S
  let U := mixedProbePassage R R
  let V := mixedProbePassage L L
  have firstCopy : MatrixPassNatural (successiveCablePassage cross cross) cross (coordinateCopy (C := C))ᴴ :=
    (matrixPassNatural_copyProduct_iff _).mpr (checkerboardSourceCrossing_blocks hadamard).rowProduct
  have secondCopy : MatrixPassNatural (successiveCablePassage (secondProbeExchange cross) (secondProbeExchange cross))
      (secondProbeExchange cross) (coordinateCopy (C := C))ᴴ := by
    dsimp only [cross]
    rw [secondProbeExchange_checkerboardSourceCrossing]
    exact (matrixPassNatural_copyProduct_iff _).mpr (checkerboardSourceCrossing_blocks hadamard.transpose).rowProduct
  have naturalU := mixedProbePassage_copyNatural R rBlocks.unitary.1 rBlocks.unitary.2
    ((matrixPassNatural_copyProduct_iff _).mpr rBlocks.rowProduct) rBlocks.rowSum
  have naturalV := mixedProbePassage_copyNatural L lBlocks.unitary.1 lBlocks.unitary.2
    ((matrixPassNatural_copyProduct_iff _).mpr lBlocks.rowProduct) lBlocks.rowSum
  let ξ := entries (1 : Matrix X X ℂ)
  have live : ξ ≠ 0 := by
    intro zero
    obtain ⟨i⟩ := ‹Nonempty X›
    have h := congrFun zero (i,i)
    simp [ξ,entries] at h
  have pointU (i : C) : passageBlock U i i *ᵥ ξ = ξ := by
    simpa only [U, ξ, ite_true] using mixedProbePassage_transparentIdentity R rBlocks.unitary.1 rBlocks.hermitian i i
  have pointV (i : C) : passageBlock V i i *ᵥ ξ = ξ := by
    simpa only [V, ξ, ite_true] using mixedProbePassage_transparentIdentity L lBlocks.unitary.1 lBlocks.hermitian i i
  have iso := checkerboardSourceCrossing_unitary hadamard
  have braid := D.probeHalfBraid_of_currentHost ji ki hi cross U V iso.1 iso.2
    (mixedProbePassage_blocks R R rBlocks rBlocks).unitary.2
    (mixedProbePassage_blocks L L lBlocks lBlocks).unitary.2
    firstCopy secondCopy naturalU naturalV (checkerboardSourceCrossing_exchangeUnits hadamard)
    ξ live pointU pointV exchange rightCable leftCable copyR copyL wireR wireL wireHost
    mirror edges left right conj compatible finite
  exact (probeHalfBraid_iff_cableNatural cross U V).mp braid

end SymPlGH.TwoSorted.FramedProductData
