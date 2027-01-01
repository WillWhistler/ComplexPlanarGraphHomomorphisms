module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import SymPlGH.Core.SplitExpectationAtomChannel
public import SymPlGH.Core.SplitExpectationCodeAtoms
public import SymPlGH.Problem.Native.NativeCodeKrausAtoms
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue

/-!
# The diagonal physical read of the common expectation

Gather each pair of adjacent pins using the original COPY
vertices. The binary reads the sum of squared atom entries
on those physical colours, with the original placement scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

local notation "host" => neutralChannelWord side

theorem NativeCodePhysicalSchur.contourSide (i : Fin 4) : operatorContour (neutralChannelWord side) (neutralChannelWord side) i = side := by
  fin_cases i <;> rfl
open NativeCodePhysicalSchur

variable (G : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) 0 0)

def diagonalOutput :=
  G.gadget.gatherMarkedCopy (a := 2) (b := 1) side (fun _ => contourSide _)

def movedDiagonalOutput : ResidueBoundaryGadget R
    (copyGatherWord (a := 2) (b := 1) (operatorContour host host) side ∘
      (finAddFlip : Fin (2+1) ≃ Fin (1+2)).symm) :=
  (diagonalOutput G).rotateMarkedBoundary

theorem moved_side (i : Fin 3) :
    (copyGatherWord (a := 2) (b := 1) (operatorContour (neutralChannelWord side) (neutralChannelWord side)) side ∘
      (finAddFlip : Fin (2+1) ≃ Fin (1+2)).symm) i = side := by
  fin_cases i <;> rfl

def gatheredDiagonal :=
  (movedDiagonalOutput G).gatherMarkedCopy (a := 1) (b := 1) side (fun _ => moved_side _)

theorem gathered_word :
    copyGatherWord (a := 1) (b := 1)
      (copyGatherWord (a := 2) (b := 1) (operatorContour host host) side ∘
        (finAddFlip : Fin (2+1) ≃ Fin (1+2)).symm) side = host := by
  funext i
  fin_cases i <;> rfl

/-- Both diagonal identifications are native consecutive COPY
joins on the original four-port placement. -/
def MarkedRectangularOperator.physicalDiagonalRead : ResidueBoundaryGadget R host :=
  gathered_word ▸ gatheredDiagonal G

/-- The physical diagonal read is the table at doubled pins. -/
theorem MarkedRectangularOperator.physicalDiagonalRead_tensor (x y : Fin l ⊕ Fin r) :
    G.physicalDiagonalRead.tensor ![x,y] = G.table ![x,x] ![y,y] := by
  unfold physicalDiagonalRead gatheredDiagonal movedDiagonalOutput diagonalOutput
  rw [castMarkedWord_tensor,gatherMarkedCopy_tensor,rotateMarkedBoundary_tensor,gatherMarkedCopy_tensor]
  change G.gadget.tensor _ = G.gadget.tensor (operatorContour ![y,y] ![x,x])
  congr 1
  funext i
  fin_cases i <;> rfl

variable {I : Type} [Fintype I] [DecidableEq I]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

/-- The original expectation supplies the physical sum of
squares with both original colour pins free. -/
theorem exists_nativeSplitPhysicalSchur {T : Matrix (I × I) (I × I) ℂ}
    (member : T ∈ NativeAnchoredChannel.expectationFamily R host (physicalChannelNumbering colour) embed)
    (D : SplitExpectationModel I T) (one : ∀ a, D.multiplicity a = 1) :
    ∃ G : ResidueBoundaryGadget R host, ∃ s : P.field.K, s ≠ 0 ∧
      ∀ i j, embed (G.tensor (physicalChannelNumbering colour (i,j))) =
        embed s * ((∑ a, ‖D.codeAtom a i j‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨H,s,live,read⟩ := member.1.placement
  refine ⟨H.physicalDiagonalRead,s,live,fun i j => ?_⟩
  have table := congrArg (fun T : Matrix (I × I) (I × I) ℂ => T (i,i) (j,j)) read
  rw [show physicalChannelNumbering colour (i,j) = ![colour i,colour j] from rfl,
    H.physicalDiagonalRead_tensor]
  change embed (H.table ![colour i,colour i] ![colour j,colour j]) = embed s * T (i,i) (j,j) at table
  rw [table,congrArg (fun T : Matrix (I × I) (I × I) ℂ => T (i,i) (j,j))
    (D.normalizedGramChannel_codeAtoms one)]
  apply congrArg (embed s * ·)
  simp only [normalizedGramChannel,Nat.cast_one,inv_one,one_smul,adjacentChoiOperator,
    Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  change _ = Complex.ofRealHom (∑ a, ‖D.codeAtom a i j‖ ^ 2)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_pow]
  change D.codeAtom a i j * star (D.codeAtom a i j) =
    (‖D.codeAtom a i j‖ : ℂ) ^ 2
  exact Complex.mul_conj' _

namespace NativeUniformCodeModel

end NativeUniformCodeModel
end SymPlGH.TwoSorted
