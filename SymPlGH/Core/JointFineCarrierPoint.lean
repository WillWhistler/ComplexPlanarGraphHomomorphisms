module

public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Core.JointTransparentCablePoint

/-!
# The joint point on a fine carrier

A transparent own-code point stays transparent under
orthonormal restriction of the carrier. The opposite
code is literal exchange on the fine-class carrier.
Their ordered product therefore passes the joint point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {D T X Y : Type*} [Fintype D] [Fintype T] [Fintype X] [Fintype Y]
  [DecidableEq D] [DecidableEq T] [DecidableEq X] [DecidableEq Y]

omit [Fintype T] [Fintype X] [DecidableEq T] [DecidableEq X] in
/-- A literal exchange passes every code point. -/
theorem coordinateCodeExchange_pointNatural (p : Matrix D Unit ℂ) :
    MatrixPassNatural unitCarrierPassage (coordinateCodeExchange (D := D) (X := Y)) p := by
  rw [matrixPassNatural_unitPoint_iff]
  intro a
  simp only [coordinateCodeExchange_block]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ no
    simp [no.symm]
  · simp

end SymPlGH.CopyPartition
