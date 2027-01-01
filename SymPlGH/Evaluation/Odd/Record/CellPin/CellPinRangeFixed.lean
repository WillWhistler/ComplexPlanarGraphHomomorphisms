module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinRule
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The pinned summand lies in the range of the realization of the word of the pins (Section 15)

See Section 15.

* `copyTransport_rproj_eq`: the transport of the range projection of a word of all the shores is the transport of
  its identity;
* `copyRangeFixed_of_pinned`: **a summand `P M Pᴴ` read on the base word of `U` lies in the range of the realization
  of `U`** when `P` is resolved by merges `m_i` (`Σ m_i m_iᴴ = 1`) into transports of maps into `U`
  (`P m_i = T(h_i)` read on the coordinates): the transport of the identity of `U` absorbs every `T(h_i)`, hence `P`,
  and is self-adjoint (the premise `hEG` of the rule at the word of the pins, with `h_i` the pinned merges).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw

/-- **The transport of the range projection of a word of all the shores is the transport of its identity.** -/
theorem copyTransport_rproj_eq (U : Detectors.Alpha.AWords (FObjY)) :
    copyTransportE Y ((FAlphY).rproj U) = (FCTY) (𝟙 U) :=
  (congrArg (copyTransportE Y) ((FAlphY).realize_id U)).symm

/-- **A conjugate `P M Pᴴ` is fixed by a self-adjoint `T` on both sides** when `P` is resolved by maps `m_i` with
`Σ m_i m_iᴴ = 1` into maps `P m_i` that `T` fixes on the left. -/
theorem fix_of_resolved {I Z K Ix : Type} [Fintype I] [Fintype Z] [DecidableEq Z] [Fintype K] [Fintype Ix]
    (T : Matrix I I ℂ) (Pm : Matrix I Z ℂ) (tm : Ix → Matrix Z K ℂ) (htm : ∑ i, tm i * (tm i)ᴴ = 1)
    (hT : ∀ i, T * (Pm * tm i) = Pm * tm i) (hTs : Tᴴ = T) (Sm : Matrix I I ℂ) (Mi : Matrix Z Z ℂ)
    (hS : Sm = Pm * Mi * Pmᴴ) : T * Sm = Sm ∧ Sm * T = Sm := by
  have hP : T * Pm = Pm := by
    have e1 : Pm = ∑ i, Pm * tm i * (tm i)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_sum, htm, Matrix.mul_one]
    rw [e1, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, hT i]
  refine ⟨?_, ?_⟩
  · rw [hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  · rw [hS, Matrix.mul_assoc, ← hTs, ← Matrix.conjTranspose_mul, hP]

/-- `fix_of_resolved` read through a reindexing `ψ` of the coordinates. -/
theorem fix_of_resolved_reindex {I I' Z K Ix : Type} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
    [Fintype Z] [DecidableEq Z] [Fintype K] [Fintype Ix] (T : Matrix I' I' ℂ) (ψ : I ≃ I') (Pm : Matrix I Z ℂ)
    (tm : Ix → Matrix Z K ℂ) (htm : ∑ i, tm i * (tm i)ᴴ = 1) (Th : Ix → Matrix I K ℂ)
    (hT : ∀ i, Pm * tm i = Th i) (hk : ∀ i, T.submatrix ψ ψ * Th i = Th i) (hTs : Tᴴ = T)
    (Sm : Matrix I I ℂ) (Mi : Matrix Z Z ℂ) (hS : Sm = Pm * Mi * Pmᴴ) :
    T * Matrix.reindex ψ ψ Sm = Matrix.reindex ψ ψ Sm ∧ Matrix.reindex ψ ψ Sm * T = Matrix.reindex ψ ψ Sm := by
  have hT' : ∀ i, T.submatrix ψ ψ * (Pm * tm i) = Pm * tm i := fun i => by rw [hT i, hk i]
  have hTs' : (T.submatrix ψ ψ)ᴴ = T.submatrix ψ ψ := by rw [Matrix.conjTranspose_submatrix, hTs]
  have hf := fix_of_resolved _ Pm tm htm hT' hTs' Sm Mi hS
  have hb : (T.submatrix ψ ψ).submatrix ψ.symm ψ.symm = T := by
    rw [Matrix.submatrix_submatrix, ψ.self_comp_symm, Matrix.submatrix_id_id]
  rw [Matrix.reindex_apply]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hb]
    rw [Matrix.submatrix_mul_equiv, hf.1]
  · conv_lhs => rw [← hb]
    rw [Matrix.submatrix_mul_equiv, hf.2]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
