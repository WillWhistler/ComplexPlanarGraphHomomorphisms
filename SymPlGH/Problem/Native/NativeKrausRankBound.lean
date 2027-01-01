module

public import SymPlGH.Problem.Native.NativeSaturatedKrausRange
public import SymPlGH.Problem.Native.NativeSaturatedAtomProjection

/-!
# Maximal rank of the native saturated currents

Every actual anchored channel on this cut has its Kraus columns
inside its saturated projection. The projection has exactly one
line for each common code atom.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open scoped Matrix Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s

/-- Under literal finite rays, the Kraus rank of every native
anchored channel is bounded by the common code's atom count. -/
theorem nativeKrausRank_le_blockCount {Z : Type} [Fintype Z]
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord[side] hostWord[side])).Finite)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (native : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed
      (normalizedGramChannel U mass))
    (mate : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed
      (normalizedGramChannel U mass)ᴴ) : (krausColumnFactor U).rank ≤ C.split.blockCount := by
  obtain ⟨_,_,_,Q,_,projection,rank,⟨c,cPos,rot⟩,_,_⟩ :=
    C.exists_nativeSaturatedAtomProjection complete inhabited finite native mate
  have kept := C.saturated_kraus_range U positive Q projection (c : ℂ) (Complex.ofReal_ne_zero.mpr cPos.ne') rot
  let A := adjointAdjacentFactor U
  have projection_mul : Q*A = A := by
    ext x z
    exact congrFun (kept z) x
  have h := Matrix.rank_mul_le_left Q A
  rw [projection_mul,rank] at h
  have starColumn : A = ((krausColumnFactor U)ᴴ)ᵀ := by
    ext x z
    rfl
  rwa [starColumn,Matrix.rank_transpose,Matrix.rank_conjTranspose] at h

end SymPlGH.TwoSorted.NativeUniformCodeModel
