module

public import SymPlGH.Evaluation.Frames.CodeFamily
public import SymPlGH.Core.OwnCodeExchangeLaws
public import SymPlGH.Core.CopyUnitPlacement
public import SymPlGH.Core.ProbeCopyBlocks

/-!
# The self-passage of a code as a two-port exchange

See Lemma 13.19 (the codes and their self-passages). The one-code regular
opening (Core/PhysicalCopyPartitionComparison, Core/PhysicalRegular*) is stated for an exchange
`R` on the two-port space `Fin 2 → C` with the hypotheses `R R = 1`, the adjacent braid relation,
`Rᴴ = R`, `R(e_c ⊗ e_c) = e_c ⊗ e_c`, naturality for COPY and the unit flip. This file reads the
self-passage of each code of a `CodeFamily` on two ports (`CodeFamily.selfPorts`) and derives
these hypotheses from the fields of the family: unitarity and opposite passages give the square
and self-adjointness, the half-braid of the code with itself gives the braid relation
(`satisfiesAdjacentBraid_of_selfProbeHalfBraid`), the column products of the magic array give
naturality for COPY, `fixesCopy` gives the fixed copied pairs, and the row sums give the unit flip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ)

/-- The self-passage of the code `s` on the two-port space. -/
def selfPorts : Matrix (Fin 2 → F.X s) (Fin 2 → F.X s) ℂ :=
  (F.cross s s).submatrix (twoCodeIndex (F.X s)) (twoCodeIndex (F.X s))

/-- The self-crossing of a sort squares to the identity. -/
theorem cross_self_square : F.cross s s * F.cross s s = 1 := by
  have h := (F.unitary s s).1
  rwa [← F.opposite s s] at h

/-- The self-passage of a code as a two-port exchange squares to the identity. -/
theorem selfPorts_square : F.selfPorts s * F.selfPorts s = 1 := by
  rw [selfPorts, Matrix.submatrix_mul_equiv, cross_self_square, Matrix.submatrix_one_equiv]

/-- The self-passage of a code as a two-port exchange is self-adjoint. -/
theorem selfPorts_adjoint : (F.selfPorts s)ᴴ = F.selfPorts s := by
  rw [selfPorts, Matrix.conjTranspose_submatrix, ← F.opposite s s]

/-- The self-passage of a code satisfies the adjacent braid relation. -/
theorem selfPorts_braid : SatisfiesAdjacentBraid (F.selfPorts s) :=
  satisfiesAdjacentBraid_of_selfProbeHalfBraid (F.cross s s) (F.braid s s s)

/-- The self-passage of a code fixes every constant pair `(c, c)`. -/
theorem selfPorts_fix (c : F.X s) (x : Fin 2 → F.X s) :
    F.selfPorts s x (fun _ => c) = if x = (fun _ => c) then 1 else 0 := by
  have h := congrFun (congrFun (F.fixesCopy s) (x 0, x 1)) c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, copyMatrix] at h
  have hsum : (∑ a, ∑ b, F.cross s s (x 0, x 1) (a, b) *
      (if a = c ∧ b = c then (1 : ℂ) else 0)) = F.cross s s (x 0, x 1) (c, c) := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; simp [ha]
    · simp
  rw [hsum] at h
  change F.cross s s (x 0, x 1) (c, c) = _
  rw [h]
  have iff : x = (fun _ => c) ↔ x 0 = c ∧ x 1 = c := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  by_cases hx : x = (fun _ => c)
  · simp only [and_self, hx, ↓reduceIte]
  · have h' : ¬ (x 0 = c ∧ x 1 = c) := fun e => hx (iff.mpr e)
    simp only [h', hx, ↓reduceIte]

/-- The self-crossing of a sort is natural for the successive cable passage. -/
theorem cross_self_copyNatural :
    MatrixPassNatural (F.cross s s) (successiveCablePassage (F.cross s s) (F.cross s s))
      (coordinateCopy (C := F.X s)) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨v₁, v₂⟩ u
  have lhs : (∑ w : F.X s × F.X s, coordinateCopy (C := F.X s) w u •
      passageBlock (successiveCablePassage (F.cross s s) (F.cross s s)) (v₁, v₂) w) =
      passageBlock (F.cross s s) v₁ u * passageBlock (F.cross s s) v₂ u := by
    rw [Finset.sum_eq_single (u, u)]
    · simp [coordinateCopy, passageBlock_successiveCablePassage]
    · intro w _ hw
      have : coordinateCopy (C := F.X s) w u = 0 := by
        simp only [coordinateCopy]
        rcases w with ⟨a, b⟩
        by_cases ha : a = u <;> by_cases hb : b = u <;> simp_all
      simp [this]
    · simp
  have rhs : (∑ w : F.X s, coordinateCopy (C := F.X s) (v₁, v₂) w • passageBlock (F.cross s s) w u) =
      if v₁ = v₂ then passageBlock (F.cross s s) v₁ u else 0 := by
    by_cases h : v₁ = v₂
    · subst h
      rw [Finset.sum_eq_single v₁]
      · simp [coordinateCopy]
      · intro w _ hw; simp [coordinateCopy, Ne.symm hw]
      · simp
    · simp only [coordinateCopy, h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases e : (v₁, v₂) = (x, x)
      · exact absurd ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm) h
      · simp [e]
  rw [lhs, rhs, (F.magic s s).columnProduct]

/-- The self-passage of a code is natural for copying. -/
theorem selfPorts_natural : SatisfiesCopyNaturality (F.selfPorts s) :=
  satisfiesCopyNaturality_of_selfProbeCopy (F.cross s s) (F.cross_self_copyNatural s)

/-- The self-passage of a code satisfies the copy-unit flip relation. -/
theorem selfPorts_flip : SatisfiesCopyUnitFlip (F.selfPorts s) := by
  intro c
  funext y
  simp only [mulVec, dotProduct, selfPorts, Matrix.submatrix_apply]
  rw [← (twoCodeIndex (F.X s)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  have read : ∀ a b : F.X s, ((twoCodeIndex (F.X s)).symm (a, b)) 1 = b := fun _ _ => rfl
  simp only [read, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have row := congrFun (congrFun ((F.magic s s).rowSum (y 1)) (y 0)) c
  simp only [Matrix.sum_apply, Matrix.one_apply] at row
  change (∑ a, passageBlock (F.cross s s) (y 1) a (y 0) c) = _
  rw [row]

end CodeFamily

end SymPlGH.Evaluation.Frames
