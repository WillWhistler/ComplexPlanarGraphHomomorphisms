module

public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Core.Physical.PhysicalTupleProjectionAlgebraic
public import SymPlGH.Even.Direct.LetterCoordinates

/-!
# A slot resolution with algebraic coordinates (Lemma 13.27)

When the crossings of a code family have algebraic entries, so do the fused crossing, its
regular projection `Q` and the projection `Λ Q` of the frame on a sector. Orthonormal coordinates
of `Λ Q` can then be chosen with algebraic entries (`exists_algebraicRangeChart`), and the slot
resolution built on them (`slotResolutionOfCoordinates`) has algebraic coordinates `ι`.

* `CodeFamily.fusedCross_algebraic`, `CodeFamily.fQ_algebraic`,
  `CodeFamily.slotResolution_exists_algebraic`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

private theorem isAlgebraic_ite (p : Prop) [Decidable p] :
    IsAlgebraic ℚ (if p then (1 : ℂ) else 0) := by
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- The fused crossing of a family with algebraic crossings has algebraic entries. -/
theorem fusedCross_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (p q : F.Pt × F.Pt) : IsAlgebraic ℚ (F.fusedCross p q) := by
  change IsAlgebraic ℚ (F.fusedBlock p.2 q.1 p.1 q.2)
  unfold fusedBlock
  split
  · rw [blockDiagonal'_apply]
    split
    · exact alg _ _ _ _
    · exact isAlgebraic_zero
  · exact isAlgebraic_zero

/-- The regular projection of the fused code of a family with algebraic crossings has algebraic
entries. -/
theorem fQ_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) (m : ℕ)
    (u v : Fin (m + 2) → F.Pt) : IsAlgebraic ℚ (F.fQ m u v) :=
  physicalDistinctTupleProjection_algebraic _ _ _ _ _ _
    (fun _ _ => F.fusedCross_algebraic alg _ _) u v

/-- **(Lemma 13.27) with algebraic coordinates**: with as many slots of each sort as points of its
code, and crossings with algebraic entries, the regular range of the frame carries a slot
resolution whose coordinates `ι` have algebraic entries. -/
theorem slotResolution_exists_algebraic {n : ℕ} (sort : Fin (n + 2) → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) :
    ∃ (k : ℕ) (R : F.SlotResolution sort k), ∀ x i, IsAlgebraic ℚ (R.ι x i) := by
  obtain ⟨Eidem, Eadj⟩ := F.sortRegular_herm_idem sort
  obtain ⟨k₀, ι₀, iso₀, range₀⟩ := hermitianProjection_coordinates _ Eidem Eadj
  have algE : ∀ u v, IsAlgebraic ℚ ((F.sortProjection sort * F.fQ n) u v) := by
    intro u v
    rw [sortProjection, diagonal_mul]
    exact (isAlgebraic_ite _).mul (F.fQ_algebraic alg n u v)
  obtain ⟨S, _, _, J, isoJ, rangeJ, algJ⟩ :=
    SymPlGH.Record.Direct.exists_algebraicRangeChart ι₀ iso₀ (by rw [range₀]; exact algE)
  let e := Fintype.equivFin S
  let ιV : Matrix (Fin (n + 2) → F.Pt) (Fin (Fintype.card S)) ℂ := J.submatrix id e.symm
  have hiso : ιVᴴ * ιV = 1 := by
    change (J.submatrix id e.symm)ᴴ * J.submatrix id e.symm = 1
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, isoJ,
      submatrix_one_equiv]
  have hrange : ιV * ιVᴴ = F.sortProjection sort * F.fQ n := by
    change J.submatrix id e.symm * (J.submatrix id e.symm)ᴴ = _
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e.symm.bijective, submatrix_id_id,
      rangeJ, range₀]
  refine ⟨Fintype.card S, F.slotResolutionOfCoordinates sort full ιV hiso hrange, ?_⟩
  intro x i
  rw [slotResolutionOfCoordinates_ι, Matrix.mul_apply]
  refine mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun v _ => ?_)
  refine mem_algebraicClosure_iff.mpr (IsAlgebraic.mul ?_ (algJ v (e.symm i)))
  rw [conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one, star_zero]
  exact isAlgebraic_ite _

end SymPlGH.Evaluation.Frames.CodeFamily
