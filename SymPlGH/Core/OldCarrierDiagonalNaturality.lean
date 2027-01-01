module

public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.FiveRailExchangeLaws
public import SymPlGH.Core.MixedProbeCopyNaturality

/-!
# The diagonal through the whole old carrier

Both rails of a copied physical input have its original label.
The old carrier sees the product of two blocks in that column.
Their orthogonality leaves precisely the original passage on the
diagonal. Taking the genuine adjoint gives the diagonal reader.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
  (A : Matrix (I × D) (D × I) ℂ)

local notation "Id" => (1 : Matrix D D ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "C" => mixedProbePassage A (oppositeProbePassage A)
local notation "h" => oldCarrierPassageBlock A

/-- Naturality for the physical COPY gives the ordered product of
the blocks in each physical column. -/
theorem oldCarrierPhysicalColumn_mul_of_copyNatural
    (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    (copy : let S := secondProbeExchange A
      MatrixPassNatural (successiveCablePassage S S) S (δ)ᴴ)
    (i w z : I) :
    (h) w i * (h) z i = if w = z then (h) w i else 0 := by
  let S := secondProbeExchange A
  obtain ⟨sIso, sCoiso⟩ :=
    reindexPassage_unitary (Equiv.prodComm D I) (Equiv.prodComm I D) A iso coiso
  have projection (u v : I) := passageBlock_projection_of_copyNatural S sCoiso copy u v
  have resolution := passageBlock_columnResolution S sIso (fun u v => (projection u v).1) i i
  have fixed (u : I) : passageBlock S u i * passageBlock S u i = passageBlock S u i :=
    (projection u i).2.eq
  have unit : (∑ u, passageBlock S u i) = 1 := by
    simpa only [fixed, ite_true] using resolution
  exact product_eq_of_projection_sum (fun u => passageBlock S u i)
    (fun u => (projection u i).1) (fun u => (projection u i).2) unit w z

/-- Passing an input diagonal unit through the two rails gives
the original physical passage followed by a diagonal inclusion. -/
theorem oldCarrierTwoRail_coordinateCopy
    (column : ∀ i w z, (h) w i * (h) z i = if w = z then (h) w i else 0) :
    (C) * ((Id) ⊗ₖ (δ)) = ((δ) ⊗ₖ (Id)) * A := by
  apply (matrixCarrierNaturality_iff_block A (C) (δ)).mpr
  intro β α
  ext ⟨z, w⟩ i
  let R := passageBlock (C) β α
  let P := passageBlock A β α
  have input : (R * δ) (z, w) i = R (z, w) (i, i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i, i)]
    · simp [coordinateCopy]
    · intro j _ different
      simp [coordinateCopy, different]
    · simp
  have output : (δ * P) (z, w) i = if w = z then A (w, β) (α, i) else 0 := by
    rw [Matrix.mul_apply]
    by_cases same : w = z
    · subst w
      simp [coordinateCopy, Prod.mk.injEq, P, passageBlock]
    · rw [ite_eq_right same]
      apply Finset.sum_eq_zero
      intro j _
      have different : (z, w) ≠ (j, j) := fun eq =>
        same ((congrArg Prod.snd eq).trans (congrArg Prod.fst eq).symm)
      simp [coordinateCopy, different]
  change (R * δ) (z, w) i = (δ * P) (z, w) i
  rw [input, output]
  change (C) ((z, w), β) (α, (i, i)) = _
  rw [oldCarrierTwoRail_apply, column]
  by_cases same : w = z <;> simp [same, oldCarrierPassageBlock]

/-- Read a diagonal after crossing both rails. Unitarity turns the
original inclusion equation into this adjoint comparison. -/
theorem oldCarrierTwoRail_diagonalRead
    (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    (column : ∀ i w z, (h) w i * (h) z i = if w = z then (h) w i else 0) :
    A * ((Id) ⊗ₖ (δ)ᴴ) = ((δ)ᴴ ⊗ₖ (Id)) * (C) := by
  obtain ⟨dualIso, dualCoiso⟩ := oppositeProbePassage_unitary A iso coiso
  have cableIso := (mixedProbePassage_unitary A (oppositeProbePassage A) iso coiso dualIso dualCoiso).1
  have reflect : ((Id) ⊗ₖ (δ)ᴴ) * (C)ᴴ = Aᴴ * ((δ)ᴴ ⊗ₖ (Id)) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose (oldCarrierTwoRail_coordinateCopy A column)
  calc
    _ = A * (((Id) ⊗ₖ (δ)ᴴ) * (C)ᴴ) * (C) := by
      simp only [Matrix.mul_assoc, cableIso, Matrix.mul_one]
    _ = _ := by rw [reflect, ← Matrix.mul_assoc A, coiso, Matrix.one_mul]

end SymPlGH.CopyPartition
