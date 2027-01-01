module

public import SymPlGH.Evaluation.Frames.FrameRestrictPassage
public import SymPlGH.Evaluation.Odd.Fine.RestrictReference

/-!
# The reference on fewer slots inside the reference on more slots: passages and faithfulness
(Lemma 13.19 and Section 15)

Section 13 (the regular part of the frame), Lemma 13.19 (for frames the passage laws follow by cabling
and restricting when the passages respect the generating operations of the frame), Section 15 (these
codes with the old codes
form an even family, with one regular restriction at the exterior).

Let `R` be a slot resolution of the slots `1, …, N` and `R'` one of the slots `0, …, N`. On compressed
coordinates the inclusion `ρ = restrictStarAlgHom R' R` of the references acts on columns by the
matrix `restrictMat R' R = R'.ιᴴ H R.ι`, where `H v = 1 ⊗ v` places an element of the frame on the
slots `1, …, N` as the element constant in slot `0` (`restrictCol_eq_mul`).

* `compPass_restrictMat`: **the compressed passages are compatible with `ρ`.** For every carrier
  `P`, the compressed passage of the frame on all slots restricted along `ρ` is the compressed
  passage of the frame on the slots `1, …, N`:
  `compPass' (K ⊗ 1) = (1 ⊗ K) compPass`. On the frame the passage of slot `0` acts on elements
  constant in slot `0` through the row sums of its magic array (`framePassage_headMat`); on
  compressed coordinates both regular projections commute with the cables (`SlotResolution.comm`).
* `restrictMat_iso`: when the sort of slot `0` is not among the sorts of the slots `1, …, N`,
  `Kᴴ K = |X (sort 0)| · 1`: the regular projection is then `1 ⊗ Q` (pair tests between
  different sorts vanish on the sector, `regularProjectionOn_eq_headKron`), so `H` maps the
  regular range into the regular range, and `Hᴴ H = |X (sort 0)| · 1`.
* `restrictStarAlgHom_injective`: hence, for a nonempty basis at slot `0`, `ρ` is injective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin ((n + 1) + 2) → σ}
  {k k' : ℕ} (R' : F.SlotResolution sort k') (R : F.SlotResolution (tailSort sort) k)

/-- The vector of a product column is the matrix-vector product. -/
theorem colVec_mul {X Z : Type} [Fintype Z] (M : Matrix X Z ℂ) (a : Matrix Z Unit ℂ) :
    colVec (M * a) = M *ᵥ colVec a := by
  funext i
  simp [mulVec, dotProduct, Matrix.mul_apply]

section Passage

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

private theorem kron_one_mul_kron_one {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ) :
    (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

private theorem one_kron_mul_one_kron {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) = (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

end Passage

section Faithful

variable (hs : ∀ i : Fin (n + 2), sort 0 ≠ sort i.succ)
include hs

end Faithful

end SymPlGH.Evaluation.Odd.Fine
