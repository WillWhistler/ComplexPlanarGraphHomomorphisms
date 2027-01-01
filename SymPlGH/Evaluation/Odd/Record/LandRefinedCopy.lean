module

public import SymPlGH.Evaluation.Odd.Record.LandPlaceCutPinned

/-!
# The copy of a refined cut fixes the copy of the reader (Lemma 15.17)

Lemma 15.17 (the refined pieces `E_c D^Z_x Θ_i`).

For commuting idempotents `K` (the old cut) and `D^Z` (the place cut of the centre) on the pair word, read along a
matching `f` as `K₀` and `D`, the place cut on the copy is idempotent, commutes with `K₀`, and `K₀ D` fixes the reading
of `K D^Z Θ` (`refinedCopy_premises`): the premises `hDD`, `hDK`, `hΘ` of the left landing, once `D` is identified with
the reading of `D^Z_x`. The weights, right multiplications and slices of a pinned place cut can be reindexed along an
equivalence of the coordinates of the code (`pinnedPlaceCut_reindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **The premises `hDD`, `hDK`, `hΘ` of the landing from the refined cut on the pair word** (Lemma 15.17). -/
theorem refinedCopy_premises (f : J ≃ I) (K Dz Θ : Matrix I I ℂ) (hK : K * K = K) (hD : Dz * Dz = Dz)
    (hc : K * Dz = Dz * K) :
    Dz.submatrix f f * Dz.submatrix f f = Dz.submatrix f f ∧
      Dz.submatrix f f * K.submatrix f f = K.submatrix f f * Dz.submatrix f f ∧
      (K.submatrix f f * Dz.submatrix f f) * (K * Dz * Θ).submatrix f f = (K * Dz * Θ).submatrix f f := by
  refine ⟨submatrix_idem_equiv f Dz hD, (submatrix_comm_equiv f K Dz hc.symm), ?_⟩
  have hE : K * Dz * (K * Dz) = K * Dz := by
    calc K * Dz * (K * Dz) = K * (Dz * K) * Dz := by simp only [Matrix.mul_assoc]
      _ = K * K * (Dz * Dz) := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = K * Dz := by rw [hK, hD]
  rw [Matrix.submatrix_mul_equiv]
  exact submatrix_fix_of_idem_equiv f (K * Dz) Θ hE

variable {r Y₁ Y₂ H H' : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype H] [Fintype H']

/-- **A pinned place cut reindexed along an equivalence of the coordinates of the code.** -/
theorem pinnedPlaceCut_reindex (e : H ≃ H') (α β : Matrix r r ℂ) (w : H' × H' → ℂ) (Rr : H' → Matrix r r ℂ)
    (σ : H' → Matrix Y₁ Y₁ ℂ) :
    pinnedPlaceCut (Y₂ := Y₂) α β w Rr σ =
      pinnedPlaceCut (Y₂ := Y₂) α β (fun p => w (e p.1, e p.2)) (fun h => Rr (e h)) (fun h => σ (e h)) := by
  unfold pinnedPlaceCut
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Equiv.sum_comp e]

end SymPlGH.Evaluation.Odd.Record
