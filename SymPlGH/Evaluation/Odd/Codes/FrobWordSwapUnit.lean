module

public import SymPlGH.Evaluation.Odd.Codes.FrobWordSwapRead

/-!
# The units pass the crossing of two words (Section 13)

Section 13.

The unit of the second word beside the first word, crossed, is the unit of the second word before the first word
(`wordSwap_unit`; in coordinates the unit is the constant column and the crossing exchanges the parts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The unit of the second word passes the crossing of two words.** -/
theorem wordSwap_unit (w v : List σ) :
    F.nilInv w ≫ (𝟙 (⟨w⟩ : F.Diag) ⊗ₘ F.wordUnit v) ≫ F.wordSwap w v = F.wordUnit v ⊗ₘ 𝟙 (⟨w⟩ : F.Diag) := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp]
  show C.read (w ++ v) (v ++ w) (F.wordSwap w v) * C.read (w ++ []) (w ++ v) (𝟙 (⟨w⟩ : F.Diag) ⊗ₘ F.wordUnit v) *
      C.read w (w ++ []) (F.nilInv w) = C.read ([] ++ w) (v ++ w) (F.wordUnit v ⊗ₘ 𝟙 (⟨w⟩ : F.Diag))
  rw [read_wordSwap, C.read_kron, C.read_kron, C.read_id, C.read_wordUnit, C.read_nilInv]
  ext p q
  obtain ⟨⟨y, x⟩, rfl⟩ := (wordAppend C.X v w).symm.surjective p
  have he : (wordSwapRead C w v).symm ((wordAppend C.X v w).symm (y, x)) = (wordAppend C.X w v).symm (x, y) := by
    rw [Equiv.symm_apply_eq, wordSwapRead_apply]
  rw [ofEquiv_mul, mul_ofEquiv]
  simp only [Matrix.submatrix_apply, id, he, Equiv.apply_symm_apply]
  show (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) x (wordAppend C.X w [] ((wordNil C.X w).symm q)).1 *
      unitColumn (wordOf C.X v) y (wordAppend C.X w [] ((wordNil C.X w).symm q)).2 =
    unitColumn (wordOf C.X v) y (wordAppend C.X [] w q).1 *
      (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) x (wordAppend C.X [] w q).2
  rw [wordAppend_nil, Equiv.apply_symm_apply]
  change (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) x q * 1 = 1 * (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) x q
  ring

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
