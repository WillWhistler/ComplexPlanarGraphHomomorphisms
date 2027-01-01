module

public import SymPlGH.Problem.Masked.MaskedFineTraceChart
public import SymPlGH.Problem.Placed.PlacedFineProjectionTable

/-!
# Restricting the original host inclusion to fine classes
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {S T : Finset (Fin q)}

local notation "H" => (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j))

/-- The positive host normalization from the two class widths and
the count of original colours. -/
def fineHostRoot (S T : Finset (Fin q)) : ℂ :=
  (Real.sqrt (q : ℝ) : ℂ) * (hadamardClassScale (Width S) * hadamardClassScale (Width T))

/-- The fine host root times its conjugate equals the fine host norm. -/
theorem fineHostRoot_sq (S T : Finset (Fin q)) :
    star (fineHostRoot S T) * fineHostRoot S T = fineHostNorm S T := by
  let r := (Real.sqrt (q : ℝ) : ℂ)
  let u := hadamardClassScale (Width S)
  let v := hadamardClassScale (Width T)
  have r₁ : star r = r := Complex.conj_ofReal _
  have r₂ : r * r = (q : ℂ) := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  change star (r * (u * v)) * (r * (u * v)) = fineHostNorm S T
  simp only [star_mul, r₁, u, v, hadamardClassScale_adjoint]
  calc
    _ = (r * r) * ((u * u) * (v * v)) := by ring
    _ = _ := by
      simp only [r₂, u, v, hadamardClassScale_mul_self, fineHostNorm, Fintype.card_fin]

end SymPlGH.TwoSorted
