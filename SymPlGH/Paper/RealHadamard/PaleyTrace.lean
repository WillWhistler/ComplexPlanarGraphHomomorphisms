module

public import SymPlGH.Paper.RealHadamard.Paley
public import SymPlGH.Paper.RealHadamard.PaleyCube

/-!
# The trace of the square of the transfer matrix (Lemma 49.3)

For the Paley matrix `H` of order twelve, with `D_L = diag(H(a,1))_a` and
`D_R = diag(H(1,a'))_{a'}`, the transfer matrix of the pinned path is
`A = D_L H D_R Hᵀ / 12`, a rational matrix of order twelve. The proof of Lemma 49.3 computes
`trace (A²) = -28/9`; since this is not an integer, no two powers of the orthogonal matrix `A`
are proportional.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open Matrix

/-- The Paley matrix of order twelve over `ℚ`. -/
def paleyRatTrace : Matrix (Fin 12) (Fin 12) ℚ := paley.map (Int.castRingHom ℚ)

/-- The transfer matrix is `A = (1/12) D_L H D_R Hᵀ`, with `D_L = diag(H(a,1))_a` and
`D_R = diag(H(1,a'))_{a'}`. -/
theorem paleyTransfer_eq :
    paleyTransfer = (1 / 12 : ℚ) • (diagonal (fun a => (paley a 1 : ℚ)) * paleyRatTrace *
      diagonal (fun a' => (paley 1 a' : ℚ)) * paleyRatTraceᵀ) := by
  have h : paleyTransferInt.map (Int.castRingHom ℚ) = diagonal (fun a => (paley a 1 : ℚ)) *
      paleyRatTrace * diagonal (fun a' => (paley 1 a' : ℚ)) * paleyRatTraceᵀ := by
    rw [paleyTransferInt, paleyMiddle, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.transpose_map,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rfl
  rw [paleyTransfer, h]

/-- **Lemma 49.3, the number its proof computes.** For `A = (1/12) D_L H D_R Hᵀ` built from
the Paley matrix `H` of order twelve, `trace (A²) = -28/9`. -/
theorem trace_paleyTransfer_sq :
    trace (((1 / 12 : ℚ) • (diagonal (fun a => (paley a 1 : ℚ)) * paleyRatTrace *
      diagonal (fun a' => (paley 1 a' : ℚ)) * paleyRatTraceᵀ)) ^ 2) = -28 / 9 := by
  rw [← paleyTransfer_eq, paleyTransfer_trace_sq]

end SymPlGH.Paper.RealHadamard
