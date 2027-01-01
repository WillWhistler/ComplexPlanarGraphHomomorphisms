module

public import SymPlGH.Even.Direct.White.WhiteBigonLocal
public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners

/-!
# The checkerboard corners satisfy the white-bigon table

Lemma 14.4 and Theorem 14.10: the corners are the coordinate projection
`P_x = e_x e_xᵀ` and the normalized Hadamard column `Q_y = q⁻¹ H_{·y} H_{·y}^*`,
`checkerboardRowProjection` and `checkerboardColumnProjection`. Read with zero outside
`q`, they are of rank one with `Tr(P_x Q_y) = q⁻¹ |H_{xy}|² = q⁻¹` (the content of
`checkerboardTwoCornersTrace`), so a coupon table that prints them gives
`WhiteBigonLabels.Table A q⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q : ℕ}

/-- A `q × q` matrix read on natural indices, zero outside. -/
def natEntry (H : Matrix (Fin q) (Fin q) K) (a b : ℕ) : K :=
  if h : a < q ∧ b < q then H ⟨a,h.1⟩ ⟨b,h.2⟩ else 0

end SymPlGH.Record.Direct
