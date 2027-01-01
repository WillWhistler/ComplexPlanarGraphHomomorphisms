module

public import SymPlGH.Hardness.Ordinary.ChartData

/-!
# The band `S̃_G` and its range `C'`

Sections 34 and 37, on the data of a
separated chart.

With `v_j = U_i(·, j)/√h` (`curVec`), the range `C'` of the band consists,
in a sector `(i, j)`, of the matrices on colours
`[i_u = i_v = i] [p_u = p_v] A(x_u, x_v) v_j(a_u) conj v_j(a_v)`,
`A ∈ M_m`. Its basis (`bandBasis`) is indexed by `ν = (i, j, x₀, y₀)`:
`B_ν(u, v) = s^{-1/2} [i_u = i_v = i] [p_u = p_v] [x_u = x₀] [x_v = y₀]
v_j(a_u) conj v_j(a_v)`. The band with its two outputs made even by the
chord (`S̃_G`, Lemma 37.4) sends the code basis vector of `ν` to `B_ν`
(`bandMap`); the operator space `C'` is the span of the `B_ν`
(`bandRange`). `BandIsometry C` is the statement that the band is an
isometry onto `C'` for the Hilbert–Schmidt inner product: the `B_ν` are
orthonormal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The hidden current vector `v_k = U_i(·, k)/√h`. -/
def curVec (i k a : Fin C.h) : ℂ := C.U i a k / (Real.sqrt C.h : ℂ)

/-- An index `ν = (i, j, x₀, y₀)` of the basis of `C'`. -/
abbrev BandIndex := Fin C.h × Fin C.h × Cube C.e × Cube C.e

/-- **The basis of `C'`**: `B_ν(u, v) = s^{-1/2} [i_u = i_v = i] [p_u = p_v]
[x_u = x₀] [x_v = y₀] v_j(a_u) conj v_j(a_v)`. -/
def bandBasis (ν : BandIndex C) (u v : Fin L.order) : ℂ :=
  if (C.label u).1 = ν.1 ∧ (C.label v).1 = ν.1 ∧ (C.label u).2.1 = (C.label v).2.1 ∧
      (C.label u).2.2.1 = ν.2.2.1 ∧ (C.label v).2.2.1 = ν.2.2.2 then
    ((Real.sqrt C.s : ℂ))⁻¹ * curVec C ν.1 ν.2.1 (C.label u).2.2.2 *
      conj (curVec C ν.1 ν.2.1 (C.label v).2.2.2)
  else 0

end SymPlGH.Hardness.Ordinary.Moments
