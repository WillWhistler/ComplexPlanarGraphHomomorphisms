module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourStarterSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykZeroProductSpectrum

/-!
# Exact complex matrix for the physical degree-three starter

The right starter prints the actual degree-three transfer followed by
the generator. The resulting two-by-two transition over the original
field embeds as the displayed complex M₁,₂ matrix. A nonsingular
unequal-norm spectrum of this exact matrix yields the nonscalar
original-field orbit condition used by finite diagonal interpolation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

noncomputable section

/-- The matrix `[[a, 1], [1, b]] [[a², 1], [1, b²]]` of the degree-three starter. -/
def kowalczykDegreeThreeM12 (a b : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, 1; 1, b] * !![a ^ 2, 1; 1, b ^ 2]

/-- The degree-three matrix `M12` has determinant `(a * b - 1) ^ 2 * (a * b + 1)`. -/
theorem kowalczykDegreeThreeM12_det (a b : ℂ) :
    (kowalczykDegreeThreeM12 a b).det =
      (a * b - 1) ^ 2 * (a * b + 1) := by
  simp [kowalczykDegreeThreeM12, Matrix.det_fin_two]
  ring

/-- The trace of the degree-three matrix `M12` is `a ^ 3 + b ^ 3 + 2`. -/
theorem kowalczykDegreeThreeM12_trace (a b : ℂ) :
    (kowalczykDegreeThreeM12 a b).trace = a ^ 3 + b ^ 3 + 2 := by
  simp [kowalczykDegreeThreeM12, Matrix.trace_fin_two]
  ring

end

end SymPlGH.Bridge
