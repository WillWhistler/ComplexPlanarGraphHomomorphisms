module

public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Core.OnePortGramProjection
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderComparison

/-!
# Factor an actual encoder through a containing support

The comparison is the old encoder's marked adjoint followed by
the new encoder. Its composition with the old encoder keeps the
same physical cuts and reads the new table at the old Gram scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {r₀ : Fin c → R.PortCurrent}
    {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (G : MarkedRectangularOperator R u v p q) (D : MarkedRectangularOperator R u w p r₀)
    (input : I ↪ (Fin a → Fin l ⊕ Fin r)) (source : Y ↪ (Fin b → Fin l ⊕ Fin r))
    (target : Z ↪ (Fin c → Fin l ⊕ Fin r)) (mirror : MarkedMirrorPlacement R)
    (embed : P.field.K →+* ℂ)

/-- The marked bank comparison reproduces the new table, with the
old Gram's exact scale. Every displayed entry is in the fixed field. -/
theorem table_series_encoderComparison
    (inputComplete : ∀ t, (∀ j, shoreSide (t j) = u j) → t ∈ Set.range input)
    (sourceComplete : ∀ t, (∀ j, shoreSide (t j) = v j) → t ∈ Set.range source)
    (P₀ Q : Matrix I I ℂ) (project : IsIdempotentElem Q) (contains : Q * P₀ = Q)
    (scale : P.field.K)
    (readG : ((G.series (G.adjoint mirror)).table.submatrix input input).map embed = embed scale • P₀)
    (J : Matrix Z X ℂ) (E : Matrix X I ℂ) (s : P.field.K) (d : ℂ)
    (readD : (D.table.submatrix target input).map embed = embed s • (J * E))
    (support : Eᴴ * E = d • Q) :
    (G.series ((G.adjoint mirror).series D)).table.submatrix target input =
      scale • D.table.submatrix target input := by
  have closes : ((G.adjoint mirror).table.submatrix input source).map embed *
      (G.table.submatrix source input).map embed = embed scale • P₀ := by
    rw [← Matrix.map_mul,
      ← G.table_series_submatrix (G.adjoint mirror) input source input sourceComplete]
    exact readG
  have fixed := checkerboardEncoder_mul_support E project support
  have through : E * P₀ = E := by
    calc
      E * P₀ = (E * Q) * P₀ := congrArg (· * P₀) fixed.symm
      _ = E := by rw [Matrix.mul_assoc, contains, fixed]
  have stays : (D.table.submatrix target input).map embed * P₀ = (D.table.submatrix target input).map embed := by
    rw [readD, Matrix.smul_mul, Matrix.mul_assoc, through]
  have read : ((G.series ((G.adjoint mirror).series D)).table.submatrix target input).map embed =
      embed scale • (D.table.submatrix target input).map embed := by
    rw [G.table_series_submatrix _ input source target sourceComplete,
      (G.adjoint mirror).table_series_submatrix D source input target inputComplete,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, closes, Matrix.mul_smul, stays]
  ext i j
  apply embed.injective
  have value := congrFun (congrFun read i) j
  simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] using value

end SymPlGH.TwoSorted.MarkedRectangularOperator
