module

public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedProbeTwirl
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers

/-!
# The physical partial trace of a transported range

An actual passage and its mate transport the chosen projection.
The closed probe ports are the trailing physical ports of both
cuts. Finite type at the retained host word bounds the marginal's
power rays.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]

local notation "Colour" => Fin l ⊕ Fin r

/-- The marginal of a placed range keeps the original host chart.
The field multiplier includes the dimension of the probe, the field
scales of the two projections and those of the passage and its mate. -/
theorem exists_placedProbeRangeMarginal
    (K : Matrix (Fin a → Colour) I ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (P₀ : Matrix I I ℂ) (T : Matrix (I × D) (D × I) ℂ)
    (Q : MarkedRectangularOperator R host host 0 0)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (q e g : P.field.K)
    (readQ : Q.table.map embed = embed q • (K * P₀ * Kᴴ))
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readG : G.table.map embed = embed g • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ)) :
    ∃ H : MarkedRectangularOperator R host host 0 0,
      H.table.map embed = embed (g * ((e * q) * conj g) * (Fintype.card D : P.field.K)) •
        (K * anchoredProjectionMarginal T P₀ * Kᴴ) := by
  let A := orderedProductChart J K
  let B := orderedProductChart K J
  let S := (1 : Matrix D D ℂ) ⊗ₖ P₀
  let Z := T * S * Tᴴ
  let s := g * ((e * q) * conj g)
  have before : (E.neutralParallel Q).table.map embed = embed (e * q) • (A * S * Aᴴ) := by
    have parallel := table_map_parallel_supported E Q embed J J K K 1 P₀ e q
      (by simpa only [Matrix.mul_one] using readE) readQ
    ext y x
    exact congrFun (congrFun parallel y) x
  have back : (G.adjoint M).table.map embed = embed (conj g) • (A * Tᴴ * Bᴴ) := by
    rw [G.table_map_adjoint M embed edge left right, readG, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← compatible, Matrix.mul_assoc]
  obtain ⟨H, readH⟩ := exists_neutralProbeTwirl Q E G M embed edge left right
  have body : (((G.adjoint M).series (E.neutralParallel Q)).series G).table.map embed =
      embed s • (B * Z * Bᴴ) := by
    have project := table_map_series_supported (G.adjoint M) (E.neutralParallel Q) embed B A A
      Tᴴ S (conj g) (e * q) (orderedProductChart_isometry J K jIso kIso) back before
    simpa only [Z, s, Matrix.mul_assoc] using
      table_map_series_supported ((G.adjoint M).series (E.neutralParallel Q)) G embed B A B
        (S * Tᴴ) T ((e * q) * conj g) g (orderedProductChart_isometry J K jIso kIso) project readG
  have transported : (G.table.map embed) * probeAndHostTable (E.table.map embed) (Q.table.map embed) *
      (G.table.map embed)ᴴ = embed s • (B * Z * Bᴴ) := by
    rw [table_map_series, table_map_series, table_map_neutralParallel,
      G.table_map_adjoint M embed edge left right, ← Matrix.mul_assoc] at body
    exact body
  have cutRead : B * Z * Bᴴ =
      ((K ⊗ₖ J) * Z * (K ⊗ₖ J)ᴴ).submatrix (Fin.appendEquiv a b).symm (Fin.appendEquiv a b).symm := by
    unfold B orderedProductChart
    rw [Matrix.conjTranspose_submatrix]
    change (K ⊗ₖ J).submatrix (Fin.appendEquiv a b).symm (Equiv.refl (I × D)) *
      Z.submatrix (Equiv.refl (I × D)) (Equiv.refl (I × D)) *
      (K ⊗ₖ J)ᴴ.submatrix (Equiv.refl (I × D)) (Fin.appendEquiv a b).symm = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  let n : ℂ := Fintype.card D
  have nLive : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have normalize : traceSecondFactor Z = n • anchoredProjectionMarginal T P₀ := by
    change traceSecondFactor Z = n • (n⁻¹ • traceSecondFactor Z)
    rw [smul_smul, mul_inv_cancel₀ nLive, one_smul]
  refine ⟨H, ?_⟩
  ext y x
  change embed (H.table y x) =
    (embed (s * (Fintype.card D : P.field.K)) • (K * anchoredProjectionMarginal T P₀ * Kᴴ)) y x
  rw [readH, transported, cutRead]
  have append (x : Fin a → Colour) (z : Fin b → Colour) :
      (Fin.appendEquiv a b).symm (Fin.append x z) = (x,z) :=
    (Fin.appendEquiv a b).symm_apply_apply (x,z)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, append, ← Finset.mul_sum]
  have trace := congrFun (congrFun (traceSecondFactor_supported K J jIso Z) y) x
  change (∑ z : Fin b → Colour, ((K ⊗ₖ J) * Z * (K ⊗ₖ J)ᴴ) (y,z) (x,z)) = _ at trace
  rw [trace, normalize, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc]
  simp [s, n, map_mul, mul_assoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
