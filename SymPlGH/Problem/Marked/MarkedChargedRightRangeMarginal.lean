module

public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedTraceChargedRight
public import SymPlGH.Core.PartialTraceIsometricSupport
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers

/-!
# The physical marginal over a charged right strand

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

section RangeMarginal

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {hc : Fin a → R.PortCurrent} {pc : Fin b → R.PortCurrent}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]

local notation "Colour" => Fin l ⊕ Fin r

/-- A placed mate and a trace on the trailing probe word give the
physical range marginal on any retained charge word. -/
theorem exists_placedRangeMarginal_of_mate
    (K : Matrix (Fin a → Colour) I ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (P₀ : Matrix I I ℂ) (T : Matrix (I × D) (D × I) ℂ)
    (Q : MarkedRectangularOperator R host host hc hc)
    (E : MarkedRectangularOperator R probe probe pc pc)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append pc hc) (Fin.append hc pc))
    (mate : MarkedRectangularOperator R (Fin.append host probe) (Fin.append probe host)
      (Fin.append hc pc) (Fin.append pc hc))
    (embed : P.field.K →+* ℂ) (q e g h : ℂ)
    (readQ : Q.table.map embed = q • (K * P₀ * Kᴴ))
    (readE : E.table.map embed = e • (J * Jᴴ))
    (readG : G.table.map embed = g • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ))
    (readMate : mate.table.map embed = h • (orderedProductChart J K * Tᴴ * (orderedProductChart K J)ᴴ))
    (close : ∀ U : MarkedRectangularOperator R (Fin.append host probe) (Fin.append host probe)
      (Fin.append hc pc) (Fin.append hc pc), ∃ H : MarkedRectangularOperator R host host hc hc,
      ∀ y x, H.table y x = ∑ z : Fin b → Colour, U.table (Fin.append y z) (Fin.append x z)) :
    ∃ H : MarkedRectangularOperator R host host hc hc,
      H.table.map embed = (g * ((e * q) * h) * (Fintype.card D : ℂ)) •
        (K * anchoredProjectionMarginal T P₀ * Kᴴ) := by
  let A := orderedProductChart J K
  let B := orderedProductChart K J
  let S := (1 : Matrix D D ℂ) ⊗ₖ P₀
  let Z := T * S * Tᴴ
  let s := g * ((e * q) * h)
  have before : (E.parallel Q).table.map embed = (e * q) • (A * S * Aᴴ) := by
    rw [table_map_parallel,readE,readQ,orderedProductChart_kronecker,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Matrix.mul_one,Matrix.submatrix_smul]
    rfl
  let U := (mate.series (E.parallel Q)).series G
  have aIso : Aᴴ * A = 1 := orderedProductChart_isometry J K jIso kIso
  have body : U.table.map embed = s • (B * Z * Bᴴ) := by
    dsimp only [U]
    rw [table_map_series,table_map_series,readG,before,readMate]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have matrices : (B*T*Aᴴ) * ((A*S*Aᴴ) * (A*Tᴴ*Bᴴ)) = B * Z * Bᴴ := calc
      _ = B * (T * ((Aᴴ * A) * (S * ((Aᴴ * A) * (Tᴴ * Bᴴ))))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [aIso,Matrix.one_mul,Matrix.one_mul]
                  simp only [Z,Matrix.mul_assoc]
    change (h * (e*q) * g) • ((B*T*Aᴴ) * ((A*S*Aᴴ) * (A*Tᴴ*Bᴴ))) = _
    rw [matrices,show h * (e*q) * g = s by dsimp [s]; ring]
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
  obtain ⟨H,readH⟩ := close U
  refine ⟨H,?_⟩
  ext y x
  change embed (H.table y x) = ((s * (Fintype.card D : ℂ)) • (K * anchoredProjectionMarginal T P₀ * Kᴴ)) y x
  rw [readH,map_sum]
  have tableAt (v u : Fin (a+b) → Colour) : embed (U.table v u) =
      (s • (B * Z * Bᴴ)) v u := congrFun (congrFun body v) u
  simp only [tableAt,cutRead]
  have append (x : Fin a → Colour) (z : Fin b → Colour) :
      (Fin.appendEquiv a b).symm (Fin.append x z) = (x,z) :=
    (Fin.appendEquiv a b).symm_apply_apply (x,z)
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,append,← Finset.mul_sum]
  have trace := congrFun (congrFun (traceSecondFactor_supported K J jIso Z) y) x
  change (∑ z : Fin b → Colour, ((K ⊗ₖ J) * Z * (K ⊗ₖ J)ᴴ) (y,z) (x,z)) = _ at trace
  rw [trace,normalize,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,← mul_assoc]

end RangeMarginal

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin 1 → Bool} {grade : R.PortCurrent}

local notation "probe" => (fun _ : Fin 1 => true)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]

local notation "Colour" => Fin l ⊕ Fin r

/-- A passage and its placed mate give the physical range marginal.
The scales may be compared after embedding the field into the complex numbers. -/
theorem exists_placedChargedRightRangeMarginal_of_mate
    (K : Matrix (Fin 1 → Colour) I ℂ) (J : Matrix (Fin 1 → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (P₀ : Matrix I I ℂ) (T : Matrix (I × D) (D × I) ℂ)
    (Q : MarkedRectangularOperator R host host 0 0)
    (E : MarkedRectangularOperator R probe probe p[grade] p[grade])
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append p[grade] p[0]) (Fin.append p[0] p[grade]))
    (mate : MarkedRectangularOperator R (Fin.append host probe) (Fin.append probe host)
      (Fin.append p[0] p[grade]) (Fin.append p[grade] p[0]))
    (embed : P.field.K →+* ℂ) (q e g h : ℂ)
    (readQ : Q.table.map embed = q • (K * P₀ * Kᴴ))
    (readE : E.table.map embed = e • (J * Jᴴ))
    (readG : G.table.map embed = g • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ))
    (readMate : mate.table.map embed = h • (orderedProductChart J K * Tᴴ * (orderedProductChart K J)ᴴ)) :
    ∃ H : MarkedRectangularOperator R host host 0 0,
      H.table.map embed = (g * ((e * q) * h) * (Fintype.card D : ℂ)) •
        (K * anchoredProjectionMarginal T P₀ * Kᴴ) := by
  refine exists_placedRangeMarginal_of_mate K J kIso jIso P₀ T Q E G mate embed q e g h
    readQ readE readG readMate ?_
  intro U
  refine ⟨U.traceChargedRightOfTwo,fun y x => ?_⟩
  rw [table_traceChargedRightOfTwo]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Colour).symm _ _ (fun _ => rfl)

/-- The marginal with its exact multiplier in the original coefficient field. -/
theorem exists_placedChargedRightRangeMarginal
    (K : Matrix (Fin 1 → Colour) I ℂ) (J : Matrix (Fin 1 → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (P₀ : Matrix I I ℂ) (T : Matrix (I × D) (D × I) ℂ)
    (Q : MarkedRectangularOperator R host host 0 0)
    (E : MarkedRectangularOperator R probe probe p[grade] p[grade])
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append p[grade] p[0]) (Fin.append p[0] p[grade]))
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
  have back : (G.adjoint M).table.map embed =
      embed (conj g) • (orderedProductChart J K * Tᴴ * (orderedProductChart K J)ᴴ) := by
    rw [G.table_map_adjoint M embed edge left right,readG,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← compatible,Matrix.mul_assoc]
  simpa only [map_mul,map_natCast] using exists_placedChargedRightRangeMarginal_of_mate
    K J kIso jIso P₀ T Q E G (G.adjoint M) embed (embed q) (embed e) (embed g) (embed (conj g))
    readQ readE readG back

end SymPlGH.TwoSorted.MarkedRectangularOperator
