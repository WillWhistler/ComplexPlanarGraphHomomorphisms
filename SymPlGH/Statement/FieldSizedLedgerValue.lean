module

public import SymPlGH.Core.SUnitExponentHeight
public import SymPlGH.Statement.FieldLogHeightBitSize
public import SymPlGH.Statement.SUnitLedgerMatchProgram
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryMultiplication
/-!
# Recover a ledger value with an output height bound

The ordinary factor contains the normalization and the computed
sum. Its word length and a paid bound on the height of the exact
answer cap the free exponents. The zero factor returns zero.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped NumberField

noncomputable section

variable {d : ℕ} (P : Presentation d)

private abbrev Markers := listBitEncoding unitBitEncoding

private def ledgerValueMarkerCap {k : ℕ} (factor : ℕ) :
    Program (CappedLedgerValueInput P k) (List Unit) (P.cappedLedgerValueBits k) Markers := by
  let numbers := integerVectorEncoding k
  let input := P.cappedLedgerValueBits k
  let allowance := (framedListLengthUnary unitBitEncoding).comp
    (projectFirst Markers (prodBitEncoding numbers P.bitEncoding))
  let ordinary := (projectSecond numbers P.bitEncoding).comp
    (projectSecond Markers (prodBitEncoding numbers P.bitEncoding))
  let width := (physicalEncodingSizeUnary P.bitEncoding).comp ordinary
  let budget := addUnary.comp (allowance.fanout
    (addUnary.comp (width.fanout (constant input unaryNatBitEncoding 1))))
  exact unaryMarkers.comp (mulUnary.comp ((constant input unaryNatBitEncoding factor).fanout budget))

private theorem ledgerValueMarkerCap_length {k : ℕ} (factor : ℕ)
    (allowance : List Unit) (b : Fin k → ℤ) (ordinary : P.K) :
    ((ledgerValueMarkerCap P factor).run (allowance,b,ordinary)).length =
      factor * (allowance.length + (P.bitEncoding.size ordinary + 1)) := by
  simp [ledgerValueMarkerCap, unaryMarkers]

private def sizedLedgerValueProgram {k : ℕ} (bound : ℕ) (g : Fin k → P.Kˣ) :
    Program (CappedLedgerValueInput P k) P.K (P.cappedLedgerValueBits k) P.bitEncoding :=
  (P.cappedLedgerValueProgram g).comp
    ((ledgerValueMarkerCap P bound).fanout
      (projectSecond Markers (prodBitEncoding (integerVectorEncoding k) P.bitEncoding)))

/-- The caller pays for the output height with a marker word.
Only the ordinary factor and that allowance enter the cap. -/
theorem Presentation.exists_sizedLedgerValueProgram [NumberField P.K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 P.K))) (finite : S.Finite)
    {k : ℕ} (g : Fin k → S.unit P.K)
    (independent : ∀ b : Fin k → ℤ, IsOfFinOrder (((∏ i, g i ^ b i : S.unit P.K).val) : P.K) → b = 0) :
    ∃ R : Program (CappedLedgerValueInput P k) P.K (P.cappedLedgerValueBits k) P.bitEncoding,
      ∀ (allowance : List Unit) (b : Fin k → ℤ) (ordinary target : P.K),
        Height.logHeight₁ target ≤ allowance.length →
        ordinary * (∏ i, ((g i).val : P.K) ^ b i) = target →
        R.run (allowance,b,ordinary) = target := by
  obtain ⟨C, positive, exponent⟩ := UnitEquation.exists_sUnit_exponent_le_logHeight P.K S finite g independent
  obtain ⟨D, height⟩ := P.exists_logHeight_le_bitSize
  obtain ⟨B, bank⟩ := exists_nat_gt (C * ((D : ℝ) + 1))
  refine ⟨sizedLedgerValueProgram P B (fun i => (g i).val), ?_⟩
  intro allowance b ordinary target targetBound exactValue
  let cap := (ledgerValueMarkerCap P B).run (allowance,b,ordinary)
  change (P.cappedLedgerValueProgram (fun i => (g i).val)).run (cap,b,ordinary) = target
  by_cases zero : ordinary = 0
  · subst ordinary
    rw [zero_mul] at exactValue
    rw [P.cappedLedgerValueProgram_zero, exactValue]
  rw [← exactValue]
  apply P.cappedLedgerValueProgram_exact
  intro i
  let includeUnit : S.unit P.K →* P.K := (Units.coeHom P.K).comp (S.unit P.K).subtype
  have read : includeUnit (1 * ∏ j, g j ^ b j) = target / ordinary := by
    rw [one_mul, map_prod]
    simp only [map_zpow, includeUnit, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coeHom_apply]
    apply (eq_div_iff zero).mpr
    rw [mul_comm]
    exact exactValue
  have estimate : Height.logHeight₁ (target / ordinary) ≤
      ((D : ℝ) + 1) * ((allowance.length : ℝ) + (P.bitEncoding.size ordinary + 1)) := by
    rw [div_eq_mul_inv]
    refine (Height.logHeight₁_mul_le target ordinary⁻¹).trans ?_
    rw [Height.logHeight₁_inv]
    have combined := add_le_add targetBound (height ordinary)
    push_cast at combined
    apply combined.trans
    rw [mul_add ((D : ℝ) + 1) (allowance.length : ℝ)]
    apply add_le_add
    · rw [add_mul, one_mul]
      have nonneg : (0 : ℝ) ≤ (D : ℝ) * (allowance.length : ℝ) := by positivity
      linarith
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have free := exponent b 1 (by simp) i
  change |(b i : ℝ)| ≤ C * Height.logHeight₁ (includeUnit (1 * ∏ j, g j ^ b j)) at free
  rw [read] at free
  have realBound := free.trans (mul_le_mul_of_nonneg_left estimate positive.le)
  have capBound : |(b i : ℝ)| ≤ (↑cap.length : ℝ) := by
    rw [show cap.length = B * (allowance.length + (P.bitEncoding.size ordinary + 1)) from
      ledgerValueMarkerCap_length P B allowance b ordinary]
    push_cast
    rw [← mul_assoc] at realBound
    exact realBound.trans (mul_le_mul_of_nonneg_right bank.le (by positivity))
  have castAbs : ((b i).natAbs : ℝ) = |(b i : ℝ)| := by
    calc
      _ = (((b i).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = ((|b i| : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs _)
      _ = _ := Int.cast_abs
  rw [← castAbs] at capBound
  exact_mod_cast capBound

end
end SymPlGH.Statement
