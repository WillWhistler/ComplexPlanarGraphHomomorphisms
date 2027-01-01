module

public import SymPlGH.Core.Finite.FiniteHadamardPowers
public import SymPlGH.Core.BoundedDegreeRootsOfUnity

/-!
# Calibration from a finite frame of power tables

The tensors used in a record construction need not be literal powers
of one ambient tensor away from the valid code. It is enough that each
positive exponent has an actual table whose entries on the code are
the corresponding powers of the original table. A finite projective
frame then forces ratios of nonzero original entries to be torsion.
-/

@[expose] public section

namespace SymPlGH

variable {F : Type*} [Field F] {α β : Type*}

/-- A finite host frame and actual host tables for all positive
multiples of `period` calibrate every nonzero entry ratio of the
source table. The tables are constrained only on encoded source
assignments; their off-code values may vary with the exponent. -/
theorem finite_power_tables_nonzero_entry_ratio_has_finite_order
    (host : Set (β → F))
    (hfinite : (projectiveRay F '' host).Finite)
    (source : α → F) (encode : α → β)
    (period : ℕ) (hperiod : 0 < period)
    (tables : ℕ → β → F)
    (hactual : ∀ k, tables k ∈ host)
    (htable : ∀ k a,
      tables k (encode a) = source a ^ ((k + 1) * period))
    {a b : α} (ha : source a ≠ 0) (hb : source b ≠ 0) :
    ∃ exponent : ℕ, 0 < exponent ∧
      (source a / source b) ^ exponent = 1 := by
  let rays : Set (Submodule F (β → F)) := projectiveRay F '' host
  let ray (k : ℕ) : {r : Submodule F (β → F) // r ∈ rays} :=
    ⟨projectiveRay F (tables k), ⟨tables k, hactual k, rfl⟩⟩
  letI : Finite {r : Submodule F (β → F) // r ∈ rays} :=
    hfinite.to_subtype
  obtain ⟨i, j, hij, hray⟩ := Finite.exists_ne_map_eq_of_infinite ray
  have hcollision : ∃ i j : ℕ, i < j ∧
      projectiveRay F (tables i) = projectiveRay F (tables j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, congrArg Subtype.val hray⟩
    · exact ⟨j, i, h, congrArg Subtype.val hray.symm⟩
  obtain ⟨i, j, hij, hray⟩ := hcollision
  obtain ⟨c, hc⟩ :=
    (projectiveRay_eq_iff F (tables i) (tables j)).mp hray
  have hentry (z : α) (hz : source z ≠ 0) :
      source z ^ ((j - i) * period) = (c : F) := by
    have hvalue :
        (c : F) * source z ^ ((i + 1) * period) =
          source z ^ ((j + 1) * period) := by
      have h := congrFun hc (encode z)
      simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul,
        htable] using h
    have hexponent :
        (j + 1) * period =
          (i + 1) * period + (j - i) * period := by
      have hj : j + 1 = (i + 1) + (j - i) := by omega
      rw [hj, Nat.add_mul]
    have hpow :
        source z ^ ((j + 1) * period) =
          source z ^ ((i + 1) * period) *
            source z ^ ((j - i) * period) := by
      rw [hexponent, pow_add]
    apply mul_left_cancel₀ (pow_ne_zero _ hz)
    calc
      source z ^ ((i + 1) * period) *
          source z ^ ((j - i) * period) =
          source z ^ ((j + 1) * period) := hpow.symm
      _ = (c : F) * source z ^ ((i + 1) * period) := hvalue.symm
      _ = source z ^ ((i + 1) * period) * (c : F) := mul_comm _ _
  refine ⟨(j - i) * period, Nat.mul_pos (by omega) hperiod, ?_⟩
  rw [div_pow, hentry a ha, hentry b hb,
    div_self (Units.ne_zero c)]

end SymPlGH

namespace SymPlGH

/-- The roots of unity in one fixed number field form a finite set of
field elements. This includes the exact finite root resource needed
to turn calibrated entry ratios into finite source frames. -/
theorem numberField_torsion_values_finite
    (K : Type*) [Field K] [CharZero K]
    [FiniteDimensional ℚ K] :
    ({z : K | ∃ exponent : ℕ,
      0 < exponent ∧ z ^ exponent = 1} : Set K).Finite := by
  let common := boundedTotientCommonExponent (Module.finrank ℚ K)
  have hpositive : 0 < common := boundedTotientCommonExponent_pos _
  have hpolynomial :
      ((Polynomial.X : Polynomial K) ^ common - Polynomial.C 1) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hpositive 1
  have hfinite : ({z : K | z ^ common = 1} : Set K).Finite := by
    have h := Polynomial.finite_setOfPred_isRoot hpolynomial
    simpa only [Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] using h
  apply hfinite.subset
  intro z hz
  exact rootOfUnity_pow_commonExponent_eq_one
    (isOfFinOrder_iff_pow_eq_one.mpr hz)

end SymPlGH
