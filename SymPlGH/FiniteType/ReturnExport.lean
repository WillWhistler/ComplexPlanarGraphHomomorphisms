module

public import SymPlGH.FiniteType.ReturnProof
public import SymPlGH.Hardness.Ordinary.Necessity

/-!
# The neutral pump in the form used by ordinary and sorted necessity

Corollary 26.8, exported on the
interfaces consumed by ordinary necessity
(`SymPlGH.Hardness.Ordinary.OrdinaryNeutralPump`) and sorted necessity
(`SymPlGH.Assembly.SortedNeutralPump`): at the period of **every** lift,
an exact-degree table whose complex image is a nonzero multiple of a real
`IsPump` matrix. The plane joins turning `B Bᵗ` and `D ∘ D̄` of a cap
into exact tables are `ordinary_gramClosed`, `ordinary_schurClosed`,
`sorted_gramClosed`, `sorted_schurClosed`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- A neutral pump is nonzero. -/
theorem IsPump.ne_zero {N : Matrix C C ℝ} (hN : IsPump N) : N ≠ 0 := by
  rintro rfl
  obtain ⟨-, hpsd, i, -, hi, -, -⟩ := hN
  have := (hpsd.isHermitian.eigenvalues_eq_zero_iff).mpr rfl
  rw [this] at hi
  exact lt_irrefl _ hi

/-- An actual return in the proportional form used by the necessity theorems. -/
theorem ActualReturn.pump_form {ι : K →+* ℂ} {Ex : Set (Matrix C C K)}
    (hR : ActualReturn ι Ex) :
    ∃ t ∈ Ex, ∃ (N : Matrix C C ℝ) (c : ℂ), c ≠ 0 ∧ IsPump N ∧
      t.map ι = c • N.map Complex.ofReal := by
  obtain ⟨N, hN, ⟨t, ht, c, hc⟩, -⟩ := hR
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hN.ne_zero
    ext x y
    have := congrFun (congrFun hc x) y
    simp only [Matrix.map_apply, Matrix.smul_apply, zero_smul, Matrix.zero_apply] at this
    simpa using this
  refine ⟨t, ht, N, c⁻¹, inv_ne_zero hc0, hN, ?_⟩
  rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end SymPlGH.FiniteType

namespace SymPlGH.Assembly

open SymPlGH.FiniteType SymPlGH.Hardness.Ordinary

/-- **(Corollary 26.8), ordinary mode**, in the form used by ordinary necessity. -/
theorem ordinaryNeutralPump_of_unaryTest (unaryTest : UnaryTestOfNonhard) :
    OrdinaryNeutralPump := by
  intro q P L notHard notFRT
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  exact (ordinary_actualReturn L (unaryTest (.ordinary P) ⟨L⟩ notHard) notFRT).pump_form

/-- **(Corollary 26.8), sorted mode**, in the form used by sorted necessity. -/
theorem sortedNeutralPump_of_unaryTest (unaryTest : UnaryTestOfNonhard) :
    SortedNeutralPump := by
  intro l r F B P notHard notFRT
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
  exact (sorted_actualReturn P (unaryTest (.sorted F B) ⟨P⟩ notHard) notFRT).pump_form

end SymPlGH.Assembly
