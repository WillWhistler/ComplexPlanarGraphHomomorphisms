module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeCharge
public import SymPlGH.Evaluation.Ordinary.OddStrand

/-!
# The field states of the lines are the presented weights

See Lemma 17.9. With the presentation `j` of the odd strand by the
reference field (`refPhi`), the odd line of a residue `d` is a positive multiple of `j W(d)`
(`oddIso_moment`), and the dual odd line at the conjugate representative is a positive multiple of
`jᵛ W(d)` (`oddDualIso_moment`); the even line is `W(d)` normalised. The moments of the residue `r`
and of its representative `r + N` agree when the phases have period `N` (`liftMoment_add_period`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Matrix
open scoped BigOperators

/-- The lifted vector is the scaled field vector. -/
theorem liftPhi_fieldV {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (r : ℕ) (c : ℂ) (b : Fin Lf.order) :
    liftPhi Lf r c b = c⁻¹ * ((Real.sqrt Lf.order : ℂ))⁻¹ * fieldV Lf r b := by
  simp only [liftPhi, fieldV, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)

/-- The moment vector of a residue. -/
def momentVec (d : ℕ) : Fin Lf.order → ℂ := fun C => liftMoment Lf C d

/-- The lift moments are periodic in the degree with period `N`. -/
theorem liftMoment_add_period {N : ℕ} (hper : ∀ x, Lf.rowPhase x ^ N = 1) (r : ℕ) (hr : r < N)
    (a : Fin Lf.order) : liftMoment Lf a (r + N) = liftMoment Lf a r := by
  rw [← liftMoment_mod Lf hper a (r + N), Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- **The odd line is the presented moment vector**: `j W(d)` is a multiple of `lineT r₀ d`. -/
theorem oddIso_moment {r₀ d : ℕ} (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) (hW : ∃ a, liftMoment Lf a d ≠ 0) :
    ∃ c : ℂ, oddIso (triangleDataOfLift Lf hdiag) (liftPhi Lf r₀ ((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ)) *ᵥ
      momentVec Lf d = c • lineT Lf r₀ d := by
  have hpos := lineNorm_pos Lf hW₀ hW
  have hs : ((Real.sqrt (lineNorm Lf r₀ d) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨(((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ))⁻¹ * ((Real.sqrt Lf.order : ℂ))⁻¹ *
    ((Real.sqrt (lineNorm Lf r₀ d) : ℝ) : ℂ), ?_⟩
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, oddIso, momentVec, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, lineT, lineG, triangleDataOfLift]
  rw [liftPhi_fieldV]
  field_simp

/-- **The dual odd line at the conjugate representative is the dual presentation of the moment
vector**: `jᵛ W(d)` is a multiple of `dualLineT r₀ (dualRep d)`. -/
theorem oddDualIso_moment {r₀ d : ℕ} (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)
    (hW : ∃ a, liftMoment Lf a d ≠ 0) :
    ∃ c : ℂ, oddDualIso (triangleDataOfLift Lf hdiag)
        (liftPhi Lf r₀ ((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ)) *ᵥ momentVec Lf d =
      c • dualLineT Lf r₀ (dualRep Lf d) := by
  have hW' := dualRep_live Lf hW
  have hpos := lineNorm_pos Lf hW₀ hW'
  have hs : ((Real.sqrt (lineNorm Lf r₀ (dualRep Lf d)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨(((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ))⁻¹ * ((Real.sqrt Lf.order : ℂ))⁻¹ *
    ((Real.sqrt (lineNorm Lf r₀ (dualRep Lf d)) : ℝ) : ℂ), ?_⟩
  funext ⟨b, a⟩
  have hc₀ : star (((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ)) = ((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hn : star ((Real.sqrt Lf.order : ℂ)) = (Real.sqrt Lf.order : ℂ) := Complex.conj_ofReal _
  have hsr : star (((Real.sqrt (lineNorm Lf r₀ (dualRep Lf d)) : ℝ) : ℂ)) =
      ((Real.sqrt (lineNorm Lf r₀ (dualRep Lf d)) : ℝ) : ℂ) := Complex.conj_ofReal _
  simp only [mulVec, dotProduct, oddDualIso, momentVec, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, dualLineT, lineT, lineG, triangleDataOfLift,
    star_mul', star_inv₀, star_star, liftMoment_dualRep, hsr]
  rw [liftPhi_fieldV, star_mul', star_mul', star_inv₀, star_inv₀, hc₀, hn]
  field_simp

end SymPlGH.Evaluation.Ordinary.TypedRecord
