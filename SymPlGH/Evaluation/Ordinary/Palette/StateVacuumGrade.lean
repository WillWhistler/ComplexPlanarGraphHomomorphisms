module

public import SymPlGH.Evaluation.Ordinary.Palette.StateVacuumPin

/-!
# The vacuum projection of the strand is the normalized trivial-grade pin

The vacuum pin in the grade reader is `P_0/√d` (Lemmas 17.19 and 17.27).

A map `Q₀` of the strand with the host matrix of the vacuum atom is idempotent, so it reads as an idempotent
(`read_idem_of_host`). It reads as `√d` times the pin of the grade reader at the read vacuum
(`read_eq_pin_of_host`); so whenever a nonzero multiple `cg • pin` of that pin is idempotent, both multiples agree on
the pin and `Q₀` reads as `cg • pin` (`read_eq_gradePin_of_host`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

section VacPin

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **A map of the strand with the host matrix of the vacuum atom reads as an idempotent.** -/
theorem read_idem_of_host
    (Q₀ : (statePalette P words).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) : R.G Q₀ ≫ R.G Q₀ = R.G Q₀ := by
  rw [← R.G_comp]
  congr 1
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words (Q₀.1 * Q₀.1) = stateExp P words Q₀.1
  rw [stateExp_mul]
  change hostA P words Q₀ * hostA P words Q₀ = hostA P words Q₀
  rw [hQ, P.atoms.idem]

/-- **The vacuum projection reads as the normalized trivial-grade pin** (Theorem 17.23: the vacuum pin in the grade
reader is `P_0/√d`): when a nonzero multiple `cg • pin` of the pin of the grade reader at the read vacuum is
idempotent, a map of the strand with the host matrix of the vacuum atom reads as `cg • pin`. -/
theorem read_eq_gradePin_of_host
    (Q₀ : (statePalette P words).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) {D : ℕ}
    (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D) {t₀ : Fin D}
    (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {cg : ℂ} (hcg : cg ≠ 0)
    (hidem : (cg • statePinA P words R O t₀) ≫ (cg • statePinA P words R O t₀) = cg • statePinA P words R O t₀) :
    R.G Q₀ = cg • statePinA P words R O t₀ := by
  set p := statePinA P words R O t₀
  set b : ℂ := ((Real.sqrt P.atoms.d : ℝ) : ℂ)
  have hb : b ≠ 0 := SymPlGH.Evaluation.Structural.sqrt_d_ne_zero P.atoms
  have hRG : R.G Q₀ = b • p := read_eq_pin_of_host P words R Q₀ hQ O hvac
  have h1 : (b * b) • (p ≫ p) = b • p := by
    have e := read_idem_of_host P words R Q₀ hQ
    rw [hRG, Linear.smul_comp, Linear.comp_smul, smul_smul] at e
    exact e
  have h2 : (cg * cg) • (p ≫ p) = cg • p := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul] at hidem
    exact hidem
  have hq : p ≫ p = b⁻¹ • p := by
    calc p ≫ p = (b * b)⁻¹ • ((b * b) • (p ≫ p)) := by
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hb hb), one_smul]
      _ = b⁻¹ • p := by
          rw [h1, smul_smul]
          first | refine congrArg (fun t => t • _) ?_ | congr 1
          field_simp
  have h2' : (cg * cg * b⁻¹) • p = cg • p := by
    rw [← h2, hq, smul_smul]
  rw [hRG]
  calc b • p = (b * cg⁻¹) • (cg • p) := by
        rw [smul_smul]
        first | refine congrArg (fun t => t • _) ?_ | congr 1
        field_simp
    _ = (b * cg⁻¹) • ((cg * cg * b⁻¹) • p) := by rw [h2']
    _ = cg • p := by
        rw [smul_smul]
        first | refine congrArg (fun t => t • _) ?_ | congr 1
        field_simp

end VacPin

end SymPlGH.Evaluation.Ordinary.Palette
