module

public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints

/-!
# A reading of the palette with field lines on states has points of the strand at its vacuum pin

Lemmas 17.6, 17.15 and 17.19 and Theorem 17.23. The read
vacuum pin is nonzero, since its host is the atom of the vacuum, a projection of positive rank. So points of the
strand whose projection is a nonzero multiple of a map of which the read vacuum pin is a multiple are not empty
(`pointsProj_vacPin_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open OpenedPoints (tensorPt)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

section Vacuum

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}

/-- **Points of the strand whose projection reads the vacuum pin up to nonzero factors are not empty**: with no
points the vacuum pin would read as zero, so the atom of the vacuum, a projection of positive rank, would vanish. -/
theorem pointsProj_vacPin_ne_zero (R : GeneratedReading d (statePalette P words)) {k : ℕ}
    (u : Fin k → (𝟙_ Q ⟶ R.w αA)) {X : R.w αA ⟶ R.w αA} {c c' : ℂ} (hc : c ≠ 0)
    (hu : pointsProj d u = c • X) (hv : R.G (stateVacPin P words) = c' • X) : k ≠ 0 := by
  intro h0
  have : IsEmpty (Fin k) := by rw [h0]; infer_instance
  have hP : pointsProj d u = 0 := by
    rw [pointsProj, Finset.univ_eq_empty, Finset.sum_empty]
  have hX : X = 0 := by
    rw [← one_smul ℂ X, ← inv_mul_cancel₀ hc, ← smul_smul, ← hu, hP, smul_zero]
  rw [hX, smul_zero] at hv
  have h4 := stateVacPin_host P words
  rw [R.G_faithful _ hv] at h4
  have h5 : (P.atoms.P P.atoms.vac).trace = 0 := by
    rw [← h4]
    simp [stateExp]
    exact Matrix.trace_zero _ _
  rw [P.atoms.rank] at h5
  exact P.atoms.d_pos.ne' (by exact_mod_cast h5)

end Vacuum

end SymPlGH.Evaluation.Ordinary.Palette
