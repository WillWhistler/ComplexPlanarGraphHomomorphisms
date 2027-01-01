module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperWiring
public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCentre

/-!
# The vacuum pin and the scale of the centre projection at super points of the strand

See Lemmas 17.19 and 17.16.

The vacuum pin of the strand is `√d` times the reading of its diagram (`stateVacPin`). So when super points of the read
strand resolve the reading of the vacuum pin, the diagram of the vacuum pin reads as `(√d)⁻¹` times the projection
onto the points (`SuperPoints.vacPinDiag_eq`), a real multiple; and with the coordinate scale `√r`, `r` the number of
the atoms, the normalization `r d^10` of the centre projection against `((√d)⁻¹)^20` is `|√r|²`
(`pzScale_sqrt_atoms`). Hence the graded blocks of the coordinate superalgebra have one type when the points flip under
the read crossing of the strand (`SuperPoints.exists_typedDiagonalUnits_of_vacPin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}

/-- **The inverse square root of the rank is real.** -/
theorem star_sqrt_d_inv : star (((Real.sqrt P.atoms.d : ℝ) : ℂ))⁻¹ = (((Real.sqrt P.atoms.d : ℝ) : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- **The scale of the centre projection at the coordinate scale `√r`** (Lemma 17.19): `r d^10 ((√d)⁻¹)^20 = |√r|²`,
`r` the number of the atoms and `d` their rank. -/
theorem pzScale_sqrt_atoms :
    pzScale P * ((((Real.sqrt P.atoms.d : ℝ) : ℂ))⁻¹) ^ 20 =
      (((Real.sqrt (Fintype.card P.atoms.A) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card P.atoms.A) : ℝ) : ℂ)) := by
  rw [pzScale]
  exact pzScale_mul_sqrt_inv_pow P.atoms.d_pos.ne' rfl

/-- **The diagram of the vacuum pin reads as `(√d)⁻¹` times the projection onto super points resolving the reading
of the vacuum pin** (Lemma 17.19). -/
theorem SuperPoints.vacPinDiag_eq
    {μ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
        R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    {η : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hP : SuperPoints d ε (R.G (stateVacPin P words)) U Wo μ η M e) :
    R.diag (recordGenMapX P words 0) vacPinDiag = (((Real.sqrt P.atoms.d : ℝ) : ℂ))⁻¹ • superProj d U Wo := by
  have h : R.G (⟨(statePalette P words).read' (stateVacPinDiag P words), (statePalette P words).read_mem _⟩ :
      (statePalette P words).homSpan _ _) = R.diag (recordGenMapX P words 0) vacPinDiag :=
    (R.G_congr (vacPinDiag_read' P words).symm).trans (R.G_read' (recordGenMapX P words 0) vacPinDiag)
  refine superPin_of_diag R rfl (sqrt_d_ne_zero P.atoms) ?_
  change ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (Wo j) ≫ Wo j = _
  rw [← hP.total, stateVacPin, R.G_smul, h]

end SymPlGH.Evaluation.Ordinary.Palette
