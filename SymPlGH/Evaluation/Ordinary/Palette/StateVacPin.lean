module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteAddPass
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeVacuum
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreDiagram
public import SymPlGH.Evaluation.Ordinary.Palette.StateXEdgePair

/-!
# The vacuum pin of the strand

Lemma 17.19 (the vacuum pin `P_0 = √d ρ(e_0 ⊗ 1)`), Theorem 17.23;
Lemma 17.15 (`p_0 = e_0` in the opening).

The vacuum point `e_0` of the code letter is the column of the vacuum atom `P_0 / √d` of the code isometry, so the grade
reader of the strand pinned at it has the host matrix `P_0 / √d` (`vacPin_host`): the pin of `(P_K ⊗ 1) act*` at a
code vector `v` is the matrix with entries `conj v(y, x)`, and `P_0` is Hermitian. So the vacuum pin `√d ρ(e_0 ⊗ 1)`,
read in the palette with field lines on states from the vacuum pin diagram of the enlarged record palette
(`vacPinDiag_read'`), has the host matrix `P_0` (`stateVacPin_host`). At every reading whose read vacuum is an opened
point it reads as `√d` times the pin of the grade reader at that point (`stateVacPin_read`, from `diag_vacPin`); at the
palette with the extras the read vacuum is the opened point at the vacuum label (`statePalettePoints_vacuum`), and at
the pointed cut category the read vacuum stays an opened point (`stateCut_vacuum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

/-! ## The host matrix -/

section Host

variable {n : ℕ}

local notation "I1" => (1 : Matrix (Fin n) (Fin n) ℂ)

/-- **The grade reader of the strand pinned at the vacuum point of the code**, in host coordinates, is the vacuum
atom divided by `√d`. -/
theorem vacPin_host (C : CodeAtoms (Fin n)) (p : Matrix (Fin n × Fin n) Unit ℂ) (hp : codePK C * p = p)
    (hpv : ∀ y x, p (y, x) () = C.P C.vac y x / ((Real.sqrt C.d : ℝ) : ℂ)) :
    ofEquiv (Equiv.uniqueProd (Fin n) Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ I1) *
        ((codePK C * p * (1 : Matrix Unit Unit ℂ))ᴴ ⊗ₖ I1) *
      ((codePK C ⊗ₖ I1) * ((codePK C ⊗ₖ I1) * readAM C) * I1) =
    ((Real.sqrt C.d : ℝ) : ℂ)⁻¹ • C.P C.vac := by
  have hPh : (codePK C)ᴴ = codePK C := (codePK_proj C).hermitian
  have hPP : codePK C * codePK C = codePK C := (codePK_proj C).idempotent
  have hP1 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      (codePK C ⊗ₖ I1) * ((codePK C ⊗ₖ I1) * Y) = (codePK C ⊗ₖ I1) * Y := by
    intro k Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hPP, Matrix.one_mul]
  have hpP : pᴴ * codePK C = pᴴ := by rw [← hPh, ← conjTranspose_mul, hp]
  have h1 : ((codePK C * p * (1 : Matrix Unit Unit ℂ))ᴴ ⊗ₖ I1) *
      ((codePK C ⊗ₖ I1) * ((codePK C ⊗ₖ I1) * readAM C) * I1) = (pᴴ ⊗ₖ I1) * (actM (n := n))ᴴ := by
    rw [readAM_eq_actM, Matrix.mul_one, Matrix.mul_one, hp, hP1, hP1, ← Matrix.mul_assoc, ← mul_kronecker_mul, hpP,
      Matrix.one_mul]
  have hherm : ∀ x y, (starRingEnd ℂ) (C.P C.vac y x) = C.P C.vac x y := fun x y => by
    have h := congrFun (congrFun (C.herm C.vac) x) y
    rwa [conjTranspose_apply, ← starRingEnd_apply] at h
  rw [Matrix.mul_assoc _ ((codePK C * p * (1 : Matrix Unit Unit ℂ))ᴴ ⊗ₖ I1), h1]
  ext x y
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ofEquiv_apply, conjTranspose_apply, actM_apply,
    hpv, Matrix.one_apply, ite_and, apply_ite (starRingEnd ℂ), hherm, div_eq_inv_mul]
  rw [Fintype.sum_eq_single x (fun b hb => by simp [Ne.symm hb])]
  simp

end Host

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

/-! ## The vacuum pin in the palette -/

/-- **The vacuum point of the code letter** as a generator of the palette with field lines on states. -/
def stateVacPointGen : (statePalette P words).Gen .empty κ :=
  ⟨(Kl).point, code_mem_ext P words (Kl).point_mem⟩

/-- The vacuum point generator reads as the vacuum point of the lifted input. -/
theorem stateVacPointGen_val : (stateVacPointGen P words).1 = (Kl).point :=
  rfl

/-- **The vacuum pin as a diagram of the palette with field lines on states**: the grade reader, the adjoint of the
vacuum point on the code leg, the left unitor. -/
def stateVacPinDiag : Diagram (statePalette P words).Gen αA αA :=
  .comp (.gen (statePaletteGen P words .readA)) (.comp (.tensor (.adjoint (.gen (stateVacPointGen P words))) (.id αA))
    (.unitL αA))

/-- The vacuum pin diagram of the enlarged record palette reads as the diagram of the palette. -/
theorem vacPinDiag_read' :
    (recordPaletteX P words 0).read' (vacPinDiag (L := L) (words := words)) =
      (statePalette P words).read' (stateVacPinDiag P words) :=
  rfl

/-- **The vacuum pin of the strand** in the palette with field lines on states Lemma 17.19: `√d` times the grade
reader pinned at the vacuum point of the code letter. -/
def stateVacPin : (statePalette P words).homSpan αA αA :=
  ((Real.sqrt P.atoms.d : ℝ) : ℂ) • ⟨(statePalette P words).read' (stateVacPinDiag P words),
    (statePalette P words).read_mem _⟩

/-- **The host matrix of the vacuum pin is the vacuum atom** `P_0` Lemma 17.19. -/
theorem stateVacPin_host : stateExp P words (stateVacPin P words).1 = P.atoms.P P.atoms.vac := by
  have hd : ((Real.sqrt P.atoms.d : ℝ) : ℂ) ≠ 0 := sqrt_d_ne_zero P.atoms
  have h : stateExp P words ((statePalette P words).read' (stateVacPinDiag P words)) =
      ((Real.sqrt P.atoms.d : ℝ) : ℂ)⁻¹ • P.atoms.P P.atoms.vac := by
    simp only [stateVacPinDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
      stateExp_read'_adjoint, stateExp_read'_gen, stateExp_read'_unitL, stateRange_tensor, stateRange_even,
      stateRange_none, stateRange_empty, statePaletteGen_readA_val, stateVacPointGen_val]
    exact vacPin_host P.atoms (Kl).point (basisPoint_support P.atoms) fun y x => by
      change (codeIso P.atoms * Matrix.of fun i (_ : Unit) => if i = P.atoms.vac then (1 : ℂ) else 0) (y, x) () = _
      simp [Matrix.mul_apply, codeIso]
  rw [stateVacPin, Submodule.coe_smul, stateExp_smul, h]
  exact smul_inv_smul₀ hd _

/-! ## The vacuum pin at a reading -/

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The vacuum pin reads as `√d` times the pin of the grade reader at the read vacuum**, when the read vacuum is an
opened point Lemma 17.19 and Theorem 17.23. -/
theorem stateVacPin_read {D : ℕ} (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D) {t₀ : Fin D}
    (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) :
    R.G (stateVacPin P words) = ((Real.sqrt P.atoms.d : ℝ) : ℂ) • statePinA P words R O t₀ := by
  have h : R.G (⟨(statePalette P words).read' (stateVacPinDiag P words), (statePalette P words).read_mem _⟩ :
      (statePalette P words).homSpan αA αA) = R.diag (recordGenMapX P words 0) vacPinDiag :=
    (R.G_congr (vacPinDiag_read' P words).symm).trans (R.G_read' (recordGenMapX P words 0) vacPinDiag)
  rw [stateVacPin, R.G_smul, h, diag_vacPin R, hvac]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
