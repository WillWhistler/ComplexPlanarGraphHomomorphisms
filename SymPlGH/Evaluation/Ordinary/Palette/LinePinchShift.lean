module

public import SymPlGH.Evaluation.Ordinary.PinchBentShift
public import SymPlGH.Evaluation.Ordinary.OddExtraPinch
public import SymPlGH.Evaluation.Ordinary.Palette.LineBlockPinch
public import SymPlGH.Evaluation.Ordinary.Palette.LineZeroGrade

/-!
# hZ for the extras of the palette from the aggregate probe

Lemma 17.16 (`hZ`), with Lemmas 17.7 and 17.9. Every extra of the palette is passed by the aggregate
probe (`linePinchPasses`): the line
projections `Q_w` (a rank-one map between two copies of one state), the odd extras
(`fieldT_pinchPasses`, `splitTilde_pinchPasses`, `leftActDualTilde_pinchPasses`), the exchanges
(`pinchPasses_swap`, `pinchPasses_exch`) and the blocks of trivial total probe charge
(`pinchPasses_block`). So every extra has a bent letter shift (`pinchBentShift`) and the total-grade-one
block of every strand word passes every extra (`lineZeroGradePasses_of_pinch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Evaluation.Parity
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter lineProbeCharge)
open scoped Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The matrix `A * Aᴴ` of a column `A` has entry `A y () * star (A x ())` at `(y, x)`. -/
theorem col_mul_adj {α : Type} (A : Matrix α Unit ℂ) : A * Aᴴ = Matrix.of fun y x => A y () * star (A x ()) := by
  ext y x
  simp [Matrix.mul_apply]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The aggregate probe passes the projection onto a line state.** -/
theorem pinchPasses_proj (ℓ : LineLetter L.period) :
    ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
      (pinchChannel (liftAtoms L P.frt)) (lineExtraMat P words (LineExtra.proj ℓ)) := by
  refine (congrArg (ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
    (pinchChannel (liftAtoms L P.frt))) (col_mul_adj (palLineState P ℓ))).mpr ?_
  exact projPasses_ketBra_of_moves (pinchColumn_mem _) (pinch_natE L P.hdiag P.scale P.frt _)
    (lineProbeLetter P ℓ).moves (lineProbeLetter P ℓ).moves (lineProbeLetter_iso P ℓ)

/-- **The aggregate probe passes every extra of the palette** whose blocks are neutral for the probe
charge Lemmas 17.7 and 17.9. -/
theorem linePinchPasses
    (hneutral : ∀ w, ((words w).map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1) :
    ∀ {X Y : Word Unit} (g : LineExtra P words X Y),
      ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
        (pinchChannel (liftAtoms L P.frt)) (lineExtraMat P words g)
  | _, _, .odd (.field _ hr hrh hW) => fieldT_pinchPasses L P.hdiag P.scale P.frt hr hrh hW
  | _, _, .odd .split => splitTilde_pinchPasses L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.c₀_ne_zero P.live₀
  | _, _, .odd .leftAct =>
    leftActDualTilde_pinchPasses L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.c₀_ne_zero P.live₀
  | _, _, .proj ℓ => pinchPasses_proj P words ℓ
  | _, _, .block w => pinchPasses_block P words w (hneutral w)
  | _, _, .swap ℓ ℓ' => pinchPasses_swap P words ℓ ℓ'
  | _, _, .exch ℓ o => pinchPasses_exch P words ℓ o

/-- **hZ for the extras of the palette** (Lemmas 17.7, 17.9 and 17.16):
on the component with the extras of the palette, when every block of lines has trivial total probe
charge, the total-grade-one block of every strand word passes every extra. -/
theorem lineZeroGradePasses_of_pinch (hc : LineCodePasses P words)
    (hneutral : ∀ w, ((words w).map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1)
    {n : ℕ} {x₀ : Fin n}
    (R : CodeRealization (liftTypedFamily L P.hdiag P.scale P.frt)
      (liftCodeOpeningInput L P.hdiag P.scale P.frt) n x₀)
    (χ : R.toData.ComponentDatum) (hχ : χ.ext = R.extrasExtension (lineCodeExtras P words hc))
    (G : R.toData.OpenedGrades χ) :
    ZeroGradePasses χ G := by
  obtain ⟨ext, char⟩ := χ
  subst hχ
  exact zeroGradePasses_of_pinch L P.hdiag P.scale P.frt R _ G (fun g => linePinchPasses P words hneutral g)

end SymPlGH.Evaluation.Ordinary.Palette
