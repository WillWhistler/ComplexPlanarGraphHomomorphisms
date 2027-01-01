module

public import SymPlGH.Evaluation.Ordinary.Palette.LineZeroGrade
public import SymPlGH.Evaluation.Ordinary.Palette.LineBlockPinch
public import SymPlGH.Evaluation.Ordinary.ProbeCodeCharge
public import SymPlGH.Evaluation.Ordinary.ClassExtraCodePass

/-!
# The code passes the extras of the palette

See Section 17. A map passed by the
aggregate probe is passed by the code (`codePasses_of_pinchPasses`). The aggregate probe passes the
projection onto the state of a line (`pinchPasses_lineProj`: the state moves the probe by the transport
of its letter), the exchanges of two lines and of a line past an odd strand (`pinchPasses_swap`,
`pinchPasses_exch`) and every block of lines whose probe charges multiply to one (`pinchPasses_block`);
the code passes the odd extras (`oddExtras_code_passes`). So the code passes every extra of the palette
when the words of the blocks are neutral for the probe charge (`lineCodePasses_of_neutral`), in the
form `LineCodePasses` of the extension field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter lineLetter_laws
  lineTransport lineProbeCharge lineProbeCharge_commute oddProbeTransportsCommute_lift lineLetterPass
  lineLetterPass_eq_even lineLetterPass_eq_odd lineLetterPass_eq_dual lineLetterPass_eq_vanish
  dualRep dualRep_live odd_dualRep probeTransport_empty_one)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Fin q → Fin q → K}
  {L : OrdinaryLift fun x y => ι (M₀ x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The aggregate probe passes the projection onto the state of a line** (Lemmas 17.19 and 17.9). -/
theorem pinchPasses_lineProj (ℓ : LineLetter L.period) :
    ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
      (pinchChannel (liftAtoms L P.frt)) (lineExtraMat P words (LineExtra.proj ℓ)) := by
  have h := projPasses_ketBra_of_moves (pinchColumn_mem (liftAtoms L P.frt))
    (pinch_natE L P.hdiag P.scale P.frt _) (lineProbeLetter P ℓ).moves (lineProbeLetter P ℓ).moves
    (lineProbeLetter_iso P ℓ)
  have e : lineExtraMat P words (LineExtra.proj ℓ) =
      Matrix.of fun y x => (lineProbeLetter P ℓ).state y * star ((lineProbeLetter P ℓ).state x) := by
    ext y x
    show ∑ u : Unit, palLineState P ℓ y u * star (palLineState P ℓ x u) = _
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    rfl
  exact e ▸ h

/-- **The code passes the extras of the palette** (the hypothesis `hc` of `lineZeroGradePasses`) when
the words of the blocks are neutral for the probe charge. -/
theorem lineCodePasses_of_neutral
    (hneutral : ∀ w, ((words w).map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1) :
    LineCodePasses P words := by
  intro X Y g
  cases g with
  | odd h => exact oddExtras_code_passes L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.c₀_ne_zero P.live₀ h
  | proj ℓ =>
    exact codePassK_of_codePasses (liftTypedFamily L P.hdiag P.scale P.frt) (fun _ => rfl)
      (liftCodeOpeningInput L P.hdiag P.scale P.frt) rfl
      (codePasses_of_pinchPasses (pinchPasses_lineProj P words ℓ))
  | block w =>
    exact codePassK_of_codePasses (liftTypedFamily L P.hdiag P.scale P.frt) (fun _ => rfl)
      (liftCodeOpeningInput L P.hdiag P.scale P.frt) rfl
      (codePasses_of_pinchPasses (pinchPasses_block P words w (hneutral w)))
  | swap ℓ ℓ' =>
    exact codePassK_of_codePasses (liftTypedFamily L P.hdiag P.scale P.frt) (fun _ => rfl)
      (liftCodeOpeningInput L P.hdiag P.scale P.frt) rfl
      (codePasses_of_pinchPasses (pinchPasses_swap P words ℓ ℓ'))
  | exch ℓ o =>
    exact codePassK_of_codePasses (liftTypedFamily L P.hdiag P.scale P.frt) (fun _ => rfl)
      (liftCodeOpeningInput L P.hdiag P.scale P.frt) rfl
      (codePasses_of_pinchPasses (pinchPasses_exch P words ℓ o))

end SymPlGH.Evaluation.Ordinary.Palette
