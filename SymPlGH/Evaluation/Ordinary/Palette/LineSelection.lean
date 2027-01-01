module

public import SymPlGH.Evaluation.Ordinary.Palette.LinePinchShift
public import SymPlGH.Evaluation.Ordinary.Record.LineOddClosed
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerCollect
public import SymPlGH.Evaluation.Symmetric.ExtrasSelectionRealized

/-!
# The selected orbit of the palette with the extras, blocks collected by the probe charge

Lemmas 17.9 and 17.16. The blocks of the record are the line words of trivial total probe charge in the finite abelian
group `Γ_E` (`ProbeLineBlock`, the `LineBlock` of `lineProbeChargeOf`). Each of them has trivial total
probe charge as a product of automorphisms of the aggregate probe (`probeLineBlock_neutral`), so hZ
holds for the extension of a realized first opening by the extras of the palette with these blocks
(`lineZeroGradePasses_of_probeBlocks`), and the selected orbit of Lemma 17.16 exists for it
(`exists_lineExtrasSelection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Evaluation.Parity PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter LineBlock chargeOf lineProbeCharge
  lineProbeChargeOf lineProbeGroup lineProbeCharge_commute oddProbeTransportsCommute_lift
  lineProbeGroup_finite_lift)

set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

/-- The commutative group structure of `Γ_E`. -/
abbrev probeChargeCommGroup :
    CommGroup (lineProbeGroup L P.hdiag P.scale P.frt (N := L.period) P.odd₀ P.lt₀ P.live₀) :=
  probeCommGroup _ (lineProbeCharge_commute L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
    (oddProbeTransportsCommute_lift L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀))

/-- The finite type structure of `Γ_E`. -/
abbrev probeChargeFintype :
    Fintype (lineProbeGroup L P.hdiag P.scale P.frt (N := L.period) P.odd₀ P.lt₀ P.live₀) :=
  @Fintype.ofFinite _ (lineProbeGroup_finite_lift L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)

/-- **The blocks collected by the probe charge**: line words of trivial total charge in `Γ_E`. -/
abbrev ProbeLineBlock : Type :=
  letI := probeChargeCommGroup P
  letI := probeChargeFintype P
  LineBlock (lineProbeChargeOf L P.hdiag P.scale P.frt (N := L.period) P.odd₀ P.lt₀ P.live₀)

/-- **A block collected by the probe charge has trivial total probe charge** on the aggregate probe. -/
theorem probeLineBlock_neutral (w : ProbeLineBlock P) :
    (w.1.map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1 := by
  have h2 := congrArg Subtype.val w.2.1
  unfold chargeOf at h2
  rw [Subgroup.val_list_prod, List.map_map] at h2
  exact h2

end SymPlGH.Evaluation.Ordinary.Palette
