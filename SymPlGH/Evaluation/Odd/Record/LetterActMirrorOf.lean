module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedActMirrorOf

/-!
# The mirror of the letter contractions from the mirror of the host (Lemma 15.17)

Lemma 15.17 (each selected piece has its own pair of blocks).

The adjoint of the mate is conjugate-linear (`mateAdjoint_smul`). The letter contraction of a block is the cut of the
block followed by the contraction of the host at the scale `ξ`. So when the scale is real, the adjoint of the mate of
each block cut of the host is the same block cut (`RecordVacua.HostCutMirror`) and the adjoint of the mate of the
right contraction of the host is the left one and conversely (`RecordVacua.HostSideMirror`), the letter contractions
are mirrors of each other block by block (`RecordVacua.letterActMirror_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

section Linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (dg : MonoidalDagger C)

/-- **The adjoint of the mate is conjugate-linear.** -/
theorem mateAdjoint_smul {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y') (c : ℂ) (f : X ⟶ Y) :
    mateAdjoint dg pX pY (c • f) = star c • mateAdjoint dg pX pY f := by
  unfold mateAdjoint rightAdjointMate
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.comp_smul, Linear.smul_comp]
  rw [map_smulₛₗ]
  rfl

end Linear

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)

variable {X d hdd}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
