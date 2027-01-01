module

public import SymPlGH.Evaluation.Odd.Fine.CutVacua
public import SymPlGH.Decision.Spaces.Pair.DetectorSetup

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum ranges of a cut as detector ranges (Section 44, Lemma 15.17)

Section 44 (the natural component `Tc` of detectors with ranges, its simple-unit
corners satisfying Lemma 43.6), Lemma 15.17 (the total-zero words of the two position
groups in the symmetric family), Lemma 15.16 (the vacuum has trivial monodromy).

The crossings of the vacua of a cut give the detector ranges of the pipeline of Section 44 (`DetectorRanges`): the
detectors of the two strands, the two strand objects as generators of the natural component, and the vacuum
projections as ranges, natural for both detectors, carried through every object by the passage of their own strand,
with trivial double passages (`VacuumCrossings.detectorRanges`). The crossings of a cut give them through their
vacua (`CutCrossings.detectorRanges`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K)

/-- The detectors of the two strands. -/
abbrev Xs : Bool → DetectorPassage D := Cr.toVacuumDetectors.X

/-- The two strand objects as the generators of the natural component. -/
def gens : Set (NaturalCat Cr.Xs) := Set.range fun p => (⟨(Cr.Xs p).obj⟩ : NaturalCat Cr.Xs)

/-- **The vacuum ranges of a cut as detector ranges** (Section 44): the vacuum projections of the two
strands, natural for both detectors and carried through every object, with trivial double passages. -/
def detectorRanges : DetectorRanges Cr.Xs Cr.gens where
  pass_natural x y T := Cr.braid y x T
  mem x := TcProp.gen ⟨x, rfl⟩
  proj x := (K.strand x).P
  proj_natural x y := Cr.natProj y x
  idem x := (K.strand x).idem
  sa x := (K.strand x).adj
  proj_pass x T := Cr.flipVac x T
  symm x y := by
    cases x <;> cases y
    · change ((K.strand false).P ⊗ₘ (K.strand false).P) ≫
          Cr.pass false (K.strand false).A.obj ≫ Cr.pass false (K.strand false).A.obj =
        (K.strand false).P ⊗ₘ (K.strand false).P
      rw [MonoidalCategory.tensorHom_def, Category.assoc, Cr.vacuumRight false]
    · change ((K.strand false).P ⊗ₘ (K.strand true).P) ≫
          Cr.pass false (K.strand true).A.obj ≫ Cr.pass true (K.strand false).A.obj =
        (K.strand false).P ⊗ₘ (K.strand true).P
      rw [Cr.twistBack, ← Cr.twist]
      erw [Cr.unitary' false (K.strand true).A.obj, Category.comp_id]
    · change ((K.strand true).P ⊗ₘ (K.strand false).P) ≫
          Cr.pass true (K.strand false).A.obj ≫ Cr.pass false (K.strand true).A.obj =
        (K.strand true).P ⊗ₘ (K.strand false).P
      rw [Cr.twistBack, Cr.twist]
      erw [K.τ_unitary, Category.comp_id]
    · change ((K.strand true).P ⊗ₘ (K.strand true).P) ≫
          Cr.pass true (K.strand true).A.obj ≫ Cr.pass true (K.strand true).A.obj =
        (K.strand true).P ⊗ₘ (K.strand true).P
      rw [MonoidalCategory.tensorHom_def, Category.assoc, Cr.vacuumRight true]

end VacuumCrossings

namespace CutCrossingsCore

variable {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- The detectors of the two strands. -/
abbrev Xs : Bool → DetectorPassage D := Cr.toVacuumDetectors.X

end CutCrossingsCore

namespace CutCrossings

variable {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossings K)

/-- The two strand objects as the generators of the natural component. -/
abbrev gens : Set (NaturalCat Cr.Xs) := Cr.toVacuum.gens

/-- **The vacuum ranges of a cut as detector ranges** (Section 44), through the vacua of the cut. -/
abbrev detectorRanges : DetectorRanges Cr.Xs Cr.gens := Cr.toVacuum.detectorRanges

end CutCrossings

end SymPlGH.Evaluation.Odd.Fine
