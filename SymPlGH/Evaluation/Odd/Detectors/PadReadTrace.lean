module

public import SymPlGH.Evaluation.Odd.Record.PadRestrict

/-!
# The trace of a padded map read by its presentation (Lemma 15.16)

Lemma 15.16 (the padding: a probe is read through free presentations of the padded objects).

A map `φ` of a probe read by its presentations as `Φ` (`PaddingPresentations.ReadsL₂`) pads, at every `A`, to a map
conjugate by a unitary to `Φ ⊗ 1`, so the trace of the padded reading is `Tr Φ` times the dimension of the padded
object of `A` (`PaddingPresentations.trace_padded_of_readsL₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {κ : PadCoordReading d} {M H X : C}

namespace PaddingPresentations

/-- **The trace of a padded map read by its presentation** is the trace of its reading times the dimension of the
padded object. -/
theorem trace_padded_of_readsL₂ (Pr : PaddingPresentations κ M H X) {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (h : ReadsL₂ Pr Pr φ Φ) (A : C) :
    (Coord.mat (κ.map ((M ◁ (φ ▷ A)) ▷ H))).trace =
      (Coord.mat Φ).trace * (Fintype.card (κ.obj ((M ⊗ A) ⊗ H)).ι : ℂ) := by
  rw [h A, Coord.mat_comp, Coord.mat_comp, Matrix.trace_mul_cycle, ← Coord.mat_comp, Iso.inv_hom_id,
    Coord.mat_id, Matrix.one_mul, Coord.mat_whiskerRight, Matrix.trace_kronecker, Matrix.trace_one]

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
