module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedWireRange

/-!
# The adjoint form of the inclusion of the ranges (Lemma 15.16)

See Lemma 15.16.

* `rangeIn_eq`, `rangeIn_adjoint`: the inclusion as an equation, and for the range of `w` in that of `w'`,
  `ι_w′ᴴ ι_w′ eᴴ ι_wᴴ = eᴴ ι_wᴴ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace Realized

variable {act : ActualClass d} {D : ChainData d act} {L : Type} (A : Realized D L)

/-- The inclusion of the ranges, as an equation. -/
theorem rangeIn_eq {w w' : FreeMonoidalCategory L} {h : A.rword w = A.rword w'} (hl : A.RangeIn w w' h) :
    A.rincl w ≫ eqToHom (congrArg D.wordObj h) ≫ d.adjoint (A.rincl w') ≫ A.rincl w' =
      A.rincl w ≫ eqToHom (congrArg D.wordObj h) :=
  hl

/-- **The inclusion of the ranges, in adjoint form.** -/
theorem rangeIn_adjoint {w w' : FreeMonoidalCategory L} {h : A.rword w = A.rword w'} (hl : A.RangeIn w w' h) :
    d.adjoint (A.rincl w') ≫ A.rincl w' ≫ eqToHom (congrArg D.wordObj h).symm ≫ d.adjoint (A.rincl w) =
      eqToHom (congrArg D.wordObj h).symm ≫ d.adjoint (A.rincl w) := by
  have k := congrArg d.adjoint hl
  simp only [d.adjoint_comp, d.adjoint_adjoint, dagger_eqToHom, Category.assoc] at k
  exact k

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
