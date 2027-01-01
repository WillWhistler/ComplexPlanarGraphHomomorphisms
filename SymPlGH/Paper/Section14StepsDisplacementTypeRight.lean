module

public import SymPlGH.Paper.Section14StepsDiagReadout

/-!
# A displacement wire of the right side as a wire type (Section 14.6, Lemma 14.17, `The right side')

By Lemma 14.16 applied to `Cᵀ`: a displacement wire `𝕄` of the right side is a displacement wire of the left
side of `Cᵀ`. The right colour passes it by its own passage `P'_{ŷy}[𝕄]`, the left colour by the compressions of
the array of `Cᵀ` formed with the exponents `u, u'` (`dispTypeR`). It is passed by both colours
(`dispTypeR_isPassed`), and it runs from `-u` to `-u'` for `C` (`dispTypeR_runsFrom`): the exponents of `C` are
the negatives of those of `Cᵀ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsOtherPassage

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
variable (M : DisplacementWire A) (C : Matrix ι ι ℂ) (u u' : ℤ)

/-- **A displacement wire of the right side as a wire type**: the left colour passes it by the compressions of
the array of `Cᵀ` formed with `u, u'`, the right colour by its own passage. -/
def dispTypeR : WireType ι where
  X := Fin r
  L := compression M Cᵀ u u'
  R := StepsDisplacement.pass M

variable {M C u u'}

theorem dispTypeR_isPassed [Nonempty ι] (hu : (pw Cᵀ u).IsHadamard) (hu' : (pw Cᵀ u').IsHadamard)
    (hmem : ∀ yh y g, kap Cᵀ u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    (dispTypeR M C u u').IsPassed :=
  ⟨passageArray_compression M hu hu' hmem, passageArray_pass M⟩

theorem dispTypeR_runsFrom [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (cu : u.natAbs.Coprime N) (cu' : u'.natAbs.Coprime N)
    (hmem : ∀ yh y g, kap Cᵀ u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    RunsFrom C (dispTypeR M C u u').L (dispTypeR M C u u').R (-u) (-u') := by
  have rootsT : ∀ x y, Cᵀ x y ^ N = 1 := fun x y => roots y x
  have hu := pw_isHadamard hC.transpose hN rootsT u cu
  have hu' := pw_isHadamard hC.transpose hN rootsT u' cu'
  exact (runsFrom_transpose_iff hC hN roots cu cu' _ _).mp (runsFrom_of_mem M hu hu' hmem)

end SymPlGH.Paper.StepsWireSystem
