module

public import SymPlGH.Structure.Primary.FieldsOddPart
public import SymPlGH.Structure.Primary.FieldsSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The phase laws of the moments

See Theorem 10.1. The `twoPart` law comes from the four-cycle chains
(`twoPart_of_palette`), the `oddPart` law from the sections and the odd-field pipeline
(`oddPart_column`, applied to the columns and, through the exchange of the two shores, to the
rows). Together with the support laws they give `PhaseNecessity` (`phaseNecessity`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Sorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (CosetSupport)
open SymPlGH.Structure.Primary
open scoped Classical Matrix BigOperators

/-- **The two phase laws of Theorem 10.1.** -/
theorem phaseNecessity : PhaseNecessity := by
  intro F l r q m n D A C row column G _ _ oddRows oddColumns oddPeriod t qPos oddP _ _ _ _ coreHad split
    Aroot Croot Chad oddG read divides roots finite rect lcos rcos
  have outer := outer_isHadamard_of_split D row column oddP qPos coreHad split Aroot Croot
  -- the exchanged data for the rows
  let D' := D.shoreExchanged
  have split' (j i : Fin q) : D'.core j i = A.transpose (column j).1 (row i).1 *
      C.transpose (column j).2 (row i).2 := split i j
  have roots' : ∀ side d i, D'.normalizedMomentAt side d i = 0 ∨
      D'.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1 := by
    intro side d i
    cases side
    · exact roots true d i
    · exact roots false d i
  have finite' : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D'.normalizedCompletedPalette word).Finite := fun arity word =>
    finite_unmarkedRays_transpose D.normalizedCompletedPalette (fun i => !word i) word (by simp)
      (finite arity _)
  exact {
    rectangle := rect
    twoPart := twoPart_of_palette_core D row column oddRows oddColumns qPos oddP coreHad split Aroot Croot Chad oddG
      read divides roots finite lcos rcos
    oddPart := fun side d a b b' hb hb' => by
      cases side
      · exact oddPart_column D' (fun x y => C y x) row a (A := fun x y => A y x) (row := column) oddP split'
          (fun x y => Aroot y x) (fun x y => Croot y x) Chad.transpose outer.transpose divides roots' finite'
          d b b' hb hb'
      · exact oddPart_column D (fun x y => C x y) column a (A := fun x y => A x y) (row := row) oddP split
          Aroot Croot Chad outer divides roots finite d b b' hb hb'
    leftCoset := lcos
    rightCoset := rcos }

end SymPlGH.Evaluation.Sorted
