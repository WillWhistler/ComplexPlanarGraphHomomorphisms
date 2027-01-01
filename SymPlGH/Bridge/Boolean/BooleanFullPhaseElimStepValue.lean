module

public import SymPlGH.Bridge.Boolean.BooleanFullPhasePhysicalPivotValue
public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimStepTags
public import SymPlGH.Complexity.Structured.GaussianBlockAppendValue

/-!
# Phase-value invariant of one costed full-phase elimination step

For a selected pivot, the physical state transition appends the
correct source phase tag and installs the corresponding residual
table. Multiplying the accumulated Gaussian block value by the
residual Boolean sum is therefore invariant across this one step.
Iteration and terminal decoding are separate theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}
variable {K : Type*} [CommRing K]

/-- The phase sum of a mod-four quadratic over the Boolean coordinates of a basis. -/
noncomputable def BooleanModFourQuadratic.coordinateValue
    {n : ℕ} (Q : BooleanModFourQuadratic C)
    (ι : K) (basis : Fin n → V) : K :=
  ∑ bits : Fin n → Bool,
    fourthPhase ι
      (Q (∑ i, boolToF2 (bits i) • basis i))

/-- The value carried by the costed state is unchanged after a
selected diagonal pivot. The residual family is the checked physical
one-index survivor family. -/
theorem BooleanModFourQuadratic.diagonal_elim_step_value
    {n : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (accum : List (Fin 4) × List (Fin 4 × Fin 4))
    (pivot : Fin n)
    (hselected :
      (booleanFullDiagonalShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
        some (pivot.val, pivot.val))
    (hpivot : C (basis pivot) (basis pivot) = 1) :
    gaussianPairValue ι
        (gaussianBlockProduct accum.1 accum.2) *
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis =
    gaussianPairValue ι
        (gaussianBlockProduct
          (booleanFullPhaseElimStep
            ((booleanMatrixOfFn matrix,
              List.ofFn phases), accum)).2.1
          (booleanFullPhaseElimStep
            ((booleanMatrixOfFn matrix,
              List.ofFn phases), accum)).2.2) *
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι
        (fun j : Fin (n - 1) =>
          diagonalPivotRemainder C (basis pivot)
            (basis
              (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
                pivot).symm j).val))) := by
  rw [booleanFullPhaseElimStep_diagonal_tags
    matrix phases accum pivot hselected]
  rw [gaussianBlockProduct_value_append_unary ι hι]
  simp only [SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue]
  rw [BooleanModFourQuadratic.diagonal_physical_pivot_value
    Q ι hι basis phases hPhases pivot hpivot]
  ring

/-- The same invariant for a selected upper-pair pivot after the
complete diagonal search failed. Local zero pivot diagonals suffice;
global alternation is not assumed. -/
theorem BooleanModFourQuadratic.pair_elim_step_value
    {n : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (accum : List (Fin 4) × List (Fin 4 × Fin 4))
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (hdiag : booleanFullPhaseDiagonalFound
      (booleanMatrixOfFn matrix,
        List.ofFn phases) = false)
    (hselected :
      (booleanFullPhasePairShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
        some (first.val, second.val))
    (hfirst : C (basis first) (basis first) = 0)
    (hsecond : C (basis second) (basis second) = 0)
    (hpivot : C (basis first) (basis second) = 1) :
    gaussianPairValue ι
        (gaussianBlockProduct accum.1 accum.2) *
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis =
    gaussianPairValue ι
        (gaussianBlockProduct
          (booleanFullPhaseElimStep
            ((booleanMatrixOfFn matrix,
              List.ofFn phases), accum)).2.1
          (booleanFullPhaseElimStep
            ((booleanMatrixOfFn matrix,
              List.ofFn phases), accum)).2.2) *
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι
        (fun j : Fin (n - 2) =>
          alternatingPairRemainder C
            (basis first) (basis second)
              (basis
                (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
                  first second hdistinct).symm j).val))) := by
  rw [booleanFullPhaseElimStep_pair_tags
    matrix phases accum first second hdiag hselected]
  rw [gaussianBlockProduct_value_append_pair ι hι]
  simp only [SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue]
  rw [BooleanModFourQuadratic.pair_physical_pivot_value Q ι hι basis
    phases hPhases first second hdistinct
      hfirst hsecond hpivot]
  have htag (tag : Fin 4) :
      (tag : ZMod 4) = (tag.val : ZMod 4) := by
    fin_cases tag <;> rfl
  conv_lhs =>
    rw [htag (phases first), htag (phases second)]
  ring

end SymPlGH.Bridge
