module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseEliminationValue
public import SymPlGH.Statement.GaussianPairDecoder

/-!
# Fixed-field evaluator for represented Boolean mod-four phases

The physical matrix/phase table is the entire machine input. The
quadratic representation is a semantic certificate, and a fixed
number-field presentation supplies the fourth root and exact output
encoding. The program runs on arbitrary tables; its exactness theorem
uses only the explicit table representation equations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)

variable {d : ℕ} (P : Presentation d)

/-- The value of a full-phase table in the presented field, through its Gaussian pair. -/
noncomputable def Presentation.booleanFullPhaseEvaluator
    (ι : P.K) (table : BooleanFullPhaseBranchInput) : P.K :=
  gaussianPairValue ι (booleanFullPhaseGaussianPair table)

/-- An all-input standard TM2 for the physical table, with exact
rational-coordinate output in the fixed presentation. -/
noncomputable def Presentation.booleanFullPhaseEvaluatorProgram
    (ι : P.K) :
    Program BooleanFullPhaseBranchInput P.K
      booleanFullPhaseBranchInputEncoding P.bitEncoding :=
  (P.gaussianPairDecodeProgram ι).comp
    booleanFullPhaseGaussianPairProgram

/-- The full-phase evaluator program computes the full-phase evaluation. -/
@[simp] theorem Presentation.booleanFullPhaseEvaluatorProgram_run
    (ι : P.K) (table : BooleanFullPhaseBranchInput) :
    (SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluatorProgram
      P ι).run table =
      SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator
        P ι table := rfl

/-- When the finite physical table represents a quadratic phase,
the costed evaluator returns its complete Boolean coordinate sum. -/
theorem Presentation.booleanFullPhaseEvaluator_correct
    {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {C : BilinForm (ZMod 2) V}
    {n : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : P.K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i)) :
    SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator P ι
        (booleanMatrixOfFn matrix, List.ofFn phases) =
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis := by
  exact (SymPlGH.Bridge.BooleanModFourQuadratic.gaussianPair_value_ofFn
    Q ι hι basis matrix phases hmatrix hphases).symm

end SymPlGH.Bridge
