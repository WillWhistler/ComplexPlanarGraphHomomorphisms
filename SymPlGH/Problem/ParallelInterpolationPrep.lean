module

public import SymPlGH.Problem.ParallelBatch
public import PlanarHom.ProductInterpolationPreparationMachines

/-!
# Public GH product-interpolation preparation

The public query count and Lagrange metadata use the same selected-edge
count and representative table as the checked mixed-code interpolation.
Their actual programs read the fixed public graph word and print the
complete public query batch and exact-field metadata.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.ProductInterpolationPreparationMachines

variable {K : Type} [Field K] [Algebra ℚ K]
variable {dimension t : ℕ}

/-- The mixed code of a public plane graph input. -/
def publicMixedCode (input : PlaneGraphInput) : MixedCode :=
  input.toPlanarHomMixedInput.val

/-- The interpolation metadata of a public input for the exponent tables `A` and `B`, determined by
    its marked count. -/
def publicBinaryMetadata (A B : Fin t → K)
    (input : PlaneGraphInput) : Ctx A := by
  classical
  exact metadataFor A B ((publicMixedCode input).markedCount 0)

/-- The number of parallel queries needed for product interpolation of a public input. -/
def publicBinaryQueryCount (A B : Fin t → K)
    (input : PlaneGraphInput) : ℕ := by
  classical
  exact (PlanarHom.ExponentProductTables.representatives A B
    ((publicMixedCode input).markedCount 0)).length

/-- The parallel queries used for product interpolation of a public input. -/
def publicBinaryQueries (A B : Fin t → K)
    (input : PlaneGraphInput) : List PlaneGraphInput :=
  parallelQueries (publicBinaryQueryCount A B input, input)

/-- The value recovered by product interpolation from a public input and the answers to its
    queries. -/
def publicBinaryRecover (A B : Fin t → K)
    (pair : PlaneGraphInput × List K) : K := by
  classical
  exact recoverContext A
    (publicBinaryMetadata A B pair.1, pair.2)

/-- Print the actual interpolation metadata from the public GH graph
word, with the source node-validity proof erased by the encoding. -/
theorem fp_publicBinaryMetadata
    (basis : Module.Basis (Fin dimension) ℚ K)
    (A B : Fin t → K) :
    FP publicInputBits (metadataEncoding basis A)
      (publicBinaryMetadata A B) := by
  classical
  have hcount : FP publicInputBits BitEncoding.unaryNat
      (fun input : PlaneGraphInput =>
        (publicMixedCode input).markedCount 0) :=
    PlanarCounting.Statement.fp_publicToMixedCode.comp
      (MixedCode.fp_unaryMarkedCount 0)
  exact (hcount.comp (fp_metadataFor basis A B)).congr
    (fun _ => rfl)

/-- Print the exact number of representatives in unary; the fixed
table entries are constants of the presentation. -/
theorem fp_publicBinaryQueryCount
    (basis : Module.Basis (Fin dimension) ℚ K)
    (A B : Fin t → K) :
    FP publicInputBits BitEncoding.unaryNat
      (publicBinaryQueryCount A B) := by
  classical
  have h := PlanarCounting.Statement.fp_publicToMixedCode.comp
    (PlanarHom.GraphInterpolationQueries.fp_binaryQueryCount
      basis A B 0)
  exact h.congr (fun _ => rfl)

/-- The complete positive parallel-query batch has a standard TM2
program under the official public input and query encodings. -/
theorem fp_publicBinaryQueries
    (basis : Module.Basis (Fin dimension) ℚ K)
    (A B : Fin t → K) :
    FP publicInputBits publicInputBits.list
      (publicBinaryQueries A B) := by
  classical
  have h := ((fp_publicBinaryQueryCount basis A B).pair
      (fp_id publicInputBits)).comp fp_parallelQueries
  exact h.congr (fun _ => rfl)

end

end SymPlGH.GHStatement
