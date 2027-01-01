module

public import SymPlGH.Problem.GaussianBlockPacketProgram
public import SymPlGH.Bridge.Gaussian.GaussianSparsePfaffianEvaluator

/-!
# Exact evaluator for physically grouped Gaussian quadratic blocks

The vertex-local and wire coupling blocks are independently framed
input lists. A certified standard TM2 flattens them, compiles the two
signed matrices, evaluates their Pfaffians over the fixed exact field,
and multiplies the supplied scalars. This endpoint keeps the block
boundaries available to the later palette-to-graph proof while
providing a complete costed backend.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity.Structured

noncomputable abbrev blockPacketEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (certifiedGaussianBlockDataEncoding P)
    (listBitEncoding P.bitEncoding)

/-- Standard TM2 evaluator for a certified block packet and exact
local scalar list. -/
noncomputable def gaussianBlockPfaffianProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (CertifiedGaussianBlockData P × List P.K)
      P.K
      (blockPacketEncoding P)
      P.bitEncoding := by
  let blocks := projectFirst
    (certifiedGaussianBlockDataEncoding P)
    (listBitEncoding P.bitEncoding)
  let scalars := projectSecond
    (certifiedGaussianBlockDataEncoding P)
    (listBitEncoding P.bitEncoding)
  let packet :=
    ((certifiedGaussianBlockFlattenProgram P).comp
      blocks).fanout scalars
  exact (sparseGaussianPfaffianProgram P).comp packet

/-- The block Pfaffian program runs the sparse Gaussian Pfaffian program on the certified matrices. -/
@[simp] theorem gaussianBlockPfaffianProgram_run
    {d : ℕ} (P : Presentation d)
    (input : CertifiedGaussianBlockData P)
    (scalars : List P.K) :
    (gaussianBlockPfaffianProgram P).run
      (input, scalars) =
        (sparseGaussianPfaffianProgram P).run
          (certifiedGaussianBlockFlatten P input,
            scalars) := rfl

end SymPlGH.Bridge.Gaussian
