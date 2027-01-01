module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductEvaluator
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed field transport of a fixed-product quadratic source

A fixed algebra embedding maps the scalar and every field entry of a
quadratic source word, leaving the unary physical group count and the
numeric affine system unchanged. This is the source-side printer for
adjoining a construction-time primitive root. Semantic preservation
of the quadratic table is proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

variable {d : ℕ} (P Q : Presentation d)
  (old : P.K →ₐ[ℚ] Q.K)

/-- Map the scalar and quadratic table and retain the affine equations. -/
def fixedCyclicQuadraticFieldMap
    (input : FixedCyclicQuadraticNetworkWord P) :
    FixedCyclicQuadraticNetworkWord Q :=
  (input.1, (old input.2.1,
    (input.2.2.1.map old, input.2.2.2.map (List.map old))))

/-- Pure source map along one fixed exact field embedding. -/
def fixedProductQuadraticFieldMap
    (input : FixedProductQuadraticNetworkWord P) :
    FixedProductQuadraticNetworkWord Q :=
  (input.1, fixedCyclicQuadraticFieldMap P Q old input.2)

/-- The source-paid field map uses the fixed rational-linear
embedding for the scalar and the framed field tables. -/
noncomputable def fixedCyclicQuadraticFieldMapProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (FixedCyclicQuadraticNetworkWord Q)
      (fixedCyclicQuadraticNetworkEncoding P)
      (fixedCyclicQuadraticNetworkEncoding Q) := by
  let Fp := listBitEncoding P.bitEncoding
  let FFp := listBitEncoding Fp
  let Mp := prodBitEncoding P.bitEncoding (prodBitEncoding Fp FFp)
  let Cp := fixedCyclicQuadraticNetworkEncoding P
  let system : Program _ SystemWord Cp sizedSystemEncoding :=
    projectFirst sizedSystemEncoding Mp
  let fields : Program _ (P.K × (List P.K × List (List P.K))) Cp Mp :=
    projectSecond sizedSystemEncoding Mp
  let scalar := (projectFirst P.bitEncoding (prodBitEncoding Fp FFp)).comp fields
  let tables := (projectSecond P.bitEncoding (prodBitEncoding Fp FFp)).comp fields
  let phases := (projectFirst Fp FFp).comp tables
  let polar := (projectSecond Fp FFp).comp tables
  let fieldMap : Program P.K Q.K P.bitEncoding Q.bitEncoding :=
    rationalLinearProgram P Q old.toLinearMap
  let mappedScalar := fieldMap.comp scalar
  let mappedPhases := (mapFramedList fieldMap).comp phases
  let mappedPolar := (mapFramedList (mapFramedList fieldMap)).comp polar
  exact system.fanout (mappedScalar.fanout (mappedPhases.fanout mappedPolar))

/-- The field map program maps the quadratic network into the field. -/
@[simp] theorem fixedCyclicQuadraticFieldMapProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticFieldMapProgram P Q old).run input =
      fixedCyclicQuadraticFieldMap P Q old input := by
  simp [fixedCyclicQuadraticFieldMapProgram, fixedCyclicQuadraticFieldMap]

/-- The product source adds the unchanged physical group count. -/
noncomputable def fixedProductQuadraticFieldMapProgram :
    Program (FixedProductQuadraticNetworkWord P)
      (FixedProductQuadraticNetworkWord Q)
      (fixedProductQuadraticNetworkEncoding P)
      (fixedProductQuadraticNetworkEncoding Q) :=
  let C := fixedCyclicQuadraticNetworkEncoding P
  (projectFirst unaryNatBitEncoding C).fanout
    ((fixedCyclicQuadraticFieldMapProgram P Q old).comp
      (projectSecond unaryNatBitEncoding C))

/-- `fixedProductQuadraticFieldMapProgram` computes `fixedProductQuadraticFieldMap`. -/
@[simp] theorem fixedProductQuadraticFieldMapProgram_run
    (input : FixedProductQuadraticNetworkWord P) :
    (fixedProductQuadraticFieldMapProgram P Q old).run input =
      fixedProductQuadraticFieldMap P Q old input := by
  simp [fixedProductQuadraticFieldMapProgram,
    fixedProductQuadraticFieldMap]

end SymPlGH.Bridge
