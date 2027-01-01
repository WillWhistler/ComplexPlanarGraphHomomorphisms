module

public import SymPlGH.Core.AlgebraicRegularReferenceCoordinates
public import SymPlGH.Core.SupportedFrobeniusTensorCoordinates

/-!
# The common physical point in the reference split

Matrix coefficients in the chosen split give the corresponding
linear combination of the physical matrix-unit columns. The same
combination supplies each opened action and spans the actual support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition.EmbeddedRegularMatrixUnits

open Matrix Module
open scoped Classical Kronecker InnerProductSpace

variable {F X : Type*} [Field F] [Fintype X]
  {embed : F →+* ℂ} {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (U : EmbeddedRegularMatrixUnits embed P m η)

local notation "read[" a "," i "," j "]" => Matrix.map (U.column a i j) embed
local notation "Split" => SplitMatrixProduct U.width

variable [DecidableEq X]

local notation "coords" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun X ℂ)

end SymPlGH.CopyPartition.EmbeddedRegularMatrixUnits
