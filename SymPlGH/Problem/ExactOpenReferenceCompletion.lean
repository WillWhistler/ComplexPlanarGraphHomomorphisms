module

public import SymPlGH.Core.OpenReferenceCoring
public import SymPlGH.Problem.FixedFieldBalancedChildProduct

/-!
# A live reference completion over the supplied number field

The carrier passage is projected on the reference cable, and
the return passage is its exact adjoint. The actual coupon is
read in the original carrier coordinates throughout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
    (F : ExactFieldPresentation) (conjugate : F.K →+* F.K)

local notation "Id[" A "]" => (1 : Matrix A A F.K)
local notation "emb" => F.complexEmbedding

/-- Restrict the exact passage to the supported reference cable. -/
def exactProjectedReferencePassage (support : Matrix U U F.K)
    (pass : Matrix (X × U) (U × X) F.K) : Matrix (X × U) (U × X) F.K :=
  (Id[X] ⊗ₖ support) * pass

end SymPlGH.Record
