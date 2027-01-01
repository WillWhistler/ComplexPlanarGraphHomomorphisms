module

public import SymPlGH.Core.OuterReferenceCoring

/-!
# Serial composition in the open reference coring

The ordered source of a completed coupon consists of two base
factors followed by its live carrier. Inserting the base unit
between the outside factors exposes the supported inverse
passage on the intermediate carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {F U : Type*} [Field F]

local notation "Id[" A "]" => (1 : Matrix A A F)

variable {X Y Z : Type*} [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Multiply the two outer-register inputs while keeping the
carrier after both of them. -/
def openReferenceMerge (product : Matrix U (U × U) F) (X : Type*) [DecidableEq X] :
    Matrix (U × X) (U × (U × X)) F :=
  (product ⊗ₖ Id[X]).submatrix id (Equiv.prodAssoc U U X).symm

/-- A coupon read in the original carrier coordinates, with
one reference cable passed around it and multiplied back into
the outside base. -/
def openReferenceCompletion {V : Type*} [Fintype V] [DecidableEq V]
    (product : Matrix U (U × U) F)
    (pass : Matrix (X × V) (U × X) F) (back : Matrix (U × Y) (Y × V) F)
    (coupon : Matrix Y X F) : Matrix (U × Y) (U × (U × X)) F :=
  openReferenceMerge product Y * (Id[U] ⊗ₖ (back * (coupon ⊗ₖ Id[V]) * pass))

end SymPlGH.CopyPartition
