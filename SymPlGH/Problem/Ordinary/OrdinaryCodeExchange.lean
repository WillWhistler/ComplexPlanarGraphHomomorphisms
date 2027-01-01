module

public import SymPlGH.Problem.Ordinary.OrdinaryPairedPassage
public import SymPlGH.Problem.Ordinary.OrdinaryCodeProduct

/-!
# The exchange of the ordinary atom code

The paired cable is capped on both ends by the same two
atom projections. The normalized read is the compression
at the original pair order and in the same orthonormal chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlacedUniformCodeModel

open SymPlGH CopyPartition
open SymPlGH.TwoSorted (codePairInclusion)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {L : OrderedTensorLibrary C K} {embed : K →+* ℂ} (D : PlacedUniformCodeModel L embed)

local notation "Atom" => Fin D.split.blockCount
local notation "J[" a "]" => ordinaryCodeAtomChart D.split a
local notation "Pair" => C × C
local notation "Wire" => Matrix (Fin 1 → C) (Fin 1 → C) ℂ

end SymPlGH.PlacedUniformCodeModel

namespace SymPlGH.OrdinaryUniformCodeModel

open SymPlGH CopyPartition
open SymPlGH.TwoSorted (codePairInclusion)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ} (D : OrdinaryUniformCodeModel tables embed)

local notation "Atom" => Fin D.split.blockCount
local notation "J[" a "]" => ordinaryCodeAtomChart D.split a
local notation "Pair" => C × C
local notation "Wire" => Matrix (Fin 1 → C) (Fin 1 → C) ℂ

end SymPlGH.OrdinaryUniformCodeModel
