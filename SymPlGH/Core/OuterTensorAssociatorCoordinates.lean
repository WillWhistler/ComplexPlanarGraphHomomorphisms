module

public import SymPlGH.Core.TensorProductMatrixAssociator
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Reassociation inside a tensor factor

An associator applied to the right tensor factor has the
same coordinate change on that factor, with the left index
retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module
open scoped Kronecker TensorProduct

section TensorMap

variable {S M N P Q : Type*} [CommSemiring S]
  [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
  [AddCommMonoid P] [Module S P] [AddCommMonoid Q] [Module S Q]
variable {I J I' J' : Type*} [Fintype I] [Fintype J] [Finite I'] [Finite J']
  [DecidableEq I] [DecidableEq J]

end TensorMap

variable {S W K X Y Z : Type*} [CommRing S] [AddCommMonoid W] [Module S W]
  [AddCommGroup K] [Module S K] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]
variable {I U A B C : Type*} [Fintype I] [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq U] [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable (bW : Basis I S W) (bK : Basis U S K) (bX : Basis A S X) (bY : Basis B S Y) (bZ : Basis C S Z)

local notation "L" => Module.Basis.tensorProduct (Module.Basis.tensorProduct bX bY) bZ
local notation "R" => Module.Basis.tensorProduct bX (Module.Basis.tensorProduct bY bZ)

end SymPlGH.CopyPartition
