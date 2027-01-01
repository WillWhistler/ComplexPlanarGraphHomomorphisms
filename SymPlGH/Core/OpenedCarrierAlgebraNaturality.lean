module

public import SymPlGH.Core.OpeningTensoratorFirstNaturality
public import SymPlGH.Core.OpeningTensoratorLastNaturality
public import SymPlGH.Core.OpenedRelativeProductUnit

/-!
# Naturality of an opened carrier algebra

Naturality through the first and last carriers places a
carrier inclusion on both inputs of the opening tensorator.
A unit- and product-preserving inclusion of carriers then
preserves the normalized opened product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {U X Y : Type*} [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "IX" => (1 : Matrix X X ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "IU" => (1 : Matrix U U ℂ)

variable (P : Matrix U U ℂ) (m : Matrix U (U × U) ℂ) (idem : P * P = P) (adj : Pᴴ = P)
  (output : P * m = m) (input : m * (P ⊗ₖ P) = m)
  (source : Matrix (Y × U) (U × Y) ℂ) (target : Matrix (X × U) (U × X) ℂ)
  (F : Matrix X Y ℂ) (support : MatrixPassNatural source source P)
  (natural : MatrixPassNatural sourceᴴ targetᴴ F)

local notation "cY" => projectedMatrixPassage P source
local notation "cX" => projectedMatrixPassage P target
local notation "V" => (P ⊗ₖ F)
local notation "AY" => openingTensoratorMatrix (Z := Y) P m cY
local notation "AX" => openingTensoratorMatrix (Z := X) P m cX
local notation "AXY" => openingTensoratorMatrix (Z := Y) P m cX

end SymPlGH.CopyPartition
