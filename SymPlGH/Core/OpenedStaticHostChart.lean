module

public import SymPlGH.Core.OpenedCarrierAlgebraNaturality
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# The mixed carrier chart after opening

The two carrier actions can use different inclusions. The
first inverse passage moves the first inclusion through
the tensorator, and the last carrier factor places the
second inclusion. Their product is therefore the opened
matrix of their coordinate chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {U X Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

local notation "IX" => (1 : Matrix X X ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "IZ" => (1 : Matrix Z Z ℂ)

variable (P : Matrix U U ℂ) (m : Matrix U (U × U) ℂ) (idem : P * P = P) (adj : Pᴴ = P)
  (output : P * m = m) (input : m * (P ⊗ₖ P) = m)
  (source : Matrix (X × U) (U × X) ℂ) (host : Matrix (Z × U) (U × Z) ℂ)
  (F : Matrix Z X ℂ) (G : Matrix Z Y ℂ)
  (support : MatrixPassNatural source source P) (natural : MatrixPassNatural sourceᴴ hostᴴ F)

local notation "cX" => projectedMatrixPassage P source
local notation "cZ" => projectedMatrixPassage P host
local notation "A" => openingTensoratorMatrix (Z := Y) P m cX
local notation "B" => openingTensoratorMatrix (Z := Z) P m cZ
local notation "T" => openingTensoratorMatrix (Z := Y) P m cZ
local notation "V" => (P ⊗ₖ F)
local notation "W" => (P ⊗ₖ G)

end SymPlGH.CopyPartition
