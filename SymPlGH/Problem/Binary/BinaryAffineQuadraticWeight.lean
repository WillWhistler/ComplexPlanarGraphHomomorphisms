module

public import SymPlGH.Problem.Binary.BinaryAffineQuadraticSymmetry
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Hamming-weight formula for a symmetric mod-four quadratic phase

The one-port value and common off-diagonal polar bit determine the
phase on every Boolean word. The formula is then applied to CFGW's
full-support affine signatures.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Core
open SymPlGH.Statement
open Classical

local instance (priority := high) (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (Fin n → ZMod 2)).toAddCommMonoid

local instance (priority := high) (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

end SymPlGH.GHStatement
