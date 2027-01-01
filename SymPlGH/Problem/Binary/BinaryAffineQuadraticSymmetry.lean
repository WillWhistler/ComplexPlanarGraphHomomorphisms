module

public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPolar
public import SymPlGH.Core.Boolean.BooleanModFourPhaseInjective
public import Mathlib.Algebra.Module.Pi

/-!
# Symmetric Boolean quadratic phases

A mod-four quadratic phase has one-port values and a Boolean bilinear
polar form. If its values depend only on Hamming weight, the one-port
values agree and the polar form has one value on all pairs of distinct
ports. These are the coefficient constraints behind the F2 and F3
symmetric affine forms.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Core
open SymPlGH.Statement
open Classical

-- The bilinear form and quadratic phase must share the same function-space
-- additive structure. In Mathlib 4.35 their default Pi instances diverge.
local instance (priority := high) (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (Fin n → ZMod 2)).toAddCommMonoid

local instance (priority := high) (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

/-- The coordinate basis vector over the Boolean field. -/
def binaryUnitVector (n : ℕ) (i : Fin n) : Fin n → ZMod 2 :=
  Pi.single i 1

/-- The bit vector of the word with support `{i}` is the unit vector at `i`. -/
@[simp] theorem binaryWordBits_singleton
    {n : ℕ} (i : Fin n) :
    binaryWordBits (binaryWordOfSupport {i}) =
      binaryUnitVector n i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [binaryWordBits, binaryWordOfSupport, binaryUnitVector]
  · simp [binaryWordBits, binaryWordOfSupport,
      binaryUnitVector, h]

end SymPlGH.GHStatement
