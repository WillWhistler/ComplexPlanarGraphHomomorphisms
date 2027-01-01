module

public import SymPlGH.Core.LeftKrausHostComposition
public import SymPlGH.Core.SplitExpectationAtomChannel
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import SymPlGH.Problem.Native.NativeSaturatedNormalizer
public import SymPlGH.Problem.Native.NativeCommonCodeSaturation

/-!
# Native spatial saturation in the original host order

Compose with the common expectation using the same
implementing unitary as the supplied native channel. The
two native returns identify the exact common code, and the
same unitary permutes its atoms on the original host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "E" => C.expectation
local notation "P₀" => C.split.codeAtom
local notation "splitFactor" => transportedKrausFactor C.split.unitary
  (splitBlockKrausFactor C.split.size C.split.multiplicity)

end SymPlGH.TwoSorted.NativeUniformCodeModel
