module

public import SymPlGH.Decision.Compile.Bal.DetectorBranchB
public import SymPlGH.Decision.Spaces.Pair.SymAlphabet

/-!
# The bounded pair theorem of a corner over the full reference

Sections 43 and 44; Theorem 45.2.
`PairShapeDataBE pnorm bnd` is `PairShapeDataBo` read over the full reference: the alphabet of the pair setup of the
corner of `o` — its letters and its restricted remainders — flattened into the ranges of the symmetric ranges of `o`
(`flatR`), realized by a bimodule realization of the symmetric ranges over the reference of the whole category. A
restricted word of `w` is realized with at most `p^|w| k` coordinates and a restricted central letter with at most
`p³`, both as symmetric ranges (`cornerSym`). The unit of the corner need not be simple.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

end SymPlGH.Decision.Compile.Bal
