module

public import SymPlGH.Evaluation.Odd.Record.CombChainSteps
public import SymPlGH.Evaluation.Odd.Record.JoinCandProgram

/-!
# The chains of coordinates as programs

See Section 15.

One level of several chains of coordinates (`CChain.batchStep`) as a program (`CChain.batchStepP`), the step of the
upward table of the monomial codes of the flagged members (`CChain.monoTabStep`, `CChain.monoTabStepP`), and their
capped folds over the levels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg
open scoped BigOperators

namespace CChain

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)

/-- The encoding of a level of the chains: the weights of every chain, the flags and the coordinates of the level. -/
abbrev levelBits : BitEncoding (List (List P.K) × (List ℕ × List (List P.K))) :=
  prodBitEncoding KLL (prodBitEncoding NL KLL)

variable {P}

end CChain

end SymPlGH.Evaluation.Odd.Record
