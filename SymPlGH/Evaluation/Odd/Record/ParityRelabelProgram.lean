module

public import SymPlGH.Evaluation.Odd.Record.ParityRelabelCodes
public import SymPlGH.Evaluation.Odd.Record.PostfixLabelsProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The codes of the labels with values as a program

Lemma 15.24 (the pair is computed from the record).

`relabProgram m d`: from the token word of an expression, the codes of its labels and the values of its coupons in
their order (as naturals below `m`: the parities, or the codes of the members at the gaps), the codes of the labels
with values (`relabProgram_run`): token by token, the coupon numbered `c` gets `d·ε_c` added (`postLabels_relab`,
`relG_indexed`), and the codes are gathered in the prefix order (`prefixLabels_eq_gather`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured

namespace RelabProgram

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "CE" => prodBitEncoding TL (prodBitEncoding NLL NL)

/-- `x ↦ d·x` for `x < m`, as a fixed table. -/
noncomputable def scaleBelow (m d : ℕ) : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (List.range m) (fun x => d * x) 0

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

end RelabProgram

end SymPlGH.Evaluation.Odd.Record
