module

public import SymPlGH.Bridge.RawEdgeSortRowProgram
public import SymPlGH.Core.GaussianInstanceWireModes
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Core.PortOrder

/-!
# Input-paid Gaussian wire-mode frames

A fixed Fock presentation gives each wire sort a fixed finite number
of modes. The standard TM2 expands each physically supplied edge-sort
frame into that many unit frames, in edge-major and mode-major order.
The output size is therefore polynomial in the public input word, even
though the edge count itself is stored in binary. For well-formed
codes, its length is exactly the semantic physical pair count.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.SidePortSort
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} {Γ : Grading d}

/-- One unit token per mode of each wire sort. -/
def fixedSortModeTokens
    (B : CommonFockBases Γ) : List (List Unit) :=
  List.ofFn fun c : Fin Γ.sortCount =>
    List.replicate (B.modeCount c) ()

/-- One numeric sort tag expands to its fixed list of Fock mode tokens.
An out-of-range tag produces no modes. -/
noncomputable def numericSortModeTokensProgram
    (B : CommonFockBases Γ) :
    Program ℕ (List Unit) natBitEncoding
      (listBitEncoding unitBitEncoding) := by
  let table := constant natBitEncoding
    (listBitEncoding (listBitEncoding unitBitEncoding))
    (fixedSortModeTokens B)
  exact (selectFramedListGetD
    (listBitEncoding unitBitEncoding) []).comp
      ((Program.identity natBitEncoding).fanout table)

/-- The mode tokens program writes the mode tokens of a sort. -/
@[simp] theorem numericSortModeTokensProgram_run
    (B : CommonFockBases Γ) (sort : ℕ) :
    (numericSortModeTokensProgram B).run sort =
      (fixedSortModeTokens B)[sort]?.getD [] := rfl

end SymPlGH.Bridge.Gaussian
