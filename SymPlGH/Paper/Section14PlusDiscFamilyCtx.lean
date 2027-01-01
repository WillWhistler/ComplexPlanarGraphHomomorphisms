module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-!
# The context of the programs of the symbolic parts of the nodes (Lemma 14.36)

The program of the symbolic parts of one node reads the node with its address, the tokens of the parts of the earlier
nodes, and a context: the record, the items of its nodes, the gaps to be kept open and the lengths of the words of
the program of the expansion (`SDiscCtx`). Its specification (`StepProgSpec`): at every context whose lengths are those
of the program of the expansion, it prints the tokens of the symbolic parts given by a symbolic step, read with the
program of the record, the items of the context, its gaps, and the legs `legOf` of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-- **The context of the programs of the nodes**: the record, the items of its nodes, the gaps to be kept open, the
lengths of the words of the program of the expansion. -/
abbrev SDiscCtx : Type := Record × (List (Option (List Item × List Item)) × (List ℕ × List ℕ))

/-- The encoding of the context. -/
abbrev sctxBits : BitEncoding SDiscCtx := prodBitEncoding recordData (prodBitEncoding LAccB (prodBitEncoding LNB LNB))

variable {P : PlusData}

/-- **The input of the program of a node**: the node with its address, the tokens of the parts of the earlier nodes,
and the context. -/
abbrev SIn (P : PlusData) : Type := ((ℕ × ENode) × List (TokParts P)) × SDiscCtx

/-- The encoding of the input of the program of a node. -/
abbrev sinBits (P : PlusData) : BitEncoding (SIn P) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding NB enodeBits) (listBitEncoding (tokPartsBits P))) sctxBits

variable (Cat : PlusCatalogue P)

/-- The items of the nodes of a context. -/
def SDiscCtx.legs (c : SDiscCtx) : ℕ → Option (List Item × List Item) := fun j => c.2.1.getD j none

/-- **A context is sound** when its lengths are those of the words of the program of the expansion. -/
def SDiscCtx.Sound (c : SDiscCtx) : Prop := c.2.2.2 = wordLens (Cat.plusProgram c.1.program)

/-- **The specification of the program of a node**: at every sound context, for the symbolic parts `sl` of the
earlier nodes, it prints the tokens of the symbolic parts of the node given by the symbolic step `sstep` (read with
the program of the record, the legs `legOf` of the record, the items and the gaps of the context). -/
def StepProgSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (sstep : WordProgram → (ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) → (ℕ → Option (List Item × List Item)) →
      List ℕ → (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P)
    (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)) (e : ENode) : Prop :=
  ∀ (c : SDiscCtx) (sl : List (SNodeParts P)) (i : ℕ), c.Sound Cat →
    stepP.run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => sl.getD j sNone) i e).toks Cat c.1.program

end SymPlGH.Paper.Section14Record
