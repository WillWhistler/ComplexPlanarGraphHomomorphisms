module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff

/-! First occurrence of a position and station in a list of disc entries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (NB)

variable {P : PlusData} {Ω : Type} [Fintype Ω] [DecidableEq Ω] {I : Type} {eI : BitEncoding I}
    (ep : Program I (List (DiscEntry P × Ω)) eI (listBitEncoding (prodBitEncoding (discEntryBits P) (finTypeBits Ω))))
    (pp : Program I (List Step) eI stepsBits) (op : Program I Ω eI (finTypeBits Ω))

/-- Return the first matching index, or the list length if no row matches. -/
def rowFindP : Program I ℕ eI NB :=
  let entry := projectFirst (discEntryBits P) (finTypeBits Ω)
  let position := (projectFirst stepsBits _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp entry))
  let station := projectSecond (discEntryBits P) (finTypeBits Ω)
  let keys := (mapFramedList (position.fanout station)).comp ep
  (firstIndexFramedList (prodBitEncoding stepsBits (finTypeBits Ω))).comp ((pp.fanout op).fanout keys)

theorem rowFindP_run (x : I) :
    (rowFindP ep pp op).run x =
      ((ep.run x).map (fun a => (a.1.2.2.1, a.2))).idxOf (pp.run x, op.run x) := by
  simp only [rowFindP, Program.comp_run, Program.fanout_run, mapFramedList_run, firstIndexFramedList_run]
  rfl


end SymPlGH.Paper.Section14Record
