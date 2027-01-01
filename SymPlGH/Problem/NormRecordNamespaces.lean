module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Reader addresses of a temporary norm record

The two copies share only the original continuations along which
they are sewn. An occurrence in either copy keeps the original
identifier and receives a tag for the copy or the shared boundary.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

noncomputable section

/-- Addresses agree between copies only at the sewn names. Within
one copy, an occurrence sharing a name continues to share it. -/
def normRecordName (mirror : Bool) (boundary : List ℕ) (name : ℕ) : ℕ :=
  3 * name + if name ∈ boundary then 2 else if mirror then 1 else 0

abbrev NormRecordNamespaces.NatBits := natBitEncoding
open NormRecordNamespaces
abbrev NormRecordNamespaces.Word := listBitEncoding NatBits
abbrev NormRecordNamespaces.Rows := listBitEncoding Word

def normRecordNameProgram (mirror : Bool) :
    Program (List ℕ × ℕ) ℕ (prodBitEncoding Word NatBits) NatBits := by
  let input := prodBitEncoding Word NatBits
  let boundary := projectFirst Word NatBits
  let name := projectSecond Word NatBits
  let position := (firstIndexFramedList NatBits).comp (name.fanout boundary)
  let count := (lengthFramedList NatBits).comp boundary
  let flag := lessThan.comp (position.fanout count)
  let tag := (selectByBool NatBits).comp (flag.fanout
    ((constant input NatBits 2).fanout (constant input NatBits (if mirror then 1 else 0))))
  let double := add.comp (name.fanout name)
  let base := add.comp (double.fanout name)
  exact add.comp (base.fanout tag)

@[simp] theorem normRecordNameProgram_run (mirror : Bool) (boundary : List ℕ) (name : ℕ) :
    (normRecordNameProgram mirror).run (boundary,name) = normRecordName mirror boundary name := by
  simp [normRecordNameProgram, normRecordName, List.idxOf_lt_length_iff]
  omega

/-- The two physical lists of occurrence rows are kept in their
original orders. At closure the supplied seam names are shared. -/
def normRecordScopesProgram :
    Program (List ℕ × (List (List ℕ) × List (List ℕ))) (List (List ℕ) × List (List ℕ))
      (prodBitEncoding Word (prodBitEncoding Rows Rows)) (prodBitEncoding Rows Rows) := by
  let boundary := projectFirst Word (prodBitEncoding Rows Rows)
  let copies := projectSecond Word (prodBitEncoding Rows Rows)
  let original := (projectFirst Rows Rows).comp copies
  let mirror := (projectSecond Rows Rows).comp copies
  let write (side : Bool) := retainedWordRow (retainedWordRow (normRecordNameProgram side))
  exact ((write false).comp (boundary.fanout original)).fanout ((write true).comp (boundary.fanout mirror))

/-- The scopes program renames the original and mirrored scopes. -/
@[simp] theorem normRecordScopesProgram_run (boundary : List ℕ) (original mirror : List (List ℕ)) :
    normRecordScopesProgram.run (boundary,original,mirror) =
      (original.map (List.map (normRecordName false boundary)),
        mirror.map (List.map (normRecordName true boundary))) := by
  simp [normRecordScopesProgram]

end
end SymPlGH.TwoSorted
