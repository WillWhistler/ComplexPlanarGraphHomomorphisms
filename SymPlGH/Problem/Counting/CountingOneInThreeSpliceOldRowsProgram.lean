module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverRowsProgram
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Physical two-site replacement in the old clause table

The indexed framed-row host supplies each physical clause index. Its
client compares that index and each fixed slot `0,1,2` against both
supplied occurrence sites, then chooses `n`, `n+1`, or the original
literal. The first site has precedence when sites coincide.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreeSpliceOldRowsProgram

open SymPlGH.Complexity.Structured
open OneInThreeSpliceRaw

abbrev CountingOneInThreeSpliceOldRowsProgram.N := natBitEncoding
open CountingOneInThreeSpliceOldRowsProgram
abbrev CountingOneInThreeSpliceOldRowsProgram.Site := prodBitEncoding N N
abbrev CountingOneInThreeSpliceOldRowsProgram.Sites := prodBitEncoding Site Site
abbrev CountingOneInThreeSpliceOldRowsProgram.Triple := prodBitEncoding N Site
abbrev CountingOneInThreeSpliceOldRowsProgram.Rows := listBitEncoding Triple
abbrev CountingOneInThreeSpliceOldRowsProgram.Context := prodBitEncoding N Sites
abbrev CountingOneInThreeSpliceOldRowsProgram.Indexed := prodBitEncoding N Triple
abbrev CountingOneInThreeSpliceOldRowsProgram.ClientInput := prodBitEncoding Context Indexed

noncomputable def CountingOneInThreeSpliceOldRowsProgram.contextField :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ClientInput Context :=
  projectFirst Context Indexed

noncomputable def indexedField :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      (ℕ × (ℕ × ℕ × ℕ)) ClientInput Indexed :=
  projectSecond Context Indexed

noncomputable def CountingOneInThreeSpliceOldRowsProgram.nField :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectFirst N Sites).comp contextField

noncomputable def CountingOneInThreeSpliceOldRowsProgram.sitesField :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      ((ℕ × ℕ) × (ℕ × ℕ)) ClientInput Sites :=
  (projectSecond N Sites).comp contextField

noncomputable def CountingOneInThreeSpliceOldRowsProgram.firstSite :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) ClientInput Site :=
  (projectFirst Site Site).comp sitesField

noncomputable def CountingOneInThreeSpliceOldRowsProgram.secondSite :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) ClientInput Site :=
  (projectSecond Site Site).comp sitesField

noncomputable def rowField :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectFirst N Triple).comp indexedField

noncomputable def CountingOneInThreeSpliceOldRowsProgram.clauseField :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      (ℕ × ℕ × ℕ) ClientInput Triple :=
  (projectSecond N Triple).comp indexedField

noncomputable def CountingOneInThreeSpliceOldRowsProgram.firstRow :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectFirst N N).comp firstSite

noncomputable def firstSlot :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectSecond N N).comp firstSite

noncomputable def secondRow :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectFirst N N).comp secondSite

noncomputable def secondSlot :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectSecond N N).comp secondSite

noncomputable def CountingOneInThreeSpliceOldRowsProgram.oldFirst :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectFirst N Site).comp clauseField

noncomputable def oldRemaining :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) (ℕ × ℕ) ClientInput Site :=
  (projectSecond N Site).comp clauseField

noncomputable def CountingOneInThreeSpliceOldRowsProgram.oldSecond :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectFirst N N).comp oldRemaining

noncomputable def oldThird :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (projectSecond N N).comp oldRemaining

/-- Compare the physical row index and one fixed slot with one of the
two source occurrence sites. -/
noncomputable def CountingOneInThreeSpliceOldRowsProgram.atSite
    (row slot : Program
      ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N)
    (fixedSlot : ℕ) :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) Bool
      ClientInput boolBitEncoding :=
  (ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)).comp
      ((equal.comp (rowField.fanout row)).fanout
        (equal.comp
          (slot.fanout (constant ClientInput N fixedSlot))))

/-- The physical value for one slot, with first-site precedence. -/
noncomputable def slotValue (fixedSlot : ℕ)
    (old : Program
      ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N) :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ))) ℕ ClientInput N :=
  (selectByBool N).comp
    ((atSite firstRow firstSlot fixedSlot).fanout
      (nField.fanout
        ((selectByBool N).comp
          ((atSite secondRow secondSlot fixedSlot).fanout
            ((successor.comp nField).fanout old)))))

/-- Standard-TM2 client for one indexed old clause. -/
noncomputable def clause :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ × ℕ)))
      (ℕ × ℕ × ℕ) ClientInput Triple :=
  (slotValue 0 oldFirst).fanout
    ((slotValue 1 oldSecond).fanout
      (slotValue 2 oldThird))

/-- The old rows program writes the rows of a clause. -/
@[simp] theorem clause_run
    (n rowIndex : ℕ) (first second : ℕ × ℕ)
    (entry : ℕ × ℕ × ℕ) :
    clause.run ((n, (first, second)), (rowIndex, entry)) =
      spliceClause n first second rowIndex entry := by
  rcases first with ⟨fr, fs⟩
  rcases second with ⟨sr, ss⟩
  rcases entry with ⟨a, b, c⟩
  simp [clause, slotValue, spliceClause, spliceEntry,
    atSite, contextField, indexedField, nField, sitesField,
    firstSite, secondSite, rowField, clauseField,
    firstRow, firstSlot, secondRow, secondSlot,
    oldFirst, oldSecond, oldThird, oldRemaining,
    Bool.and_eq_true, Prod.mk.injEq]
  simp only [eq_comm (a := (0 : ℕ)) (b := fs),
    eq_comm (a := (1 : ℕ)) (b := fs),
    eq_comm (a := (2 : ℕ)) (b := fs),
    eq_comm (a := (0 : ℕ)) (b := ss),
    eq_comm (a := (1 : ℕ)) (b := ss),
    eq_comm (a := (2 : ℕ)) (b := ss)]
  simp

/-- Physical indexed scan of every old clause. -/
noncomputable def rows :
    Program ((ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      List (ℕ × ℕ × ℕ))
      (List (ℕ × ℕ × ℕ))
      (prodBitEncoding Context Rows) Rows :=
  indexedRetainedWordRow clause

/-- The old rows program replaces the two selected occurrences in the old clause table. -/
@[simp] theorem rows_run
    (n : ℕ) (first second : ℕ × ℕ)
    (entries : List (ℕ × ℕ × ℕ)) :
    rows.run ((n, (first, second)), entries) =
      spliceOldClauses n first second entries := by
  simp [rows, spliceOldClauses]

end SymPlGH.Problem.OneInThreeSpliceOldRowsProgram
