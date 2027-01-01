module

public import SymPlGH.Problem.Entrance.EntranceSquarePaidPrefix
public import SymPlGH.Problem.Mixed.MixedEntrancePaidVacua

/-!
# Emit the original entrance with the square banks attached

The square's fixed paid receipt selects both bank coupons. The
original square order assigns their two rail pairs and both
source addresses, before the numbered comparison groups.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData L) (right : NativeBankShoreData Q)
  (fallbackRow : PaidEntranceTemplate P)

abbrev N_entranceSquarePaidQuery := natBitEncoding
abbrev W_entranceSquarePaidQuery := unaryNatBitEncoding
abbrev Counts_entranceSquarePaidQuery := prodBitEncoding W_entranceSquarePaidQuery W_entranceSquarePaidQuery
abbrev EntranceSquarePaidQuery.Numbers := prodBitEncoding N_entranceSquarePaidQuery N_entranceSquarePaidQuery
open EntranceSquarePaidQuery
abbrev Names_entranceSquarePaidQuery := listBitEncoding templateSocketBits
abbrev EntranceSquarePaidQuery.Shared := prodBitEncoding (prodBitEncoding Names_entranceSquarePaidQuery Names_entranceSquarePaidQuery) Names_entranceSquarePaidQuery
abbrev Coupon_entranceSquarePaidQuery := prodBitEncoding (localCouponBits P) Shared
abbrev EntranceSquarePaidQuery.Receipt := prodBitEncoding (prodBitEncoding (Coupon_entranceSquarePaidQuery (P := P)) (paidEntranceFieldBits P)) Numbers
abbrev EntranceSquarePaidQuery.Paid := paidEntranceTemplateBits P
abbrev Owner_entranceSquarePaidQuery := entrancePaidOwnerRowBits P
abbrev Owners_entranceSquarePaidQuery := listBitEncoding (Owner_entranceSquarePaidQuery (P := P))
abbrev EntranceSquarePaidQuery.Square := entrancePaidSquareRowBits P
abbrev Marks_entranceSquarePaidQuery := listBitEncoding foldedOwnerVacuumRowBits
abbrev Entry_entranceSquarePaidQuery := entrancePaidRosterInputBits P
abbrev EntranceSquarePaidQuery.Picks := listBitEncoding entranceComparisonSelectionBits

/-- Original owner address, its fixed completion receipt and
the ordered retained outer ports of the same signed square. -/
abbrev EntranceOriginalSquareSelection (P : Presentation l r) :=
  ℕ × (PaidEntranceReceipt P × List TemplateSocket)

/-- The bit encoding of `EntranceOriginalSquareSelection P`. -/
abbrev entranceOriginalSquareSelectionBits (P : Presentation l r) : BitEncoding (EntranceOriginalSquareSelection P) :=
  prodBitEncoding N_entranceSquarePaidQuery (prodBitEncoding (Receipt (P := P)) Names_entranceSquarePaidQuery)

abbrev EntranceSquarePaidQuery.Selection := entranceOriginalSquareSelectionBits P
abbrev EntranceSquarePaidQuery.Selections := listBitEncoding (Selection (P := P))
abbrev Indexed_entranceSquarePaidQuery := prodBitEncoding N_entranceSquarePaidQuery (Selection (P := P))

attribute [local irreducible] emitPaidEntranceReceipt

set_option maxRecDepth 1950 in
def emitOriginalSquareRowProgram :
    Program ((ℕ × ℕ) × (ℕ × EntranceOriginalSquareSelection P)) (EntrancePaidSquareRow P)
      (prodBitEncoding Counts_entranceSquarePaidQuery (Indexed_entranceSquarePaidQuery (P := P))) (Square (P := P)) := by
  let inBits := prodBitEncoding Counts_entranceSquarePaidQuery (Indexed_entranceSquarePaidQuery (P := P))
  let counts := projectFirst Counts_entranceSquarePaidQuery (Indexed_entranceSquarePaidQuery (P := P))
  let indexed := projectSecond Counts_entranceSquarePaidQuery (Indexed_entranceSquarePaidQuery (P := P))
  let rank := (projectFirst N_entranceSquarePaidQuery (Selection (P := P))).comp indexed
  let selected := (projectSecond N_entranceSquarePaidQuery (Selection (P := P))).comp indexed
  let site := (projectFirst N_entranceSquarePaidQuery (prodBitEncoding (Receipt (P := P)) Names_entranceSquarePaidQuery)).comp selected
  let body := (projectSecond N_entranceSquarePaidQuery (prodBitEncoding (Receipt (P := P)) Names_entranceSquarePaidQuery)).comp selected
  let receipt := (projectFirst (Receipt (P := P)) Names_entranceSquarePaidQuery).comp body
  let ports := (projectSecond (Receipt (P := P)) Names_entranceSquarePaidQuery).comp body
  let leftRails := (entranceVacuumSocketsProgram false).comp (((unaryToBinary.comp (projectFirst W_entranceSquarePaidQuery W_entranceSquarePaidQuery)).comp
      counts).fanout rank)
  let rightRails := (entranceVacuumSocketsProgram true).comp (((unaryToBinary.comp (projectSecond W_entranceSquarePaidQuery W_entranceSquarePaidQuery)).comp
      counts).fanout rank)
  let rows := (emitPaidEntranceReceipt left right).comp (receipt.fanout ((rightRails.fanout leftRails).fanout ports))
  let readRow (index : ℕ) := (selectFramedListGetD (Paid (P := P)) fallbackRow).comp ((constant inBits N_entranceSquarePaidQuery index).fanout
      rows)
  let banks := (projectSecond _ Numbers).comp receipt
  exact site.fanout ((readRow 0).fanout (((readRow 1).fanout (readRow 2)).fanout banks))

set_option maxRecDepth 1950 in
private theorem emitOriginalSquareRowProgram_run (counts : ℕ × ℕ) (i : ℕ) (pick : EntranceOriginalSquareSelection P) :
    let printed := (emitPaidEntranceReceipt left right).run (pick.2.1,
      ((List.ofFn (fun j : Fin 2 => (true,counts.2+(j.val+2*i))),
        List.ofFn (fun j : Fin 2 => (false,counts.1+(j.val+2*i)))),pick.2.2))
    (emitOriginalSquareRowProgram left right fallbackRow).run (counts,i,pick) =
      (pick.1,printed[0]?.getD fallbackRow,(printed[1]?.getD fallbackRow,printed[2]?.getD fallbackRow),pick.2.1.2) := by
  simp only [emitOriginalSquareRowProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    unaryToBinary_run,entranceVacuumSocketsProgram_run,selectFramedListGetD_run,constant_run]

/-- The old owner rows and selected squares retain their original
orders. Counts give the old shore address limits. -/
abbrev EntranceSquarePaidQueryInput (P : Presentation l r) :=
  (List (EntrancePaidOwnerRow P) × List (EntranceOriginalSquareSelection P)) ×
    ((ℕ × ℕ) × List EntranceComparisonSelection)

abbrev EntranceSquarePaidQuery.Original := prodBitEncoding (Owners_entranceSquarePaidQuery (P := P)) (Selections (P := P))
abbrev Comparison := prodBitEncoding Counts_entranceSquarePaidQuery Picks

/-- The bit encoding of `EntranceSquarePaidQueryInput P`. -/
abbrev entranceSquarePaidQueryInputBits (P : Presentation l r) : BitEncoding (EntranceSquarePaidQueryInput P) :=
  prodBitEncoding (Original (P := P)) Comparison

set_option maxRecDepth 2150 in
/-- Emit the expanded query input and the source rows from the
same computed square completions. -/
def prepareSquarePaidQueryProgram :
    Program (EntranceSquarePaidQueryInput P) (EntrancePaidRosterInput P × List FoldedOwnerVacuumRow)
      (entranceSquarePaidQueryInputBits P) (prodBitEncoding (Entry_entranceSquarePaidQuery (P := P)) Marks_entranceSquarePaidQuery) := by
  let original := projectFirst (Original (P := P)) Comparison
  let old := (projectFirst (Owners_entranceSquarePaidQuery (P := P)) (Selections (P := P))).comp original
  let squares := (projectSecond (Owners_entranceSquarePaidQuery (P := P)) (Selections (P := P))).comp original
  let comparison := projectSecond (Original (P := P)) Comparison
  let counts := (projectFirst Counts_entranceSquarePaidQuery Picks).comp comparison
  let choices := (projectSecond Counts_entranceSquarePaidQuery Picks).comp comparison
  let emitted := (indexedRetainedWordRow (emitOriginalSquareRowProgram left right fallbackRow)).comp (counts.fanout
      squares)
  let retained := (entrancePaidSquarePrefixProgram P fallbackRow).comp (old.fanout emitted)
  let paid := (mapFramedList (projectFirst (Paid (P := P)) foldedOwnerVacuumRowBits)).comp retained
  let vacua := (mapFramedList (projectSecond (Paid (P := P)) foldedOwnerVacuumRowBits)).comp retained
  let size := (framedListLengthUnary (Selection (P := P))).comp squares
  let extra := addUnary.comp (size.fanout size)
  let expanded := (addUnary.comp (((projectFirst W_entranceSquarePaidQuery W_entranceSquarePaidQuery).comp counts).fanout extra)).fanout
    (addUnary.comp (((projectSecond W_entranceSquarePaidQuery W_entranceSquarePaidQuery).comp counts).fanout extra))
  exact (expanded.fanout (paid.fanout choices)).fanout vacua

set_option maxRecDepth 2250 in
/-- The prepare program builds the square paid query from the owner rows and selected squares. -/
theorem prepareSquarePaidQueryProgram_run (old : List (EntrancePaidOwnerRow P))
    (squares : List (EntranceOriginalSquareSelection P)) (counts : ℕ × ℕ) (picks : List EntranceComparisonSelection) :
    let emitted := squares.mapIdx fun i pick =>
      let rows := (emitPaidEntranceReceipt left right).run (pick.2.1,
        ((List.ofFn (fun j : Fin 2 => (true,counts.2+(j.val+2*i))),
          List.ofFn (fun j : Fin 2 => (false,counts.1+(j.val+2*i)))),pick.2.2))
      (pick.1,rows[0]?.getD fallbackRow,(rows[1]?.getD fallbackRow,rows[2]?.getD fallbackRow),pick.2.1.2)
    let retained := (entrancePaidSquarePrefixProgram P fallbackRow).run (old,emitted)
    (prepareSquarePaidQueryProgram left right fallbackRow).run ((old,squares),counts,picks) =
      (((counts.1+squares.length*2, counts.2+squares.length*2), (retained.map Prod.fst, picks)),
          retained.map Prod.snd) := by
  simp only [prepareSquarePaidQueryProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    indexedRetainedWordRow_run,emitOriginalSquareRowProgram_run,mapFramedList_run,
    framedListLengthUnary_run,addUnary_run,Nat.mul_two]
  rfl

variable {U Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster left right one original kind) {count width : ℕ}
  (slots : Slot ≃ Fin width) (coupons : Fin count → FixedCoupon original kind)
  (fallback : CompletedEntranceCoupon P)

local notation "Prepare" => prepareSquarePaidQueryProgram left right fallbackRow
local notation "Write" => roster.paidEntranceTemplateRowsProgram slots coupons fallback

/-- The placed atlas certifies the emitted roster on the expanded
prefix, which is the same roster used to write comparison source names. -/
abbrev LegalSquarePaidQueryInput :=
  {x : EntranceSquarePaidQueryInput P // LegalPaidEntranceRoster R (Write) ((Prepare).run x).1}

/-- The bit encoding of `LegalSquarePaidQueryInput left right fallbackRow roster slots coupons
    fallback`. -/
abbrev legalSquarePaidQueryInputBits :
    BitEncoding (LegalSquarePaidQueryInput left right fallbackRow roster slots coupons fallback) :=
  BitEncoding.restrict (entranceSquarePaidQueryInputBits P)
    (fun x => LegalPaidEntranceRoster R (Write) ((Prepare).run x).1)

attribute [local irreducible] prepareSquarePaidQueryProgram entrancePaidQueryWithVacuaProgram

set_option maxRecDepth 2200 in
/-- The exact paid query consumes the same emitted square rows
as its returned original owner directory. -/
def squarePaidQueryWithVacuaProgram :
    Program (LegalSquarePaidQueryInput left right fallbackRow roster slots coupons fallback)
      ((ResidueInput R × P.field.K) × List FoldedOwnerVacuumRow)
      (legalSquarePaidQueryInputBits left right fallbackRow roster slots coupons fallback)
      (prodBitEncoding (prodBitEncoding (residueInputBits R) (paidEntranceFieldBits P)) Marks_entranceSquarePaidQuery) := by
  let staged := (Prepare).restrictInput
    (predicate := fun x => LegalPaidEntranceRoster R (Write) ((Prepare).run x).1)
  let old := (projectSecond (Entry_entranceSquarePaidQuery (P := P)) Marks_entranceSquarePaidQuery).comp staged
  let ready := ((projectFirst (Entry_entranceSquarePaidQuery (P := P)) Marks_entranceSquarePaidQuery).comp staged).certifyOutput (fun x => x.property)
  exact (roster.entrancePaidQueryWithVacuaProgram slots coupons fallback).comp (old.fanout ready)

end SymPlGH.TwoSorted.NativeSourceOneRoster
