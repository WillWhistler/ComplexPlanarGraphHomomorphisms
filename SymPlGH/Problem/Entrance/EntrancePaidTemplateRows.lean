module

public import SymPlGH.Problem.Numbered.NumberedEntranceTemplate
public import SymPlGH.Problem.Entrance.EntrancePaidVacuumTemplate
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Emit a completed owner's three paid template rows

A single original label fixes the completed graph, both vacuum labels
and all three field payments. The shared socket columns name the same
new vertices on the owner and on the corresponding paid bank source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} (P : Presentation l r)

/-- Keep the original template and its exact field payment together. -/
abbrev PaidEntranceTemplate := TemplateOccurrence P × P.field.K

/-- The bit encoding of `P.field.K`. -/
abbrev paidEntranceFieldBits : BitEncoding P.field.K :=
  (PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis).toFinEncoding

/-- The bit encoding of paid entrance templates. -/
abbrev paidEntranceTemplateBits := prodBitEncoding (templateOccurrenceBits P) (paidEntranceFieldBits P)

abbrev EntrancePaidTemplateRows.Names := listBitEncoding templateSocketBits
open EntrancePaidTemplateRows
abbrev EntrancePaidTemplateRows.Shared := prodBitEncoding (prodBitEncoding Names Names) Names
abbrev EntrancePaidTemplateRows.Numbers := prodBitEncoding natBitEncoding natBitEncoding
abbrev Key_entrancePaidTemplateRows := prodBitEncoding boolBitEncoding Numbers
abbrev Coupon_entrancePaidTemplateRows (P : Presentation l r) := prodBitEncoding (localCouponBits P) Shared
abbrev EntrancePaidTemplateRows.Owner (P : Presentation l r) := prodBitEncoding (Coupon_entrancePaidTemplateRows P) (paidEntranceFieldBits P)
abbrev EntrancePaidTemplateRows.Receipt (P : Presentation l r) := prodBitEncoding (Owner P) Numbers
abbrev Rows_entrancePaidTemplateRows (P : Presentation l r) := listBitEncoding (paidEntranceTemplateBits P)

variable {P} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {width count : ℕ}
  (slots : Slot ≃ Fin width) (coupons : Fin count → FixedCoupon original kind)

/-- A paid entrance receipt: a coupon and its field multiplier. -/
abbrev PaidEntranceReceipt (P : Presentation l r) :=
  (CompletedEntranceCoupon P × P.field.K) × (ℕ × ℕ)

/-- The emitted receipt refers to just one physical owner. -/
def paidEntranceReceipt (label : EntranceLabel count kind) : PaidEntranceReceipt P :=
  let J := roster.entranceCompletion coupons label
  ((J.completedLocalCoupon,(J.owner.scale : P.field.K)),roster.entranceVacuumNumbers coupons label)

def paidEntranceReceiptAt (key : PrintedEntranceLabel) : Option (PaidEntranceReceipt P) :=
  (roster.entranceOwnerAt coupons slots key).map fun read =>
    ((read.2.completedLocalCoupon,(read.2.owner.scale : P.field.K)),roster.entranceVacuumNumbers coupons read.1)

def paidEntranceKeys : List PrintedEntranceLabel := by
  classical
  exact (Finset.univ : Finset (EntranceLabel count kind)).toList.map (entranceLabelNumber slots)

/-- The finite table is fixed with the palette and records the exact
completed graph and owner factor alongside its two bank numbers. -/
def paidEntranceReceiptProgram : Program PrintedEntranceLabel (Option (PaidEntranceReceipt P))
    Key_entrancePaidTemplateRows (optionBitEncoding (Receipt P)) :=
  fixedFiniteValueTableProgram Key_entrancePaidTemplateRows (optionBitEncoding (Receipt P))
      (paidEntranceKeys (count := count) (kind := kind) slots)
    (roster.paidEntranceReceiptAt slots coupons) none

omit [Fintype Kind] in
private theorem paidEntranceKeys_mem (label : EntranceLabel count kind) :
    entranceLabelNumber slots label ∈ paidEntranceKeys (count := count) (kind := kind) slots := by
  classical
  exact List.mem_map.mpr ⟨label,by simp,rfl⟩

/-- The paid entrance receipt program returns the receipt of each label. -/
theorem paidEntranceReceiptProgram_at (label : EntranceLabel count kind) :
    (roster.paidEntranceReceiptProgram slots coupons).run (entranceLabelNumber slots label) =
      some (roster.paidEntranceReceipt coupons label) := by
  rw [paidEntranceReceiptProgram,fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (paidEntranceKeys_mem slots label),
    paidEntranceReceiptAt,entranceOwnerAt_number]
  rfl

section Bank

variable {b : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R b colour embed} (bank : NativeBankShoreData C)

abbrev SourceReceipt (P : Presentation l r) := prodBitEncoding (localCouponBits P) (paidEntranceFieldBits P)

def bankRowsProgram : Program (ℕ × List TemplateSocket) (List (PaidEntranceTemplate P))
    (prodBitEncoding natBitEncoding Names) (Rows_entrancePaidTemplateRows P) := by
  let base := bank.paidVacuumReceipt bank.identityBankLabel
  let fallback : (LocalCoupon P × P.field.K) × PaidEntranceTemplate P :=
    (base,((base.1.1,base.1.2,[0,1],[]),base.2))
  let wrap := (singletonFramedList (paidEntranceTemplateBits P)).comp
    (projectSecond (SourceReceipt P) (paidEntranceTemplateBits P))
  exact (optionGetD (Rows_entrancePaidTemplateRows P) []).comp ((mapOptionProgram wrap fallback).comp bank.paidVacuumTemplateProgram)

private theorem bankRowsProgram_at (x : bank.Label) (names : Fin 2 → TemplateSocket) :
    (bankRowsProgram bank).run ((ActualCurrentBank.numbering bank.finiteHost x).val,List.ofFn names) =
      [(((bank.paidPacketVacuum x).placed.gadget.input,
          List.ofFn (localSocketNumber ∘ bank.paidVacuumPorts x),[0,1],List.ofFn names),
        ((bank.paidPacketVacuum x).scale : P.field.K))] := by
  simp only [bankRowsProgram,Program.comp_run,bank.paidVacuumTemplateProgram_at,mapOptionProgram_run,
    Option.map_some,optionGetD_run,Option.getD_some,projectSecond_run,singletonFramedList_run]

end Bank

/-- Emit the same literal owner and bank rows from any selected receipt. -/
def emitPaidEntranceReceipt (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q) :
    Program (PaidEntranceReceipt P × CompletedEntranceSharedPorts) (List (PaidEntranceTemplate P))
      (prodBitEncoding (Receipt P) Shared) (Rows_entrancePaidTemplateRows P) := by
  let read := projectFirst (Receipt P) Shared
  let shared := projectSecond (Receipt P) Shared
  let owner := (projectFirst (Owner P) Numbers).comp read
  let numbers := (projectSecond (Owner P) Numbers).comp read
  let coupon := (projectFirst (Coupon_entrancePaidTemplateRows P) (paidEntranceFieldBits P)).comp owner
  let scale := (projectSecond (Coupon_entrancePaidTemplateRows P) (paidEntranceFieldBits P)).comp owner
  let template := (completedEntranceTemplateProgram P).comp (coupon.fanout shared)
  let bankNames := (projectFirst (prodBitEncoding Names Names) Names).comp shared
  let leftNames := (projectSecond Names Names).comp bankNames
  let rightNames := (projectFirst Names Names).comp bankNames
  let leftNumber := (projectSecond natBitEncoding natBitEncoding).comp numbers
  let rightNumber := (projectFirst natBitEncoding natBitEncoding).comp numbers
  let left := (bankRowsProgram DL).comp (leftNumber.fanout leftNames)
  let right := (bankRowsProgram DR).comp (rightNumber.fanout rightNames)
  let banks := (appendFramedList (paidEntranceTemplateBits P)).comp (left.fanout right)
  let own := (singletonFramedList (paidEntranceTemplateBits P)).comp (template.fanout scale)
  exact (appendFramedList (paidEntranceTemplateBits P)).comp (own.fanout banks)

/-- Emitting a paid entrance receipt writes the completed template row followed by the bank rows. -/
theorem emitPaidEntranceReceipt_run (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
    (receipt : PaidEntranceReceipt P) (ports : CompletedEntranceSharedPorts) :
    (emitPaidEntranceReceipt DL DR).run (receipt,ports) =
      ((completedEntranceTemplateProgram P).run (receipt.1.1,ports),receipt.1.2) ::
        ((bankRowsProgram DL).run (receipt.2.2,ports.1.2) ++ (bankRowsProgram DR).run (receipt.2.1,ports.1.1)) := by
  simp only [emitPaidEntranceReceipt,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    singletonFramedList_run,appendFramedList_run,List.singleton_append]

section Completion

variable {state : EntranceState source one} (owner : EntranceCompletion DL DR state)

/-- Read the literal fixed owner, its exact field factor and its
two selected source indices from the same typed completion. -/
def EntranceCompletion.paidTemplateReceipt : PaidEntranceReceipt P :=
  ((owner.completedLocalCoupon,(owner.owner.scale : P.field.K)),
    ((ActualCurrentBank.numbering DR.finiteHost owner.rightLabel).val,
      (ActualCurrentBank.numbering DL.finiteHost owner.leftLabel).val))

/-- The same receipt program serves a completed original square
and a completed inserted comparison. -/
theorem EntranceCompletion.emitPaidTemplateReceipt_at (right left : Fin 2 → TemplateSocket)
    (out : List TemplateSocket) :
    let L := DL.paidPacketVacuum owner.leftLabel
    let Q := DR.paidPacketVacuum owner.rightLabel
    let ports : CompletedEntranceSharedPorts := ((List.ofFn right,List.ofFn left),out)
    (emitPaidEntranceReceipt DL DR).run (owner.paidTemplateReceipt,ports) =
      [((completedEntranceTemplateProgram P).run (owner.completedLocalCoupon,ports),(owner.owner.scale : P.field.K)),
       ((L.placed.gadget.input,List.ofFn (localSocketNumber ∘ DL.paidVacuumPorts owner.leftLabel),[0,1],List.ofFn left),
        (L.scale : P.field.K)),
       ((Q.placed.gadget.input, List.ofFn (localSocketNumber ∘ DR.paidVacuumPorts owner.rightLabel), [0, 1],
           List.ofFn right),
        (Q.scale : P.field.K))] := by
  intro L Q ports
  rw [emitPaidEntranceReceipt_run]
  change _ :: ((bankRowsProgram DL).run ((ActualCurrentBank.numbering DL.finiteHost owner.leftLabel).val,
      List.ofFn left) ++
    (bankRowsProgram DR).run ((ActualCurrentBank.numbering DR.finiteHost owner.rightLabel).val,List.ofFn right)) = _
  rw [bankRowsProgram_at,bankRowsProgram_at]
  rfl

end Completion

/-- A valid printed label emits the owner, left source and right source
in that order. An absent label emits no rows. -/
def paidEntranceTemplateRowsProgram (fallback : CompletedEntranceCoupon P) :
    Program (PrintedEntranceLabel × CompletedEntranceSharedPorts) (List (PaidEntranceTemplate P))
      (prodBitEncoding Key_entrancePaidTemplateRows Shared) (Rows_entrancePaidTemplateRows P) := by
  let receipt := (roster.paidEntranceReceiptProgram slots coupons).comp (projectFirst Key_entrancePaidTemplateRows Shared)
  let names := projectSecond Key_entrancePaidTemplateRows Shared
  let ready := mapOptionWithRetained (emitPaidEntranceReceipt DL DR) ((fallback,1),(0,0))
  let rows := mapOptionProgram (projectSecond (Receipt P) (Rows_entrancePaidTemplateRows P)) (((fallback,1),(0,0)),[])
  exact (optionGetD (Rows_entrancePaidTemplateRows P) []).comp (rows.comp (ready.comp (receipt.fanout names)))

/-- The exact owner row is emitted alongside its two actual paid bank
source rows, using one shared reservation per vacuum input. -/
theorem paidEntranceTemplateRowsProgram_at (fallback : CompletedEntranceCoupon P)
    (label : EntranceLabel count kind) (right left : Fin 2 → TemplateSocket) (out : List TemplateSocket) :
    let J := roster.entranceCompletion coupons label
    let L := DL.paidPacketVacuum J.leftLabel
    let Q := DR.paidPacketVacuum J.rightLabel
    let ports : CompletedEntranceSharedPorts := ((List.ofFn right,List.ofFn left),out)
    (roster.paidEntranceTemplateRowsProgram slots coupons fallback).run (entranceLabelNumber slots label,ports) =
      [((completedEntranceTemplateProgram P).run (J.completedLocalCoupon,ports),(J.owner.scale : P.field.K)),
       ((L.placed.gadget.input,List.ofFn (localSocketNumber ∘ DL.paidVacuumPorts J.leftLabel),[0,1],List.ofFn left),
        (L.scale : P.field.K)),
       ((Q.placed.gadget.input,List.ofFn (localSocketNumber ∘ DR.paidVacuumPorts J.rightLabel),[0,1],List.ofFn right),
        (Q.scale : P.field.K))] := by
  intro J L Q ports
  simp only [paidEntranceTemplateRowsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    paidEntranceReceiptProgram_at,mapOptionWithRetained_run,mapOptionProgram_run,Option.map_some,optionGetD_run,
    Option.getD_some,emitPaidEntranceReceipt_run]
  change _ :: ((bankRowsProgram DL).run ((ActualCurrentBank.numbering DL.finiteHost J.leftLabel).val,List.ofFn left) ++
    (bankRowsProgram DR).run ((ActualCurrentBank.numbering DR.finiteHost J.rightLabel).val,List.ofFn right)) = _
  rw [bankRowsProgram_at,bankRowsProgram_at]
  rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster
