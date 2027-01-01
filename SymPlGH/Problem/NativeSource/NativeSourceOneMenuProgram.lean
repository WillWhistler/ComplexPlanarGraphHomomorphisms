module

public import SymPlGH.Problem.NativeSource.NativeSourceOneEntranceMenu
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Read the fixed entrance menu at printed occurrences

The fixed lookup contains only numbers. The original occurrence
and its socket addresses pass through the polynomial-time scan
unchanged. The label continues to select the paid owner, while the
lookup supplies the numbers of its two selected bank vacua.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- A fixed coupon has its original printed index. A comparison
has the ordered printed indices of its input and output incidences. -/
abbrev PrintedEntranceLabel := Bool × (ℕ × ℕ)

abbrev N_nativeSourceOneMenuProgram := natBitEncoding
abbrev NativeSourceOneMenuProgram.Vacua := prodBitEncoding N_nativeSourceOneMenuProgram N_nativeSourceOneMenuProgram
open NativeSourceOneMenuProgram
abbrev Label_nativeSourceOneMenuProgram := prodBitEncoding boolBitEncoding Vacua
abbrev NativeSourceOneMenuProgram.Choice := optionBitEncoding Vacua

variable {count width : ℕ} {Kind Slot : Type} {kind : Slot → Kind}

/-- The number of an entrance label. -/
def entranceLabelNumber (slots : Slot ≃ Fin width) :
    EntranceLabel count kind → PrintedEntranceLabel
  | .inl c => (false,(c.val,0))
  | .inr ij => (true,((slots ij.val.1).val,(slots ij.val.2).val))

/-- The numbering of entrance labels is injective. -/
theorem entranceLabelNumber_injective (slots : Slot ≃ Fin width) :
    Function.Injective (entranceLabelNumber (count := count) (kind := kind) slots) := by
  rintro (i | i) (j | j) read
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun x : PrintedEntranceLabel => x.2.1) read))
  · exact (Bool.false_ne_true (congrArg Prod.fst read)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst read).symm).elim
  · have first := slots.injective (Fin.ext (congrArg (fun x : PrintedEntranceLabel => x.2.1) read))
    have last := slots.injective (Fin.ext (congrArg (fun x : PrintedEntranceLabel => x.2.2) read))
    exact congrArg Sum.inr (Subtype.ext (Prod.ext first last))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {T : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source}

variable (roster : NativeSourceOneRoster DL DR one original kind)
  (coupons : Fin count → FixedCoupon original kind) (slots : Slot ≃ Fin width)

/-- Numerals in the same finite shore banks as the paid owner. -/
def entranceVacuumNumbers (label : EntranceLabel count kind) : ℕ × ℕ :=
  let C := roster.entranceCompletion coupons label
  ((ActualCurrentBank.numbering DR.finiteHost C.rightLabel).val,
    (ActualCurrentBank.numbering DL.finiteHost C.leftLabel).val)

/-- Resolve the fixed numerical label to the actual paid owner
and its two bank entries. The type keeps its exact bent state. -/
def entranceOwnerAt (key : PrintedEntranceLabel) :
    Option (Σ label : EntranceLabel count kind,
      EntranceCompletion DL DR (roster.entranceState coupons label)) :=
  (Function.partialInv (entranceLabelNumber slots) key).map fun label =>
    ⟨label,roster.entranceCompletion coupons label⟩

/-- The entrance owner at the number of a label is that label with its completion. -/
@[simp] theorem entranceOwnerAt_number (label : EntranceLabel count kind) :
    roster.entranceOwnerAt coupons slots (entranceLabelNumber slots label) =
      some ⟨label,roster.entranceCompletion coupons label⟩ := by
  rw [entranceOwnerAt,Function.partialInv_left (entranceLabelNumber_injective slots)]
  rfl

def entranceLabelKeys : List PrintedEntranceLabel := by
  classical
  exact (Finset.univ : Finset (EntranceLabel count kind)).toList.map (entranceLabelNumber slots)

/-- Fix the table at the chosen palette. The machine only reads
the resulting list of encoded numeric values. -/
def entranceLookupProgram : Program PrintedEntranceLabel (Option (ℕ × ℕ)) Label_nativeSourceOneMenuProgram Choice :=
  fixedFiniteValueTableProgram Label_nativeSourceOneMenuProgram Choice (entranceLabelKeys (count := count) (kind := kind) slots)
    (fun key => (Function.partialInv (entranceLabelNumber slots) key).map
      (roster.entranceVacuumNumbers coupons)) none

/-- A row keeps the original marked graph, its local physical
port numbers and its logical placement addresses. -/
abbrev PrintedEntranceOccurrence (P : Presentation l r) :=
  PrintedEntranceLabel × TemplateOccurrence P

/-- The printed form of an entrance occurrence. -/
def EntranceOccurrence.print (o : roster.EntranceOccurrence coupons) : PrintedEntranceOccurrence P :=
  (entranceLabelNumber slots o.label,o.placement)

end SymPlGH.TwoSorted.NativeSourceOneRoster
