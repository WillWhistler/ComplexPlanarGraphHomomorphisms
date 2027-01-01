module

public import SymPlGH.Problem.Entrance.EntrancePaidAtlasRoster
public import SymPlGH.Problem.Folded.FoldedInteriorVacuumRoster
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Register the born vacua of the numbered entrance comparisons

Each comparison occupies the first row of its original three-site
group. The next two rows name its left and right vacuum sources.
Their bank numerals come from the same fixed completion key used by
the marked comparison coupon.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.TwoSorted.NativeBankShoreData
open SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r}

abbrev N_entranceFoldedVacuumDirectory := natBitEncoding
abbrev Counts_entranceFoldedVacuumDirectory := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
abbrev EntranceFoldedVacuumDirectory.Bank := prodBitEncoding N_entranceFoldedVacuumDirectory N_entranceFoldedVacuumDirectory
open EntranceFoldedVacuumDirectory
abbrev Key_entranceFoldedVacuumDirectory := prodBitEncoding boolBitEncoding Bank
abbrev EntranceFoldedVacuumDirectory.Paid := listBitEncoding (paidEntranceTemplateBits P)
abbrev Pick := entranceComparisonSelectionBits
abbrev EntranceFoldedVacuumDirectory.Picks := listBitEncoding Pick
abbrev Row_entranceFoldedVacuumDirectory := foldedOwnerVacuumRowBits
abbrev Directory_entranceFoldedVacuumDirectory := listBitEncoding Row_entranceFoldedVacuumDirectory

def EntranceFoldedVacuumDirectory.vacant : FoldedOwnerVacuumRow := (none,none)

def comparisonVacuumRowProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) FoldedOwnerVacuumRow (prodBitEncoding Bank Bank) Row_entranceFoldedVacuumDirectory := by
  let input := prodBitEncoding Bank Bank
  let numbers := projectFirst Bank Bank
  let retained := (projectFirst N_entranceFoldedVacuumDirectory N_entranceFoldedVacuumDirectory).comp (projectSecond Bank Bank)
  let i := (projectSecond N_entranceFoldedVacuumDirectory N_entranceFoldedVacuumDirectory).comp (projectSecond Bank Bank)
  let product := multiplication.comp ((constant input N_entranceFoldedVacuumDirectory 3).fanout i)
  let owner := add.comp (retained.fanout product)
  let right := add.comp (owner.fanout (constant input N_entranceFoldedVacuumDirectory 2))
  let left := add.comp (owner.fanout (constant input N_entranceFoldedVacuumDirectory 1))
  let encode := optionSome Bank
  exact (encode.comp (right.fanout ((projectFirst N_entranceFoldedVacuumDirectory N_entranceFoldedVacuumDirectory).comp numbers))).fanout
    (encode.comp (left.fanout ((projectSecond N_entranceFoldedVacuumDirectory N_entranceFoldedVacuumDirectory).comp numbers)))

def comparisonVacuaAtProgram
    (lookup : Program PrintedEntranceLabel (Option (ℕ × ℕ)) Key_entranceFoldedVacuumDirectory (optionBitEncoding Bank)) :
    Program (ℕ × (ℕ × EntranceComparisonSelection)) (List FoldedOwnerVacuumRow)
      (prodBitEncoding N_entranceFoldedVacuumDirectory (prodBitEncoding N_entranceFoldedVacuumDirectory Pick)) Directory_entranceFoldedVacuumDirectory := by
  let index := projectSecond N_entranceFoldedVacuumDirectory (prodBitEncoding N_entranceFoldedVacuumDirectory Pick)
  let key := (projectFirst Key_entranceFoldedVacuumDirectory (listBitEncoding templateSocketBits)).comp ((projectSecond N_entranceFoldedVacuumDirectory Pick).comp index)
  let context := (projectFirst N_entranceFoldedVacuumDirectory (prodBitEncoding N_entranceFoldedVacuumDirectory Pick)).fanout ((projectFirst N_entranceFoldedVacuumDirectory Pick).comp index)
  let result := (mapOptionWithRetained comparisonVacuumRowProgram (0,0)).comp ((lookup.comp key).fanout context)
  let selected := ((mapOptionProgram (projectSecond Bank Row_entranceFoldedVacuumDirectory) ((0,0),vacant))).comp result
  let body := (optionGetD Row_entranceFoldedVacuumDirectory vacant).comp selected
  let sources := constant (prodBitEncoding N_entranceFoldedVacuumDirectory (prodBitEncoding N_entranceFoldedVacuumDirectory Pick)) Directory_entranceFoldedVacuumDirectory [vacant,vacant]
  exact (consFramedList Row_entranceFoldedVacuumDirectory).comp (body.fanout sources)

variable {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {count width : ℕ}
  (coupons : Fin count → FixedCoupon original kind) (slots : Slot ≃ Fin width)

local notation "Entry" => entrancePaidRosterInputBits P
local notation "Lookup" => roster.entranceLookupProgram coupons slots

/-- Extend the retained original owner rows with those of the
actual printed comparison atlas. Source rows keep their own
names and are attached to the owner row of that three-site group. -/
def entranceFoldedVacuumDirectoryProgram :
    Program (List FoldedOwnerVacuumRow × EntrancePaidRosterInput P) (List FoldedOwnerVacuumRow)
      (prodBitEncoding Directory_entranceFoldedVacuumDirectory Entry) Directory_entranceFoldedVacuumDirectory := by
  let retained := projectFirst Directory_entranceFoldedVacuumDirectory Entry
  let n := (lengthFramedList Row_entranceFoldedVacuumDirectory).comp retained
  let atlas := projectSecond Directory_entranceFoldedVacuumDirectory Entry
  let picks := (projectSecond (Paid (P := P)) Picks).comp
    ((projectSecond Counts_entranceFoldedVacuumDirectory (prodBitEncoding (Paid (P := P)) Picks)).comp atlas)
  let groups := (indexedRetainedWordRow (comparisonVacuaAtProgram Lookup)).comp (n.fanout picks)
  let rest := (flattenFramedList Row_entranceFoldedVacuumDirectory).comp groups
  exact (appendFramedList Row_entranceFoldedVacuumDirectory).comp (retained.fanout rest)

attribute [local irreducible] entranceLookupProgram

variable {V E : Type} {nv ne : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E)
  (label : E → EntranceLabel count kind)

/-- At an original comparison, the actual completed owner owns its
paid right and left vacua. The two source rows have no owner slots. -/
def entranceFoldedSiteVacua (original : V → OccupiedOwnerVacua DR.Label DL.Label) :
    EntrancePaidSite V E → OccupiedOwnerVacua DR.Label DL.Label
  | .inl v => original v
  | .inr (.inl e) =>
    let site := entrancePaidSiteNumber vertex edge
    let J := roster.entranceCompletion coupons (label e)
    (some ((site.symm (.inr (.inr (e,true)))).val,J.rightLabel),
      some ((site.symm (.inr (.inr (e,false)))).val,J.leftLabel))
  | .inr (.inr _) => (none,none)

local notation "RightNumber" => ActualCurrentBank.numbering DR.finiteHost
local notation "LeftNumber" => ActualCurrentBank.numbering DL.finiteHost
local notation "Print" => OccupiedOwnerVacua.row RightNumber LeftNumber

end SymPlGH.TwoSorted.NativeSourceOneRoster
