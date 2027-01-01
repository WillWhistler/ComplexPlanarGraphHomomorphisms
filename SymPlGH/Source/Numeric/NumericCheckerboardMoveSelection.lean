module

public import SymPlGH.Source.Numeric.NumericCheckerboardMoveCheck
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# A costed checkerboard move selector on the numbered map

The roster tests degree-two, bigon, then leaf addresses, in dart
order within each group. Every resulting address is an original
dart of the input rotation table.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NumericCheckerboardMoveSelection.N := natBitEncoding
open NumericCheckerboardMoveSelection
abbrev NumericCheckerboardMoveSelection.B := boolBitEncoding
abbrev NumericCheckerboardMoveSelection.Row := listBitEncoding N
abbrev NumericCheckerboardMoveSelection.Kind := finBitEncoding 3
abbrev NumericCheckerboardMoveSelection.Address := numericCheckerboardMoveAddressBits
abbrev NumericCheckerboardMoveSelection.Addresses := listBitEncoding Address
abbrev NumericCheckerboardMoveSelection.Choice := optionBitEncoding Address
abbrev NumericCheckerboardMoveSelection.Tables := numericCheckerboardMoveTablesBits
abbrev NumericCheckerboardMoveSelection.Context := prodBitEncoding Tables N

/-- The bit encoding of move-selection inputs: a numeric map and a number. -/
abbrev numericCheckerboardMoveInputBits := prodBitEncoding numericCheckerboardMapBits N

def NumericCheckerboardMoveSelection.dartRow (rotation : List ℕ) : List ℕ :=
  List.ofFn (fun d : Fin rotation.length => d.val)

def addressesOf (rotation : List ℕ) (kind : Fin 3) : List NumericCheckerboardMoveAddress :=
  (dartRow rotation).map fun d => (kind,d)

/-- The three groups enumerate the physical indices of the rotation row. -/
def numericCheckerboardMoveAddresses (rotation : List ℕ) : List NumericCheckerboardMoveAddress :=
  addressesOf rotation 0 ++ (addressesOf rotation 1 ++ addressesOf rotation 2)

/-- Each tag is checked at every real dart and at no other index. -/
theorem mem_numericCheckerboardMoveAddresses (rotation : List ℕ) (kind : Fin 3) (dart : ℕ) :
    (kind,dart) ∈ numericCheckerboardMoveAddresses rotation ↔ dart < rotation.length := by
  have positions : dart ∈ dartRow rotation ↔ dart < rotation.length := by
    simp only [dartRow,List.mem_ofFn]
    exact ⟨fun ⟨i,same⟩ => same ▸ i.isLt,fun bound => ⟨⟨dart,bound⟩,rfl⟩⟩
  fin_cases kind <;> simp [numericCheckerboardMoveAddresses,addressesOf,List.mem_map,positions]

noncomputable def dartRowProgram : Program (List ℕ) (List ℕ) Row Row :=
  (mapFramedList (projectFirst N N)).comp (enumerateFramedList N)

private theorem dartRowProgram_run (rotation : List ℕ) :
    dartRowProgram.run rotation = dartRow rotation := by
  simp only [dartRowProgram,Program.comp_run,mapFramedList_run,enumerateFramedList_run,
    dartRow,List.mapIdx_eq_ofFn,List.map_ofFn]
  rfl

noncomputable def taggedDarts (kind : Fin 3) :
    Program (List ℕ) (List NumericCheckerboardMoveAddress) Row Addresses :=
  (mapFramedList ((constant N Kind kind).fanout (Program.identity N))).comp dartRowProgram

private theorem taggedDarts_run (kind : Fin 3) (rotation : List ℕ) :
    (taggedDarts kind).run rotation = addressesOf rotation kind := by
  simp only [taggedDarts,Program.comp_run,mapFramedList_run,dartRowProgram_run,
    addressesOf]
  rfl

/-- Enumerate and tag the original input frames, with a fixed
three-element move catalogue. -/
noncomputable def numericCheckerboardMoveAddressesProgram :
    Program (List ℕ) (List NumericCheckerboardMoveAddress) Row Addresses := by
  let tail := (appendFramedList Address).comp ((taggedDarts 1).fanout (taggedDarts 2))
  exact (appendFramedList Address).comp ((taggedDarts 0).fanout tail)

/-- Running `numericCheckerboardMoveAddressesProgram` on `rotation` returns
    `numericCheckerboardMoveAddresses rotation`. -/
@[simp] theorem numericCheckerboardMoveAddressesProgram_run (rotation : List ℕ) :
    numericCheckerboardMoveAddressesProgram.run rotation = numericCheckerboardMoveAddresses rotation := by
  simp only [numericCheckerboardMoveAddressesProgram,Program.comp_run,
    Program.fanout_run,appendFramedList_run,taggedDarts_run,numericCheckerboardMoveAddresses]

abbrev NumericCheckerboardMoveSelection.Prepared := NumericCheckerboardMoveTables × ℕ
abbrev NumericCheckerboardMoveSelection.AddressInput := Prepared × NumericCheckerboardMoveAddress
abbrev AddressInputBits := prodBitEncoding Context Address

noncomputable def checkAddress :
    Program AddressInput Bool AddressInputBits B := by
  let context := projectFirst Context Address
  let address := projectSecond Context Address
  let tables := (projectFirst Tables N).comp context
  let root := (projectSecond Tables N).comp context
  exact numericCheckerboardMoveCheckProgram.comp (tables.fanout (root.fanout address))

private theorem checkAddress_run (context : Prepared) (address : NumericCheckerboardMoveAddress) :
    checkAddress.run (context,address) =
      numericCheckerboardMoveCheck context.1 context.2 address := by
  simp only [checkAddress,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    numericCheckerboardMoveCheckProgram_run]

noncomputable def selectAddress :
    Program (Prepared × List NumericCheckerboardMoveAddress) (Option NumericCheckerboardMoveAddress)
      (prodBitEncoding Context Addresses) Choice := by
  let addresses := projectSecond Context Addresses
  let checks := retainedWordRow checkAddress
  let key := constant (prodBitEncoding Context Addresses) B true
  exact (firstOptionalValueForKey B Address).comp (key.fanout (checks.fanout addresses))

private theorem selectAddress_run (context : Prepared) (addresses : List NumericCheckerboardMoveAddress) :
    selectAddress.run (context,addresses) =
      addresses.find? (numericCheckerboardMoveCheck context.1 context.2) := by
  simp only [selectAddress,Program.comp_run,Program.fanout_run,projectSecond_run,
    retainedWordRow_run,constant_run,firstOptionalValueForKey_run,checkAddress_run,
    List.find?_eq_getElem?_findIdx,List.idxOf,List.findIdx_map,Function.comp_def,beq_true]

/-- Read the original map and root, prepare the finite orbit rows,
and return the first actual move address if one exists. -/
noncomputable def numericCheckerboardMoveSelectorProgram :
    Program (NumericCheckerboardMap × ℕ) (Option NumericCheckerboardMoveAddress)
      numericCheckerboardMoveInputBits Choice := by
  let map := projectFirst numericCheckerboardMapBits N
  let root := projectSecond numericCheckerboardMapBits N
  let rotation := (projectFirst Row Row).comp map
  let prepare := (numericCheckerboardMoveTablesProgram.comp map).fanout root
  let candidates := numericCheckerboardMoveAddressesProgram.comp rotation
  exact selectAddress.comp (prepare.fanout candidates)

/-- The move selector returns the first address passing the move check. -/
@[simp] theorem numericCheckerboardMoveSelectorProgram_run (map : NumericCheckerboardMap) (root : ℕ) :
    numericCheckerboardMoveSelectorProgram.run (map,root) =
      (numericCheckerboardMoveAddresses map.1).find?
        (numericCheckerboardMoveCheck (numericCheckerboardMoveTablesProgram.run map) root) := by
  simp only [numericCheckerboardMoveSelectorProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,selectAddress_run,numericCheckerboardMoveAddressesProgram_run]

/-- Failure is exactly the absence of a true test over the
displayed moves and all original dart positions. -/
theorem numericCheckerboardMoveSelectorProgram_none_iff (map : NumericCheckerboardMap) (root : ℕ) :
    numericCheckerboardMoveSelectorProgram.run (map,root) = none ↔
      ∀ (kind : Fin 3) (dart : ℕ), dart < map.1.length →
        numericCheckerboardMoveCheck (numericCheckerboardMoveTablesProgram.run map) root (kind,dart) = false := by
  rw [numericCheckerboardMoveSelectorProgram_run,List.find?_eq_none]
  constructor
  · intro absent kind dart bound
    exact Bool.eq_false_iff.mpr (absent _ ((mem_numericCheckerboardMoveAddresses _ _ _).mpr bound))
  · rintro absent ⟨kind,dart⟩ listed
    exact Bool.eq_false_iff.mp (absent kind dart ((mem_numericCheckerboardMoveAddresses _ _ _).mp listed))

/-- A returned address points to an original dart and passes its
selected move check. -/
theorem numericCheckerboardMoveSelectorProgram_some (map : NumericCheckerboardMap) (root : ℕ)
    {kind : Fin 3} {dart : ℕ} (selected : numericCheckerboardMoveSelectorProgram.run (map,root) = some (kind,dart)) :
    dart < map.1.length ∧
      numericCheckerboardMoveCheck (numericCheckerboardMoveTablesProgram.run map) root (kind,dart) = true := by
  rw [numericCheckerboardMoveSelectorProgram_run] at selected
  exact ⟨(mem_numericCheckerboardMoveAddresses _ _ _).mp (List.mem_of_find?_eq_some selected),
    List.find?_some selected⟩

end SymPlGH.Source
