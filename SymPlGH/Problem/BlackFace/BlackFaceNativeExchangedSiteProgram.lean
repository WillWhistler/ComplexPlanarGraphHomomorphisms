module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSitePlans
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import Mathlib.GroupTheory.Perm.List

/-!
# Read exchanged site addresses from the printed socket rows

Visit the original arms in reverse order and follow each by the
preceding leaf. A leaf retains its two addresses in their original
listed order. Both operations are on framed lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source SymPlGH.TwoSorted

abbrev N_blackFaceNativeExchangedSiteProgram := natBitEncoding
abbrev B_blackFaceNativeExchangedSiteProgram := boolBitEncoding
abbrev BlackFaceNativeExchangedSiteProgram.Address := checkerboardSocketAddressBits
open BlackFaceNativeExchangedSiteProgram
abbrev BlackFaceNativeExchangedSiteProgram.Addresses := listBitEncoding Address
abbrev BlackFaceNativeExchangedSiteProgram.Control := checkerboardSiteSocketControlBits
abbrev SocketFlag := ExteriorSiteFlag × List CheckerboardSocketAddress
abbrev Flag_blackFaceNativeExchangedSiteProgram := prodBitEncoding exteriorSiteFlagBits Addresses
abbrev BlackFaceNativeExchangedSiteProgram.Flags := listBitEncoding Flag_blackFaceNativeExchangedSiteProgram
abbrev Pair_blackFaceNativeExchangedSiteProgram := prodBitEncoding Flag_blackFaceNativeExchangedSiteProgram Flag_blackFaceNativeExchangedSiteProgram

/-- Each retained arm is followed by the previous flag in the
original cyclic row. Consecutive reversed flags are paired before
filtering, so the leaf between two arms remains available. -/
def checkerboardExchangedSiteAddresses (raw : CheckerboardSiteSocketControl) :
    List CheckerboardSocketAddress :=
  let flags := raw.1.reverse
  ((flags.zip (flags.rotate 1)).filter (fun row => !row.1.1.2.1)).flatMap
    (fun row => row.1.2 ++ row.2.2)

def BlackFaceNativeExchangedSiteProgram.advance : Program (List SocketFlag) (List SocketFlag) Flags Flags :=
  let first := (takeFramedList Flag_blackFaceNativeExchangedSiteProgram).comp ((constant Flags N_blackFaceNativeExchangedSiteProgram 1).fanout (Program.identity Flags))
  (appendFramedList Flag_blackFaceNativeExchangedSiteProgram).comp ((dropFirstFramedList Flag_blackFaceNativeExchangedSiteProgram).fanout first)

private theorem advance_run (flags : List SocketFlag) : advance.run flags = flags.rotate 1 := by
  simp only [advance,Program.comp_run,Program.fanout_run,appendFramedList_run,dropFirstFramedList_run,
    takeFramedList_run,constant_run,Program.identity_run]
  cases flags <;> simp

def reversedPairs : Program (List SocketFlag) (List (SocketFlag × SocketFlag)) Flags
    (listBitEncoding Pair_blackFaceNativeExchangedSiteProgram) :=
  let reverse := reverseFramedList Flag_blackFaceNativeExchangedSiteProgram
  ((zipFramedListsWithDefault Flag_blackFaceNativeExchangedSiteProgram Flag_blackFaceNativeExchangedSiteProgram ((0,false,0),[])).comp
    ((Program.identity Flags).fanout advance)).comp reverse

private theorem reversedPairs_run (flags : List SocketFlag) :
    reversedPairs.run flags = flags.reverse.zip (flags.reverse.rotate 1) := by
  simp only [reversedPairs,Program.comp_run,Program.fanout_run,Program.identity_run,reverseFramedList_run,advance_run]
  exact zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (List.length_rotate ..).symm

def armPair : Program (SocketFlag × SocketFlag) Bool Pair_blackFaceNativeExchangedSiteProgram B_blackFaceNativeExchangedSiteProgram :=
  let flag := (projectFirst exteriorSiteFlagBits Addresses).comp (projectFirst Flag_blackFaceNativeExchangedSiteProgram Flag_blackFaceNativeExchangedSiteProgram)
  let role := (projectFirst B_blackFaceNativeExchangedSiteProgram N_blackFaceNativeExchangedSiteProgram).comp ((projectSecond N_blackFaceNativeExchangedSiteProgram (prodBitEncoding B_blackFaceNativeExchangedSiteProgram N_blackFaceNativeExchangedSiteProgram)).comp flag)
  (ofFiniteDomain B_blackFaceNativeExchangedSiteProgram B_blackFaceNativeExchangedSiteProgram Bool.not).comp role

private theorem armPair_run (row : SocketFlag × SocketFlag) :
    armPair.run row = !row.1.1.2.1 := by
  simp [armPair]

def pairAddresses : Program (SocketFlag × SocketFlag) (List CheckerboardSocketAddress) Pair_blackFaceNativeExchangedSiteProgram Addresses :=
  let sockets := projectSecond exteriorSiteFlagBits Addresses
  (appendFramedList Address).comp
    ((sockets.comp (projectFirst Flag_blackFaceNativeExchangedSiteProgram Flag_blackFaceNativeExchangedSiteProgram)).fanout (sockets.comp (projectSecond Flag_blackFaceNativeExchangedSiteProgram Flag_blackFaceNativeExchangedSiteProgram)))

private theorem pairAddresses_run (row : SocketFlag × SocketFlag) :
    pairAddresses.run row = row.1.2 ++ row.2.2 := by
  simp [pairAddresses]

/-- Read the exchanged address word without choosing a geometric
anchor or testing membership in any algebraic palette. -/
def checkerboardExchangedSiteAddressesProgram : Program CheckerboardSiteSocketControl
    (List CheckerboardSocketAddress) Control Addresses :=
  (flattenFramedList Address).comp ((mapFramedList pairAddresses).comp
    ((filterFramedList armPair).comp (reversedPairs.comp (projectFirst Flags (listBitEncoding N_blackFaceNativeExchangedSiteProgram)))))

/-- The exchanged site addresses program computes the exchanged site addresses of the control. -/
theorem checkerboardExchangedSiteAddressesProgram_run (raw : CheckerboardSiteSocketControl) :
    checkerboardExchangedSiteAddressesProgram.run raw = checkerboardExchangedSiteAddresses raw := by
  simp only [checkerboardExchangedSiteAddressesProgram,checkerboardExchangedSiteAddresses,Program.comp_run,
    projectFirst_run,reversedPairs_run,filterFramedList_run,mapFramedList_run,flattenFramedList_run,
    funext armPair_run,funext pairAddresses_run,List.flatMap_def]

private theorem zip_advance_eq {A : Type} [DecidableEq A] (word : List A) (distinct : word.Nodup) :
    word.zip (word.rotate 1) = word.map (fun a => (a,word.formPerm a)) := by
  apply List.ext_getElem
  · simp
  · intro i pairBound mapBound
    have bound : i < word.length := by simpa using mapBound
    rw [List.getElem_zip,List.getElem_map,List.getElem_rotate]
    exact congrArg (fun successor => (word[i],successor))
      (List.formPerm_apply_getElem word distinct i bound).symm

open scoped Classical in
/-- The numeric successor of each printed arm is its predecessor
in the original cyclic row, including the wrap at the old cut. -/
theorem checkerboardExchangedSiteAddresses_control
    (negative : List ℕ) (site : CheckerboardSiteControl) (distinct : site.1.Nodup) :
    checkerboardExchangedSiteAddresses (checkerboardSiteSocketControl negative site) =
      (checkerboardArmWord site.1).reverse.flatMap (fun flag =>
        checkerboardSiteFlagSockets negative flag ++
          checkerboardSiteFlagSockets negative (site.1.formPerm.symm flag)) := by
  let decorate := fun flag => (flag,checkerboardSiteFlagSockets negative flag)
  unfold checkerboardExchangedSiteAddresses checkerboardSiteSocketControl checkerboardArmWord
  change (((site.1.map decorate).reverse.zip ((site.1.map decorate).reverse.rotate 1)).filter _).flatMap _ = _
  rw [← List.map_reverse,← List.map_rotate,List.zip_map,zip_advance_eq _ (List.nodup_reverse.mpr distinct)]
  rw [List.map_map,List.filter_map,List.flatMap_map,List.filter_reverse]
  simp only [Function.comp_def,Prod.map_apply,List.formPerm_reverse,decorate]
  rfl

end SymPlGH.Record
