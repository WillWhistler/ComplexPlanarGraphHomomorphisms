module

public import SymPlGH.Problem.BlackFace.BlackFaceNumberedCollarProgram
public import SymPlGH.Problem.BlackFace.BlackFaceHubTable
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Printing the numbered hub of a selected face

After the marker fold, the program updates the complete rotation row
using the original count and the tour length. Pairings are passed
through unchanged. These are the literal rows of the planar hub.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured

abbrev N_blackFaceHubProgram := natBitEncoding
abbrev Row_blackFaceHubProgram := listBitEncoding N_blackFaceHubProgram
abbrev Tables_blackFaceHubProgram := prodBitEncoding Row_blackFaceHubProgram Row_blackFaceHubProgram
abbrev Pair_blackFaceHubProgram := prodBitEncoding N_blackFaceHubProgram N_blackFaceHubProgram
abbrev BlackFaceHubProgram.Entry := prodBitEncoding Pair_blackFaceHubProgram Pair_blackFaceHubProgram
open BlackFaceHubProgram

def faceHubRotationEntry : Program ((ℕ × ℕ) × (ℕ × ℕ)) ℕ Entry N_blackFaceHubProgram := by
  let sizes := projectFirst Pair_blackFaceHubProgram Pair_blackFaceHubProgram
  let original := (projectFirst N_blackFaceHubProgram N_blackFaceHubProgram).comp sizes
  let width := (projectSecond N_blackFaceHubProgram N_blackFaceHubProgram).comp sizes
  let indexed := projectSecond Pair_blackFaceHubProgram Pair_blackFaceHubProgram
  let dart := (projectFirst N_blackFaceHubProgram N_blackFaceHubProgram).comp indexed
  let current := (projectSecond N_blackFaceHubProgram N_blackFaceHubProgram).comp indexed
  let before := lessThan.comp (dart.fanout original)
  let offset := subtract.comp (dart.fanout original)
  let division := naturalDivMod.comp (offset.fanout (constant Entry N_blackFaceHubProgram 2))
  let occurrence := (projectFirst N_blackFaceHubProgram N_blackFaceHubProgram).comp division
  let remainder := (projectSecond N_blackFaceHubProgram N_blackFaceHubProgram).comp division
  let ones := constant Entry N_blackFaceHubProgram 1
  let tip := equal.comp (remainder.fanout ones)
  let initial := equal.comp (occurrence.fanout (constant Entry N_blackFaceHubProgram 0))
  let previous := (selectByBool N_blackFaceHubProgram).comp (initial.fanout
    ((subtract.comp (width.fanout ones)).fanout (subtract.comp (occurrence.fanout ones))))
  let shifted := successor.comp (add.comp (previous.fanout previous))
  let target := add.comp (original.fanout shifted)
  let after := (selectByBool N_blackFaceHubProgram).comp (tip.fanout (target.fanout current))
  exact (selectByBool N_blackFaceHubProgram).comp (before.fanout (current.fanout after))

private theorem faceHubRotationEntry_run (original width dart current : ℕ) :
    faceHubRotationEntry.run ((original,width),(dart,current)) =
      faceHubRotationValue original width dart current := by
  simp only [faceHubRotationEntry,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    subtract_run,constant_run,lessThan_run,naturalDivMod_run,equal_run,successor_run,add_run,
    selectByBool_run,decide_eq_true_eq,faceHubRotationValue]

def faceHubRotationRowProgram : Program ((ℕ × ℕ) × List ℕ) (List ℕ) (prodBitEncoding Pair_blackFaceHubProgram Row_blackFaceHubProgram) Row_blackFaceHubProgram :=
  indexedRetainedWordRow faceHubRotationEntry

private theorem faceHubRotationRowProgram_run (original width : ℕ) (rotation : List ℕ) :
    faceHubRotationRowProgram.run ((original,width),rotation) =
      rotation.mapIdx (faceHubRotationValue original width) := by
  simp only [faceHubRotationRowProgram,indexedRetainedWordRow_run,faceHubRotationEntry_run]

/-- Print the two hub tables from a pointed original map. -/
def selectedFaceHubProgram : Program NumberedFace (List ℕ × List ℕ) numberedFaceBitEncoding Tables_blackFaceHubProgram := by
  let base := (projectFirst Row_blackFaceHubProgram Row_blackFaceHubProgram).comp (projectFirst Tables_blackFaceHubProgram N_blackFaceHubProgram)
  let original := (lengthFramedList N_blackFaceHubProgram).comp base
  let width := (lengthFramedList N_blackFaceHubProgram).comp selectedFaceDartTourProgram
  let pre := (projectFirst Row_blackFaceHubProgram Row_blackFaceHubProgram).comp selectedFaceCollarProgram
  let post := faceHubRotationRowProgram.comp ((original.fanout width).fanout pre)
  exact post.fanout ((projectSecond Row_blackFaceHubProgram Row_blackFaceHubProgram).comp selectedFaceCollarProgram)

private theorem selectedFaceHubProgram_run (source : NumberedFace) :
    let collar := selectedFaceCollarProgram.run source
    selectedFaceHubProgram.run source =
      (collar.1.mapIdx (faceHubRotationValue source.1.1.length (selectedFaceDartTourProgram.run source).length),collar.2) := by
  simp only [selectedFaceHubProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lengthFramedList_run,faceHubRotationRowProgram_run]

/-- The program prints the exact map from the ordered insertion-site
proof, with the same underlying occurrence-indexed collar. -/
theorem selectedFaceHubProgram_exact (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount) :
    ∃ collar : SelectedFaceCollar code plane start,
      ∃ hub : SelectedFaceCollar.OrderedHub collar,
        selectedFaceHubProgram.run (numberedFace code start) = markerMapNumericTables hub.map := by
  obtain ⟨collar,read⟩ := selectedFaceCollarProgram_exact code plane start
  obtain ⟨rotation,planar,reverse,untouched⟩ := collar.exists_reverseHub
  obtain ⟨hub,same⟩ := collar.exists_orderedHub_of_rotation rotation planar reverse untouched
  refine ⟨collar,hub,?_⟩
  have size : (numberedFace code start).1.1.length = code.dartCount := List.length_ofFn
  rw [selectedFaceHubProgram_run,size,selectedFaceDartTourProgram_exact code plane start,List.length_map,read]
  have map : hub.map = collar.withRotation rotation := congrArg collar.withRotation same
  rw [map]
  exact Prod.ext (collar.faceHubRotationRow_exact rotation reverse untouched) rfl

end SymPlGH.Record
