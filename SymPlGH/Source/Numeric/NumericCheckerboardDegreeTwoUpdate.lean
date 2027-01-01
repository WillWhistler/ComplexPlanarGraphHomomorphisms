module

public import SymPlGH.Source.Numeric.NumericCheckerboardMoveTables
public import SymPlGH.Source.Numeric.NumericDartCrosswalk
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Numbered rotation and pairing update at a degree-two vertex

Deleting the two displayed edges removes the two vertex darts and
their mates. The predecessor of each removed mate is connected to
the old successor of the other mate. All other rotation targets and
all surviving mates retain their original addresses until reindexing.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NumericCheckerboardDegreeTwoUpdate.NatWord := natBitEncoding
open NumericCheckerboardDegreeTwoUpdate
abbrev NumericCheckerboardDegreeTwoUpdate.Row := listBitEncoding NatWord
abbrev NumericCheckerboardDegreeTwoUpdate.Pair := prodBitEncoding NatWord NatWord
abbrev NumericCheckerboardDegreeTwoUpdate.Map := numericCheckerboardMapBits

abbrev NumericCheckerboardDegreeTwoUpdate.atDart (row : List ℕ) (dart : ℕ) := row[dart]?.getD 0

/-- The two central darts followed by their mates, in the same order. -/
def numericDegreeTwoErased (map : NumericCheckerboardMap) (dart : ℕ) : List ℕ :=
  [dart,atDart map.1 dart,atDart map.2 dart,atDart map.2 (atDart map.1 dart)]

/-- Across the splice, an incoming corner of either removed mate
continues along the other star. The same rule moves a retired root. -/
def numericDegreeTwoTarget (rotation : List ℕ) (left right target : ℕ) : ℕ :=
  if target = left then atDart rotation right
  else if target = right then atDart rotation left else target

/-- The new dense map, with the original dart at each dense position
and the dense index of the new root. -/
abbrev NumericDegreeTwoUpdate := List ℕ × (NumericCheckerboardMap × ℕ)

/-- The bit encoding of numeric degree-two updates. -/
abbrev numericDegreeTwoUpdateBits : BitEncoding NumericDegreeTwoUpdate :=
  prodBitEncoding Row (prodBitEncoding Map NatWord)

/-- The bit encoding of degree-two update inputs: a map and a dart pair. -/
abbrev numericDegreeTwoUpdateInputBits := prodBitEncoding Map Pair

/-- Compute the splice in the original names and then rank all targets
in the survivor crosswalk. The input indices are the selected dart
and the protected root, in that order. -/
def numericDegreeTwoUpdate (map : NumericCheckerboardMap) (dart root : ℕ) :
    NumericDegreeTwoUpdate :=
  let left := atDart map.2 dart
  let right := atDart map.2 (atDart map.1 dart)
  let splice := numericDegreeTwoTarget map.1 left right
  let origins := dartCrosswalk map.1.length (numericDegreeTwoErased map dart)
  (origins,((origins.map (fun x => origins.idxOf (splice (atDart map.1 x))),
    origins.map (fun x => origins.idxOf (atDart map.2 x))),origins.idxOf (splice root)))

abbrev AtMap := prodBitEncoding Map NatWord

noncomputable def NumericCheckerboardDegreeTwoUpdate.endpointsProgram :
    Program (NumericCheckerboardMap × ℕ) (ℕ × ℕ) AtMap Pair := by
  let map := projectFirst Map NatWord
  let rotation := (projectFirst Row Row).comp map
  let pairing := (projectSecond Row Row).comp map
  let dart := projectSecond Map NatWord
  let next := (selectFramedListGetD NatWord 0).comp (dart.fanout rotation)
  exact ((selectFramedListGetD NatWord 0).comp (dart.fanout pairing)).fanout
    ((selectFramedListGetD NatWord 0).comp (next.fanout pairing))

private theorem endpointsProgram_run (map : NumericCheckerboardMap) (dart : ℕ) :
    endpointsProgram.run (map,dart) = (atDart map.2 dart,atDart map.2 (atDart map.1 dart)) := by
  simp [endpointsProgram]

/-- Write the displayed centre darts and their mates before reindexing. -/
noncomputable def numericDegreeTwoErasedProgram :
    Program (NumericCheckerboardMap × ℕ) (List ℕ) AtMap Row := by
  let map := projectFirst Map NatWord
  let dart := projectSecond Map NatWord
  let rotation := (projectFirst Row Row).comp map
  let next := (selectFramedListGetD NatWord 0).comp (dart.fanout rotation)
  let left := (projectFirst NatWord NatWord).comp endpointsProgram
  let right := (projectSecond NatWord NatWord).comp endpointsProgram
  let last := (singletonFramedList NatWord).comp right
  let mates := (consFramedList NatWord).comp (left.fanout last)
  let tail := (consFramedList NatWord).comp (next.fanout mates)
  exact (consFramedList NatWord).comp (dart.fanout tail)

/-- Running `numericDegreeTwoErasedProgram` on `(map,dart)` returns `numericDegreeTwoErased map
    dart`. -/
@[simp] theorem numericDegreeTwoErasedProgram_run (map : NumericCheckerboardMap) (dart : ℕ) :
    numericDegreeTwoErasedProgram.run (map,dart) = numericDegreeTwoErased map dart := by
  simp [numericDegreeTwoErasedProgram,endpointsProgram_run,numericDegreeTwoErased]

abbrev SpliceData := List ℕ × (ℕ × ℕ)
abbrev SpliceBits := prodBitEncoding Row Pair
abbrev SpliceInputBits := prodBitEncoding SpliceBits NatWord

noncomputable def spliceTargetProgram :
    Program (SpliceData × ℕ) ℕ SpliceInputBits NatWord := by
  let data := projectFirst SpliceBits NatWord
  let target := projectSecond SpliceBits NatWord
  let rotation := (projectFirst Row Pair).comp data
  let ends := (projectSecond Row Pair).comp data
  let left := (projectFirst NatWord NatWord).comp ends
  let right := (projectSecond NatWord NatWord).comp ends
  let atLeft := equal.comp (target.fanout left)
  let atRight := equal.comp (target.fanout right)
  let fromLeft := (selectFramedListGetD NatWord 0).comp (left.fanout rotation)
  let fromRight := (selectFramedListGetD NatWord 0).comp (right.fanout rotation)
  let changedRight := (selectByBool NatWord).comp (atRight.fanout (fromLeft.fanout target))
  exact (selectByBool NatWord).comp (atLeft.fanout (fromRight.fanout changedRight))

private theorem spliceTargetProgram_run (rotation : List ℕ) (left right target : ℕ) :
    spliceTargetProgram.run ((rotation,(left,right)),target) =
      numericDegreeTwoTarget rotation left right target := by
  simp [spliceTargetProgram,numericDegreeTwoTarget]

abbrev CutTables := (NumericCheckerboardMap × ((ℕ × ℕ) × ℕ)) × List ℕ
abbrev RootedEnds := prodBitEncoding Pair NatWord
abbrev NumericCheckerboardDegreeTwoUpdate.Before := prodBitEncoding Map RootedEnds
abbrev CutTablesBits := prodBitEncoding Before Row

noncomputable def finishDegreeTwoUpdate :
    Program CutTables NumericDegreeTwoUpdate CutTablesBits numericDegreeTwoUpdateBits := by
  let before := projectFirst Before Row
  let origins := projectSecond Before Row
  let map := (projectFirst Map RootedEnds).comp before
  let rooted := (projectSecond Map RootedEnds).comp before
  let ends := (projectFirst Pair NatWord).comp rooted
  let root := (projectSecond Pair NatWord).comp rooted
  let rotation := (projectFirst Row Row).comp map
  let pairing := (projectSecond Row Row).comp map
  let data := rotation.fanout ends
  let rotationTargets := gatherDartRowProgram.comp (rotation.fanout origins)
  let spliced := (retainedWordRow spliceTargetProgram).comp (data.fanout rotationTargets)
  let pairTargets := gatherDartRowProgram.comp (pairing.fanout origins)
  let newRotation := rankDartRowProgram.comp (origins.fanout spliced)
  let newPairing := rankDartRowProgram.comp (origins.fanout pairTargets)
  let rootOrigin := spliceTargetProgram.comp (data.fanout root)
  let newRoot := (firstIndexFramedList NatWord).comp (rootOrigin.fanout origins)
  exact origins.fanout ((newRotation.fanout newPairing).fanout newRoot)

private theorem finishDegreeTwoUpdate_run (map : NumericCheckerboardMap) (left right root : ℕ)
    (origins : List ℕ) :
    finishDegreeTwoUpdate.run ((map,((left,right),root)),origins) =
      (origins,((origins.map (fun x => origins.idxOf (numericDegreeTwoTarget map.1 left right (atDart map.1 x))),
        origins.map (fun x => origins.idxOf (atDart map.2 x))),
        origins.idxOf (numericDegreeTwoTarget map.1 left right root))) := by
  simp [finishDegreeTwoUpdate,spliceTargetProgram_run,List.map_map,Function.comp_def]

/-- Read one chosen degree-two move from the original tables, and
print its reindexed tables and reversible dart crosswalk. -/
noncomputable def numericDegreeTwoUpdateProgram :
    Program (NumericCheckerboardMap × (ℕ × ℕ)) NumericDegreeTwoUpdate
      numericDegreeTwoUpdateInputBits numericDegreeTwoUpdateBits := by
  let map := projectFirst Map Pair
  let request := projectSecond Map Pair
  let dart := (projectFirst NatWord NatWord).comp request
  let root := (projectSecond NatWord NatWord).comp request
  let site := map.fanout dart
  let rotation := (projectFirst Row Row).comp map
  let erased := numericDegreeTwoErasedProgram.comp site
  let origins := dartCrosswalkProgram.comp (rotation.fanout erased)
  let ends := endpointsProgram.comp site
  exact finishDegreeTwoUpdate.comp ((map.fanout (ends.fanout root)).fanout origins)

/-- The degree-two update program contracts the degree-two vertex at the dart in the numeric map. -/
@[simp] theorem numericDegreeTwoUpdateProgram_run (map : NumericCheckerboardMap) (dart root : ℕ) :
    numericDegreeTwoUpdateProgram.run (map,(dart,root)) = numericDegreeTwoUpdate map dart root := by
  simp [numericDegreeTwoUpdateProgram,finishDegreeTwoUpdate_run,endpointsProgram_run,
    numericDegreeTwoErasedProgram_run,numericDegreeTwoUpdate]

end SymPlGH.Source
