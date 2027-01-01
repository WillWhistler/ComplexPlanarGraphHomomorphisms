module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTCosetMembership
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid printer for a canonical CRT coset merge

The fixed coprime moduli are program parameters. Output coordinate
frames come from the left offset, and output generator frames come
from the longer of the two physical generator lists. Invalid short
inputs therefore cannot force output proportional to a binary width.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicCRTCosetMergeProgram.N := natBitEncoding
open FiniteNetworkCyclicCRTCosetMergeProgram
abbrev FiniteNetworkCyclicCRTCosetMergeProgram.NL := listBitEncoding N
abbrev FiniteNetworkCyclicCRTCosetMergeProgram.NLL := listBitEncoding NL
abbrev FiniteNetworkCyclicCRTCosetMergeProgram.NN := prodBitEncoding N N

/-- Fixed table keys for all canonical pairs of component residues. -/
def crtScalarKeys (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range m).product (List.range n)

/-- Every pair of residues occurs among the scalar keys. -/
theorem crtScalarKeys_mem
    (m n left right : ℕ)
    (hleft : left < m) (hright : right < n) :
    (left, right) ∈ crtScalarKeys m n := by
  simp [crtScalarKeys, hleft, hright]

/-- A fixed finite table returns zero on malformed component
residues, and the CRT merge on every canonical pair. -/
noncomputable def crtRawScalarProgram
    (m n : ℕ) (hcoprime : m.Coprime n) :
    Program (ℕ × ℕ) ℕ NN N :=
  fixedFiniteValueTableProgram NN N
    (crtScalarKeys m n)
    (fun pair => crtResidue m n hcoprime pair.1 pair.2) 0

/-- On residues in range the scalar program computes the Chinese remainder residue. -/
theorem crtRawScalarProgram_run_of_bounds
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : ℕ) (hleft : left < m) (hright : right < n) :
    (crtRawScalarProgram m n hcoprime).run (left, right) =
      crtResidue m n hcoprime left right := by
  exact fixedFiniteValueTableProgram_mem NN N
    (crtScalarKeys m n)
    (fun pair => crtResidue m n hcoprime pair.1 pair.2)
    0 (left, right) (crtScalarKeys_mem m n left right hleft hright)

/-- Produce one binary index for every physical list frame. -/
noncomputable def crtPhysicalIndices {α : Type}
    (encoding : BitEncoding α) :
    Program (List α) (List ℕ)
      (listBitEncoding encoding) NL := by
  let L := listBitEncoding encoding
  exact (framedPrefixRange encoding).comp
    ((lengthFramedList encoding).fanout (Program.identity L))

/-- The indices program lists the indices of the values. -/
@[simp] theorem crtPhysicalIndices_run {α : Type}
    (encoding : BitEncoding α) (values : List α) :
    (crtPhysicalIndices encoding).run values =
      List.range values.length := by
  simp [crtPhysicalIndices]

/-- Look up two physical row entries and apply the fixed CRT table. -/
noncomputable def crtWordEntryProgram
    (m n : ℕ) (hcoprime : m.Coprime n) :
    Program ((List ℕ × List ℕ) × ℕ) ℕ
      (prodBitEncoding (prodBitEncoding NL NL) N) N := by
  let PairWords := prodBitEncoding NL NL
  let Input := prodBitEncoding PairWords N
  let words : Program _ (List ℕ × List ℕ) Input PairWords :=
    projectFirst PairWords N
  let index : Program _ ℕ Input N :=
    projectSecond PairWords N
  let left : Program _ (List ℕ) Input NL :=
    (projectFirst NL NL).comp words
  let right : Program _ (List ℕ) Input NL :=
    (projectSecond NL NL).comp words
  let leftValue : Program _ ℕ Input N :=
    (selectFramedListGetD N 0).comp (index.fanout left)
  let rightValue : Program _ ℕ Input N :=
    (selectFramedListGetD N 0).comp (index.fanout right)
  exact (crtRawScalarProgram m n hcoprime).comp
    (leftValue.fanout rightValue)

/-- The word entry program at `index` is the Chinese-remainder combination of the `index`-th
    entries of `left` and `right`, each defaulting to `0`. -/
@[simp] theorem crtWordEntryProgram_run
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : List ℕ) (index : ℕ) :
    (crtWordEntryProgram m n hcoprime).run
      ((left, right), index) =
      (crtRawScalarProgram m n hcoprime).run
        (left[index]?.getD 0, right[index]?.getD 0) := by
  simp [crtWordEntryProgram]

/-- The marker word contributes one physical frame for each output
coordinate; no binary dimension is expanded. -/
noncomputable def crtFramedWordProgram
    (m n : ℕ) (hcoprime : m.Coprime n) :
    Program (List ℕ × (List ℕ × List ℕ)) (List ℕ)
      (prodBitEncoding NL (prodBitEncoding NL NL)) NL := by
  let PairWords := prodBitEncoding NL NL
  let Input := prodBitEncoding NL PairWords
  let markers : Program _ (List ℕ) Input NL :=
    projectFirst NL PairWords
  let words : Program _ (List ℕ × List ℕ) Input PairWords :=
    projectSecond NL PairWords
  let indices : Program _ (List ℕ) Input NL :=
    (crtPhysicalIndices N).comp markers
  exact (retainedWordRow (crtWordEntryProgram m n hcoprime)).comp
    (words.fanout indices)

/-- For coprime `m` and `n`, the framed word program returns, for each index below
    `markers.length`, the Chinese-remainder combination of the `index`-th entries of `left` and
    `right` (zero when missing). -/
@[simp] theorem crtFramedWordProgram_run
    (m n : ℕ) (hcoprime : m.Coprime n)
    (markers left right : List ℕ) :
    (crtFramedWordProgram m n hcoprime).run
      (markers, (left, right)) =
      (List.range markers.length).map fun index =>
        (crtRawScalarProgram m n hcoprime).run
          (left[index]?.getD 0, right[index]?.getD 0) := by
  simp [crtFramedWordProgram]

private theorem wordAt_lt_of_canonical
    (modulus : ℕ) (hpositive : 0 < modulus)
    (word : List ℕ)
    (hbound : ∀ value ∈ word, value < modulus)
    (index : ℕ) :
    word[index]?.getD 0 < modulus := by
  by_cases hindex : index < word.length
  · rw [List.getElem?_eq_getElem hindex,
      Option.getD_some]
    exact hbound _ (List.getElem_mem hindex)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hindex)]
    simp [hpositive]

/-- On canonical input vectors, the physical marker count gives
exactly the mathematical merged word at that width. -/
theorem crtFramedWordProgram_run_eq
    (m n : ℕ) (hcoprime : m.Coprime n)
    (hm : 0 < m) (hn : 0 < n)
    (markers left right : List ℕ)
    (hleft : ∀ value ∈ left, value < m)
    (hright : ∀ value ∈ right, value < n) :
    (crtFramedWordProgram m n hcoprime).run
      (markers, (left, right)) =
      crtMergeWord m n hcoprime markers.length left right := by
  rw [crtFramedWordProgram_run]
  apply List.ext_getElem
  · simp [crtMergeWord_length]
  · intro index hfirst hsecond
    simp only [List.getElem_map, List.getElem_range,
      crtMergeWord, List.getElem_ofFn]
    exact crtRawScalarProgram_run_of_bounds m n hcoprime
      (left[index]?.getD 0) (right[index]?.getD 0)
      (wordAt_lt_of_canonical m hm left hleft index)
      (wordAt_lt_of_canonical n hn right hright index)

/-- Choose the generator list with more physical frames. -/
noncomputable def crtLongerGeneratorsProgram :
    Program (List (List ℕ) × List (List ℕ))
      (List (List ℕ))
      (prodBitEncoding NLL NLL) NLL := by
  let Input := prodBitEncoding NLL NLL
  let left : Program _ (List (List ℕ)) Input NLL :=
    projectFirst NLL NLL
  let right : Program _ (List (List ℕ)) Input NLL :=
    projectSecond NLL NLL
  let leftLength : Program _ ℕ Input N :=
    (lengthFramedList NL).comp left
  let rightLength : Program _ ℕ Input N :=
    (lengthFramedList NL).comp right
  let chooseRight : Program _ Bool Input boolBitEncoding :=
    lessThan.comp (leftLength.fanout rightLength)
  exact (selectByBool NLL).comp
    (chooseRight.fanout (right.fanout left))

/-- The longer generators program returns the longer of the two lists. -/
@[simp] theorem crtLongerGeneratorsProgram_run
    (left right : List (List ℕ)) :
    crtLongerGeneratorsProgram.run (left, right) =
      if left.length < right.length then right else left := by
  simp [crtLongerGeneratorsProgram]

/-- The complete generator index list is paid for by the longer
physical generator table. -/
noncomputable def crtGeneratorIndicesProgram :
    Program (List (List ℕ) × List (List ℕ))
      (List ℕ) (prodBitEncoding NLL NLL) NL :=
  (crtPhysicalIndices NL).comp crtLongerGeneratorsProgram

/-- The generator indices program lists the indices up to the longer length. -/
@[simp] theorem crtGeneratorIndicesProgram_run
    (left right : List (List ℕ)) :
    crtGeneratorIndicesProgram.run (left, right) =
      List.range (max left.length right.length) := by
  simp only [crtGeneratorIndicesProgram, Program.comp_run,
    crtPhysicalIndices_run, crtLongerGeneratorsProgram_run]
  split_ifs with hlength
  · congr 1
    omega
  · congr 1
    omega

/-- Read one generator pair by its source-generated index. The
marker word supplies the output width even if one generator is absent. -/
noncomputable def crtGeneratorEntryProgram
    (m n : ℕ) (hcoprime : m.Coprime n) :
    Program
      ((List ℕ × (List (List ℕ) × List (List ℕ))) × ℕ)
      (List ℕ)
      (prodBitEncoding
        (prodBitEncoding NL (prodBitEncoding NLL NLL)) N)
      NL := by
  let PairGenerators := prodBitEncoding NLL NLL
  let Retained := prodBitEncoding NL PairGenerators
  let Input := prodBitEncoding Retained N
  let retained : Program _
      (List ℕ × (List (List ℕ) × List (List ℕ))) Input Retained :=
    projectFirst Retained N
  let index : Program _ ℕ Input N :=
    projectSecond Retained N
  let markers : Program _ (List ℕ) Input NL :=
    (projectFirst NL PairGenerators).comp retained
  let generators : Program _
      (List (List ℕ) × List (List ℕ)) Input PairGenerators :=
    (projectSecond NL PairGenerators).comp retained
  let left : Program _ (List (List ℕ)) Input NLL :=
    (projectFirst NLL NLL).comp generators
  let right : Program _ (List (List ℕ)) Input NLL :=
    (projectSecond NLL NLL).comp generators
  let leftGenerator : Program _ (List ℕ) Input NL :=
    (selectFramedListGetD NL []).comp (index.fanout left)
  let rightGenerator : Program _ (List ℕ) Input NL :=
    (selectFramedListGetD NL []).comp (index.fanout right)
  exact (crtFramedWordProgram m n hcoprime).comp
    (markers.fanout (leftGenerator.fanout rightGenerator))

/-- The generator entry program at `index` is the framed word program applied to the `index`-th
    left and right generators, each defaulting to the empty word. -/
@[simp] theorem crtGeneratorEntryProgram_run
    (m n : ℕ) (hcoprime : m.Coprime n)
    (markers : List ℕ)
    (left right : List (List ℕ)) (index : ℕ) :
    (crtGeneratorEntryProgram m n hcoprime).run
      ((markers, (left, right)), index) =
      (crtFramedWordProgram m n hcoprime).run
        (markers,
          (left[index]?.getD [], right[index]?.getD [])) := by
  simp [crtGeneratorEntryProgram]

/-- Map the word printer over the source-paid list of generator
indices, retaining both physical generator tables. -/
noncomputable def crtFramedGeneratorsProgram
    (m n : ℕ) (hcoprime : m.Coprime n) :
    Program
      (List ℕ × (List (List ℕ) × List (List ℕ)))
      (List (List ℕ))
      (prodBitEncoding NL (prodBitEncoding NLL NLL)) NLL := by
  let PairGenerators := prodBitEncoding NLL NLL
  let Input := prodBitEncoding NL PairGenerators
  let generators : Program _
      (List (List ℕ) × List (List ℕ)) Input PairGenerators :=
    projectSecond NL PairGenerators
  let indices : Program _ (List ℕ) Input NL :=
    crtGeneratorIndicesProgram.comp generators
  exact (retainedWordRow
    (crtGeneratorEntryProgram m n hcoprime)).comp
      ((Program.identity Input).fanout indices)

/-- For coprime `m` and `n`, the framed generators program returns, for each index below `max
    left.length right.length`, the framed word program applied to the `index`-th left and right
    generators (empty when missing). -/
@[simp] theorem crtFramedGeneratorsProgram_run
    (m n : ℕ) (hcoprime : m.Coprime n)
    (markers : List ℕ)
    (left right : List (List ℕ)) :
    (crtFramedGeneratorsProgram m n hcoprime).run
      (markers, (left, right)) =
      (List.range (max left.length right.length)).map fun index =>
        (crtFramedWordProgram m n hcoprime).run
          (markers,
            (left[index]?.getD [], right[index]?.getD [])) := by
  simp [crtFramedGeneratorsProgram]

/-- Assemble the retained dimension, merged offset, and merged
generator rows from physical component coset fields. -/
noncomputable def crtFramedCosetMergeProgram
    (m n : ℕ) (hcoprime : m.Coprime n) :
    Program (CosetWord × CosetWord) CosetWord
      (prodBitEncoding cosetEncoding cosetEncoding)
      cosetEncoding := by
  let Body := prodBitEncoding NL NLL
  let Input := prodBitEncoding cosetEncoding cosetEncoding
  let left : Program _ CosetWord Input cosetEncoding :=
    projectFirst cosetEncoding cosetEncoding
  let right : Program _ CosetWord Input cosetEncoding :=
    projectSecond cosetEncoding cosetEncoding
  let dimension : Program _ ℕ Input N :=
    (projectFirst N Body).comp left
  let leftBody : Program _ (List ℕ × List (List ℕ))
      Input Body :=
    (projectSecond N Body).comp left
  let rightBody : Program _ (List ℕ × List (List ℕ))
      Input Body :=
    (projectSecond N Body).comp right
  let leftOffset : Program _ (List ℕ) Input NL :=
    (projectFirst NL NLL).comp leftBody
  let rightOffset : Program _ (List ℕ) Input NL :=
    (projectFirst NL NLL).comp rightBody
  let leftGenerators : Program _ (List (List ℕ)) Input NLL :=
    (projectSecond NL NLL).comp leftBody
  let rightGenerators : Program _ (List (List ℕ)) Input NLL :=
    (projectSecond NL NLL).comp rightBody
  let mergedOffset : Program _ (List ℕ) Input NL :=
    (crtFramedWordProgram m n hcoprime).comp
      (leftOffset.fanout (leftOffset.fanout rightOffset))
  let mergedGenerators : Program _ (List (List ℕ)) Input NLL :=
    (crtFramedGeneratorsProgram m n hcoprime).comp
      (leftOffset.fanout
        (leftGenerators.fanout rightGenerators))
  exact dimension.fanout (mergedOffset.fanout mergedGenerators)

/-- The coset merge program combines the offsets and the generators. -/
@[simp] theorem crtFramedCosetMergeProgram_run
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord) :
    (crtFramedCosetMergeProgram m n hcoprime).run
      (left, right) =
      (left.1,
        ((crtFramedWordProgram m n hcoprime).run
          (left.2.1, (left.2.1, right.2.1)),
        (crtFramedGeneratorsProgram m n hcoprime).run
          (left.2.1, (left.2.2, right.2.2)))) := by
  simp [crtFramedCosetMergeProgram]

private theorem generatorAt_bound
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (index : ℕ) :
    ∀ value ∈ coset.2.2[index]?.getD [],
      value < modulus := by
  by_cases hindex : index < coset.2.2.length
  · rw [List.getElem?_eq_getElem hindex,
      Option.getD_some]
    exact (hvalid.2.2.2.2 _ (List.getElem_mem hindex)).2
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hindex)]
    simp

/-- Valid equal-width component cosets are printed exactly as the
mathematical CRT merge, with no expansion from malformed dimensions. -/
theorem crtFramedCosetMergeProgram_run_eq
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (hleft : CosetValid m left)
    (hright : CosetValid n right) :
    (crtFramedCosetMergeProgram m n hcoprime).run
      (left, right) =
      crtMergeCoset m n hcoprime left right := by
  rw [crtFramedCosetMergeProgram_run]
  unfold crtMergeCoset
  congr 1
  apply Prod.ext
  · rw [crtFramedWordProgram_run_eq m n hcoprime
      hleft.1 hright.1 left.2.1 left.2.1 right.2.1
      hleft.2.2.1 hright.2.2.1]
    rw [hleft.2.1]
  · rw [crtFramedGeneratorsProgram_run]
    apply List.map_congr_left
    intro index hindex
    rw [crtFramedWordProgram_run_eq m n hcoprime
      hleft.1 hright.1 left.2.1
      (left.2.2[index]?.getD [])
      (right.2.2[index]?.getD [])
      (generatorAt_bound m left hleft index)
      (generatorAt_bound n right hright index)]
    rw [hleft.2.1]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
