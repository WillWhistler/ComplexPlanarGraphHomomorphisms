module

public import SymPlGH.Problem.Matching.MatchingRawCodeFaceEndpointPairs
public import SymPlGH.Problem.Matching.MatchingNumericFaceSolver
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Dense numeric odd-face target bits for matching RawCodes

The finite incidence solver uses every dart number as a possible vertex
index. A canonical face identifier receives the target bit `1 +` its
initial source-incidence parity. Other dart numbers receive zero. The
machine below computes the dense target list from the RawCode alone.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingRawCodeDenseFaceTargets := natBitEncoding
abbrev B_matchingRawCodeDenseFaceTargets := boolBitEncoding
abbrev natRow_matchingRawCodeDenseFaceTargets := listBitEncoding N_matchingRawCodeDenseFaceTargets
abbrev pairN_matchingRawCodeDenseFaceTargets := prodBitEncoding N_matchingRawCodeDenseFaceTargets N_matchingRawCodeDenseFaceTargets
abbrev MatchingRawCodeDenseFaceTargets.contextEncoding := prodBitEncoding natRow_matchingRawCodeDenseFaceTargets natRow_matchingRawCodeDenseFaceTargets
open MatchingRawCodeDenseFaceTargets
abbrev indexedNatEncoding_matchingRawCodeDenseFaceTargets := prodBitEncoding N_matchingRawCodeDenseFaceTargets N_matchingRawCodeDenseFaceTargets
abbrev targetInputEncoding :=
  prodBitEncoding contextEncoding indexedNatEncoding_matchingRawCodeDenseFaceTargets

/-- Total target bit at a numeric dart ID from source face IDs and the
list of canonical face representatives. -/
def numericDenseOddFaceTargetAt
    (sources representatives : List ℕ)
    (dart : ℕ) : Bool :=
  decide (dart ∈ representatives) &&
    !((sources.map fun source => decide (dart = source)).foldl
      Bool.xor false)

/-- Standard TM2 for one dense odd-face target bit. -/
noncomputable def numericDenseOddFaceTargetAtProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) Bool
      targetInputEncoding B_matchingRawCodeDenseFaceTargets := by
  let context : Program _ _ targetInputEncoding
      contextEncoding :=
    projectFirst contextEncoding indexedNatEncoding_matchingRawCodeDenseFaceTargets
  let indexed : Program _ _ targetInputEncoding
      indexedNatEncoding_matchingRawCodeDenseFaceTargets :=
    projectSecond contextEncoding indexedNatEncoding_matchingRawCodeDenseFaceTargets
  let dart : Program _ _ targetInputEncoding N_matchingRawCodeDenseFaceTargets :=
    (projectFirst N_matchingRawCodeDenseFaceTargets N_matchingRawCodeDenseFaceTargets).comp indexed
  let sources : Program _ _ targetInputEncoding natRow_matchingRawCodeDenseFaceTargets :=
    (projectFirst natRow_matchingRawCodeDenseFaceTargets natRow_matchingRawCodeDenseFaceTargets).comp context
  let representatives : Program _ _ targetInputEncoding natRow_matchingRawCodeDenseFaceTargets :=
    (projectSecond natRow_matchingRawCodeDenseFaceTargets natRow_matchingRawCodeDenseFaceTargets).comp context
  let representativeIndex : Program _ _ targetInputEncoding N_matchingRawCodeDenseFaceTargets :=
    (firstIndexFramedList N_matchingRawCodeDenseFaceTargets).comp
      (dart.fanout representatives)
  let representativeCount : Program _ _ targetInputEncoding N_matchingRawCodeDenseFaceTargets :=
    (lengthFramedList N_matchingRawCodeDenseFaceTargets).comp representatives
  let isRepresentative : Program _ _ targetInputEncoding B_matchingRawCodeDenseFaceTargets :=
    lessThan.comp
      (representativeIndex.fanout representativeCount)
  let sourceMatches : Program _ _ targetInputEncoding
      (listBitEncoding B_matchingRawCodeDenseFaceTargets) :=
    (retainedWordRow equal).comp
      (dart.fanout sources)
  let baseParity : Program _ _ targetInputEncoding B_matchingRawCodeDenseFaceTargets :=
    xorFramedListProgram.comp sourceMatches
  let negation : Program Bool Bool B_matchingRawCodeDenseFaceTargets B_matchingRawCodeDenseFaceTargets :=
    ofFiniteDomain B_matchingRawCodeDenseFaceTargets B_matchingRawCodeDenseFaceTargets (!·)
  let targetParity : Program _ _ targetInputEncoding B_matchingRawCodeDenseFaceTargets :=
    negation.comp baseParity
  let conjunction : Program (Bool × Bool) Bool
      (prodBitEncoding B_matchingRawCodeDenseFaceTargets B_matchingRawCodeDenseFaceTargets) B_matchingRawCodeDenseFaceTargets :=
    ofFiniteDomain (prodBitEncoding B_matchingRawCodeDenseFaceTargets B_matchingRawCodeDenseFaceTargets) B_matchingRawCodeDenseFaceTargets
      (fun input => input.1 && input.2)
  exact conjunction.comp
    (isRepresentative.fanout targetParity)

/-- Running `numericDenseOddFaceTargetAtProgram` on `((sources, representatives), (dart, value))`
    returns `numericDenseOddFaceTargetAt sources representatives dart`. -/
@[simp] theorem numericDenseOddFaceTargetAtProgram_run
    (sources representatives : List ℕ)
    (dart value : ℕ) :
    numericDenseOddFaceTargetAtProgram.run
        ((sources, representatives), (dart, value)) =
      numericDenseOddFaceTargetAt
        sources representatives dart := by
  simp [numericDenseOddFaceTargetAtProgram,
    numericDenseOddFaceTargetAt,
    List.idxOf_lt_length_iff]

/-- Standard TM2 program from the official RawCode to one target bit per
numbered graph dart. -/
noncomputable def rawCodeMatchingDenseOddFaceTargetsProgram :
    Program RawCode (List Bool)
      rawCodeBitEncoding (listBitEncoding B_matchingRawCodeDenseFaceTargets) := by
  let endpointPairs :=
    rawCodeMatchingFaceEndpointPairsProgram
  let sourceIds : Program RawCode (List ℕ)
      rawCodeBitEncoding natRow_matchingRawCodeDenseFaceTargets :=
    (mapFramedList (projectFirst N_matchingRawCodeDenseFaceTargets N_matchingRawCodeDenseFaceTargets)).comp endpointPairs
  let representatives :=
    rawCodeMatchingFaceRepresentativeProgram
  let rotation :=
    rawCodeMatchingGraphRotationTableProgram
  let indexedDarts : Program RawCode (List (ℕ × ℕ))
      rawCodeBitEncoding (listBitEncoding indexedNatEncoding_matchingRawCodeDenseFaceTargets) :=
    (enumerateFramedList N_matchingRawCodeDenseFaceTargets).comp rotation
  exact (retainedWordRow numericDenseOddFaceTargetAtProgram).comp
    ((sourceIds.fanout representatives).fanout indexedDarts)

/-- The dense odd-face target program computes, for each dart of the rotation table, its dense
    odd-face target bit. -/
theorem rawCodeMatchingDenseOddFaceTargetsProgram_run
    (code : RawCode) :
    rawCodeMatchingDenseOddFaceTargetsProgram.run code =
      (rawCodeMatchingGraphRotationTableProgram.run code).mapIdx
        (fun dart _ =>
          numericDenseOddFaceTargetAt
            ((rawCodeMatchingFaceEndpointPairsProgram.run code).map
              Prod.fst)
            (rawCodeMatchingFaceRepresentativeProgram.run code)
            dart) := by
  simp only [rawCodeMatchingDenseOddFaceTargetsProgram,
    Program.comp_run, Program.fanout_run,
    mapFramedList_run, retainedWordRow_run,
    enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  apply congrArg List.ofFn
  funext dart
  simp only [Function.comp_apply,
    numericDenseOddFaceTargetAtProgram_run]
  have hfirst :
      (projectFirst N_matchingRawCodeDenseFaceTargets N_matchingRawCodeDenseFaceTargets).run =
        (Prod.fst : ℕ × ℕ → ℕ) := by
    funext pair
    rfl
  rw [hfirst]

/-- The finite-field value represented by a Boolean parity bit. -/
def boolParityValue (bit : Bool) : ZMod 2 :=
  if bit then 1 else 0

/-- The parity value of `false` is zero. -/
@[simp] theorem boolParityValue_false :
    boolParityValue false = 0 := rfl

/-- The parity value of `true` is one. -/
@[simp] theorem boolParityValue_true :
    boolParityValue true = 1 := rfl

/-- The parity value of an XOR is the sum of the parity values. -/
theorem boolParityValue_xor (first second : Bool) :
    boolParityValue (first ^^ second) =
      boolParityValue first + boolParityValue second := by
  cases first <;> cases second <;> decide

/-- The parity value of a negated bit is one plus the parity value of the bit. -/
theorem boolParityValue_not (bit : Bool) :
    boolParityValue (!bit) = 1 + boolParityValue bit := by
  cases bit <;> decide

/-- The parity value of the exclusive or of a list of bits is the sum of their parity values. -/
theorem boolParityValue_foldl_xor
    (bits : List Bool) :
    boolParityValue (bits.foldl Bool.xor false) =
      (bits.map boolParityValue).sum := by
  have aux (initial : Bool) :
      boolParityValue (bits.foldl Bool.xor initial) =
        boolParityValue initial +
          (bits.map boolParityValue).sum := by
    induction bits generalizing initial with
    | nil => simp
    | cons bit rest ih =>
        rw [List.foldl_cons, ih,
          boolParityValue_xor]
        simp only [List.map_cons, List.sum_cons]
        ac_rfl
  simpa using aux false

/-- For a face representative, the parity value of its dense odd-face target bit is one plus the
    number of source occurrences of that dart. -/
theorem boolParityValue_denseOddTargetAt_of_mem
    (sources representatives : List ℕ) (dart : ℕ)
    (hmember : dart ∈ representatives) :
    boolParityValue
        (numericDenseOddFaceTargetAt
          sources representatives dart) =
      1 + (sources.map fun source =>
        if dart = source then (1 : ZMod 2) else 0).sum := by
  simp only [numericDenseOddFaceTargetAt,
    hmember, decide_true, Bool.true_and,
    boolParityValue_not, boolParityValue_foldl_xor,
    List.map_map]
  congr 1
  apply congrArg List.sum
  apply congrArg (fun f : ℕ → ZMod 2 =>
    sources.map f)
  funext source
  by_cases heq : dart = source <;>
    simp [boolParityValue, heq]

/-- The printed numeric source IDs reproduce the proof-side initial
face parity after converting Boolean bits to `ZMod 2`. -/
theorem rawCodeMatchingSourceIdParity_eq_base
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (face : NumericFace
      (graphMap degrees weights code hcode)) :
    (((rawCodeMatchingFaceEndpointPairsProgram.run code).map
        Prod.fst).map fun source =>
          if face.val.val = source then (1 : ZMod 2) else 0).sum =
      numericBaseFaceParity degrees weights code hcode face := by
  rw [rawCodeMatchingFaceEndpointPairs_graphMap
    degrees weights code hcode]
  simp only [List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]
  unfold numericBaseFaceParity
  apply Finset.sum_congr rfl
  intro row _
  have hiff :
      face.val.val =
          (matchingNumericFaceSource
            degrees weights code hcode row).val.val ↔
        matchingNumericFaceSource
          degrees weights code hcode row = face := by
    constructor
    · intro h
      apply Subtype.ext
      apply Fin.ext
      exact h.symm
    · intro h
      rw [h]
  by_cases h : matchingNumericFaceSource
      degrees weights code hcode row = face
  · simp [h]
  · simp [hiff, h]

/-- At every canonical numeric face, the printed Boolean target is the
odd-face equation target used by the finite orientation solver. -/
theorem rawCodeMatchingDenseOddFaceTarget_at_face
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (face : NumericFace
      (graphMap degrees weights code hcode)) :
    boolParityValue
        ((rawCodeMatchingDenseOddFaceTargetsProgram.run code)[
          face.val.val]?.getD false) =
      numericOddFaceTarget degrees weights code hcode face := by
  let sources :=
    (rawCodeMatchingFaceEndpointPairsProgram.run code).map
      Prod.fst
  let representatives :=
    rawCodeMatchingFaceRepresentativeProgram.run code
  have hindex : face.val.val <
      (rawCodeMatchingGraphRotationTableProgram.run code).length := by
    rw [rawCodeMatchingGraphRotationTable_graphMap
      degrees weights code hcode,
      numericSuccessorTable_length]
    exact face.val.isLt
  have hget :
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)[
        face.val.val]?.getD false =
      numericDenseOddFaceTargetAt
        sources representatives face.val.val := by
    rw [rawCodeMatchingDenseOddFaceTargetsProgram_run,
      List.mapIdx_eq_ofFn, List.getElem?_ofFn]
    simp only [dite_eq_left hindex, Option.getD_some]
    rfl
  have hmember : face.val.val ∈ representatives :=
    rawCodeMatchingFaceRepresentatives_complete
      degrees weights code hcode face
  rw [hget,
    boolParityValue_denseOddTargetAt_of_mem
      sources representatives face.val.val hmember]
  change 1 +
      (sources.map fun source =>
        if face.val.val = source then (1 : ZMod 2) else 0).sum =
    1 + numericBaseFaceParity
      degrees weights code hcode face
  rw [rawCodeMatchingSourceIdParity_eq_base
    degrees weights code hcode face]

/-- The dense target vector has one entry per numbered matching dart. -/
theorem rawCodeMatchingDenseOddFaceTargets_length
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (rawCodeMatchingDenseOddFaceTargetsProgram.run code).length =
      code.right.length * 2 := by
  rw [rawCodeMatchingDenseOddFaceTargetsProgram_run]
  simp only [List.length_mapIdx]
  rw [rawCodeMatchingGraphRotationTable_graphMap
    degrees weights code hcode,
    numericSuccessorTable_length]
  rfl

/-- Nonrepresentative dart numbers carry zero target bits. -/
theorem rawCodeMatchingDenseOddFaceTargets_nonface
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (dart : Fin (code.right.length * 2))
    (hnot : mapFaceId
      (graphMap degrees weights code hcode) dart ≠ dart) :
    (rawCodeMatchingDenseOddFaceTargetsProgram.run code)[
      dart.val]?.getD false = false := by
  have hindex : dart.val <
      (rawCodeMatchingGraphRotationTableProgram.run code).length := by
    rw [rawCodeMatchingGraphRotationTable_graphMap
      degrees weights code hcode,
      numericSuccessorTable_length]
    exact dart.isLt
  have hnotmem : dart.val ∉
      rawCodeMatchingFaceRepresentativeProgram.run code := by
    intro hmem
    obtain ⟨other, hvalue, hfixed⟩ :=
      (rawCodeMatchingFaceRepresentatives_mem_iff
        degrees weights code hcode dart.val).mp hmem
    have hother : other = dart := Fin.ext hvalue
    exact hnot (hother ▸ hfixed)
  rw [rawCodeMatchingDenseOddFaceTargetsProgram_run,
    List.mapIdx_eq_ofFn, List.getElem?_ofFn]
  simp [hindex, numericDenseOddFaceTargetAt, hnotmem]

/-- Direct standard TM2 input for the generic numeric incidence solver:
dense face targets followed by right-row ordered endpoint pairs. -/
noncomputable def rawCodeMatchingNumericIncidenceInputProgram :
    Program RawCode (List Bool × List (ℕ × ℕ))
      rawCodeBitEncoding
      (prodBitEncoding (listBitEncoding B_matchingRawCodeDenseFaceTargets)
        (listBitEncoding pairN_matchingRawCodeDenseFaceTargets)) :=
  rawCodeMatchingDenseOddFaceTargetsProgram.fanout
    rawCodeMatchingFaceEndpointPairsProgram

/-- The incidence input program pairs the dense odd-face targets with the face endpoint pairs of
    the matching code. -/
@[simp] theorem rawCodeMatchingNumericIncidenceInputProgram_run
    (code : RawCode) :
    rawCodeMatchingNumericIncidenceInputProgram.run code =
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code,
        rawCodeMatchingFaceEndpointPairsProgram.run code) :=
  rfl

end SymPlGH.Problem.Matching
