module

public import SymPlGH.Problem.Matching.MatchingEncodedFaceIdentifierBridge
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Natural

/-!
# Polynomial-time dart pairing table for matching graph maps

Right edge row `i` contributes two consecutively numbered darts. Its
pairing swaps them, so the complete table is the concatenation of
`[2i+1, 2i]` for the physical right rows. The TM2 program constructs
that table from the framed numeric RawCode representation.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingGraphPairingTableProgram := natBitEncoding
abbrev natRow_matchingGraphPairingTableProgram := listBitEncoding N_matchingGraphPairingTableProgram
abbrev MatchingGraphPairingTableProgram.indexedRowEncoding :=
  prodBitEncoding N_matchingGraphPairingTableProgram numericRowBitEncoding
open MatchingGraphPairingTableProgram

/-- The two entries for one numbered matching edge row. -/
def numericMatchingPairBlock (row : ℕ) : List ℕ :=
  [2 * row + 1, 2 * row]

/-- Complete graph-map pairing table from numeric right rows. -/
def numericMatchingPairingTable
    (right : List NumericRow) : List ℕ :=
  (right.mapIdx fun row _ => numericMatchingPairBlock row).flatten

/-- Certified standard TM2 constructor for the two pairing entries at
one indexed right row. -/
noncomputable def numericMatchingPairBlockProgram :
    Program (ℕ × NumericRow) (List ℕ)
      indexedRowEncoding natRow_matchingGraphPairingTableProgram := by
  let index : Program _ _ indexedRowEncoding N_matchingGraphPairingTableProgram :=
    projectFirst N_matchingGraphPairingTableProgram numericRowBitEncoding
  let even : Program _ _ indexedRowEncoding N_matchingGraphPairingTableProgram :=
    add.comp (index.fanout index)
  let odd : Program _ _ indexedRowEncoding N_matchingGraphPairingTableProgram :=
    twoMulAddOne.comp index
  let oddList : Program _ _ indexedRowEncoding natRow_matchingGraphPairingTableProgram :=
    (singletonFramedList N_matchingGraphPairingTableProgram).comp odd
  let evenList : Program _ _ indexedRowEncoding natRow_matchingGraphPairingTableProgram :=
    (singletonFramedList N_matchingGraphPairingTableProgram).comp even
  exact (appendFramedList N_matchingGraphPairingTableProgram).comp
    (oddList.fanout evenList)

/-- Running `numericMatchingPairBlockProgram` on `(row, entry)` returns `numericMatchingPairBlock
    row`. -/
@[simp] theorem numericMatchingPairBlockProgram_run
    (row : ℕ) (entry : NumericRow) :
    numericMatchingPairBlockProgram.run (row, entry) =
      numericMatchingPairBlock row := by
  simp [numericMatchingPairBlockProgram,
    numericMatchingPairBlock,
    Nat.two_mul]

/-- Certified standard TM2 construction of the whole pairing table from
the physically framed right rows. -/
noncomputable def numericMatchingPairingTableProgram :
    Program (List NumericRow) (List ℕ)
      (listBitEncoding numericRowBitEncoding) natRow_matchingGraphPairingTableProgram :=
  (flattenFramedList N_matchingGraphPairingTableProgram).comp
    ((mapFramedList numericMatchingPairBlockProgram).comp
      (enumerateFramedList numericRowBitEncoding))

/-- Running `numericMatchingPairingTableProgram` on `right` returns `numericMatchingPairingTable
    right`. -/
theorem numericMatchingPairingTableProgram_run
    (right : List NumericRow) :
    numericMatchingPairingTableProgram.run right =
      numericMatchingPairingTable right := by
  simp only [numericMatchingPairingTableProgram,
    Program.comp_run, flattenFramedList_run,
    mapFramedList_run, enumerateFramedList_run,
    numericMatchingPairingTable]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1
  congr 1
  funext index
  exact numericMatchingPairBlockProgram_run
    index.val (right[index.val])

/-- Select the numeric right side and construct its graph pairing table. -/
noncomputable def numericCodeMatchingPairingTableProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding natRow_matchingGraphPairingTableProgram :=
  numericMatchingPairingTableProgram.comp
    (numericSideProgram true)

/-- The pairing table program computes the matching pairing table. -/
theorem numericCodeMatchingPairingTableProgram_run
    (code : NumericCode) :
    numericCodeMatchingPairingTableProgram.run code =
      numericMatchingPairingTable code.2.2 := by
  simp [numericCodeMatchingPairingTableProgram,
    numericSideProgram,
    numericMatchingPairingTableProgram_run]

/-- Exact-encoding transport makes the pairing producer a standard TM2
program on the official dependent RawCode representation. -/
noncomputable def rawCodeMatchingPairingTableProgram :
    Program RawCode (List ℕ)
      rawCodeBitEncoding natRow_matchingGraphPairingTableProgram where
  run code := numericCodeMatchingPairingTableProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := numericCodeMatchingPairingTableProgram.run)
      (function := fun code : RawCode =>
        numericCodeMatchingPairingTableProgram.run code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericCodeMatchingPairingTableProgram.outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := numericCodeMatchingPairingTableProgram.run)
      (function := fun code : RawCode =>
        numericCodeMatchingPairingTableProgram.run code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericCodeMatchingPairingTableProgram.polytime

/-- The pairing table program on a raw code returns the numeric matching pairing table of its right
    rows. -/
theorem rawCodeMatchingPairingTableProgram_run
    (code : RawCode) :
    rawCodeMatchingPairingTableProgram.run code =
      numericMatchingPairingTable
        (code.right.map Row.toNumeric) := by
  simp only [rawCodeMatchingPairingTableProgram,
    RawCode.toNumeric,
    numericCodeMatchingPairingTableProgram_run]

/-- The table constructed from right-row count is exactly the edge-pairing
table of the semantic matching graph map, including loops and parallel
edges. -/
theorem rawCodeMatchingPairingTable_graphMap
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    rawCodeMatchingPairingTableProgram.run code =
      numericSuccessorTable
        (graphMap degrees weights code hcode).pairing := by
  rw [rawCodeMatchingPairingTableProgram_run]
  unfold numericMatchingPairingTable numericSuccessorTable
  rw [List.mapIdx_eq_ofFn]
  change _ = List.ofFn (fun dart :
      Fin (code.right.length * 2) =>
        ((graphMap degrees weights code hcode).pairing dart).val)
  conv_rhs => rw [List.ofFn_mul]
  simp only [List.length_map]
  congr 1
  congr 1
  funext row
  simp only [Fin.val_cast]
  have hblock : numericMatchingPairBlock row.val =
      List.ofFn (fun flag : Fin 2 =>
        if flag = 0 then 2 * row.val + 1
        else 2 * row.val) := by
    simp [numericMatchingPairBlock,
      List.ofFn_succ, List.ofFn_zero]
  rw [hblock]
  congr 1
  funext flag
  let numbered := finProdFinEquiv (row, flag)
  have harg :
      (⟨row.val * 2 + flag.val, by
        omega⟩ : Fin (code.right.length * 2)) =
        numbered := by
    apply Fin.ext
    simp [numbered, finProdFinEquiv]
    omega
  rw [harg, graphMap_pairing_flag]
  fin_cases flag
  · simp [finProdFinEquiv,
      Equiv.swap_apply_left]
    omega
  · simp [finProdFinEquiv,
      Equiv.swap_apply_right]

end SymPlGH.Problem.Matching
