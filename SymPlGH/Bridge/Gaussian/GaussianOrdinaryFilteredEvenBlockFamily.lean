module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryFilteredPlacedBlocks
public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilySigma
public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilySigmaWord

/-!
# Even skew blocks from an ordinary supported vertex word

The source-paid placed-mode word is filtered vertex by vertex.  Each
supported vertex has an even number of retained modes, and the
official local sparse packet is skew. This file packages those exact
numeric rows as an ordered family of even skew blocks.  Comparing
the family matrix with the reindexed principal matrix is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian

variable {P : Presentation 2}

/-- A numerically placed even word becomes a skew block by reading
the actual global sparse-record cell at its ordered mode indices. -/
noncomputable def ordinaryNumericWordEvenBlock
    (word : List ℕ)
    (heven : word.length % 2 = 0)
    (records : List (NumericWeightedEdge P.K))
    (hoff : EdgeListOffDiagonal records) :
    EvenSkewBlock P.K := by
  let hsize : 2 * (word.length / 2) = word.length := by omega
  exact
    { pairs := word.length / 2
      matrix := fun i j =>
        numericSkewCell
          ((word.get (Fin.cast hsize i)),
            (word.get (Fin.cast hsize j))) records
      skew := by
        intro i j
        exact numericSkewCell_swap_of_offDiagonal
          records hoff _ _ }

/-- The even block of a word has half as many pairs as letters. -/
@[simp] theorem ordinaryNumericWordEvenBlock_pairs
    (word : List ℕ)
    (heven : word.length % 2 = 0)
    (records : List (NumericWeightedEdge P.K))
    (hoff : EdgeListOffDiagonal records) :
    (ordinaryNumericWordEvenBlock word heven records hoff).pairs =
      word.length / 2 := rfl

private theorem ordinaryNumericWordEvenBlock_cell_of_eq
    (word : List ℕ)
    (heven : word.length % 2 = 0)
    (records : List (NumericWeightedEdge P.K))
    (hoff : EdgeListOffDiagonal records)
    (block : EvenSkewBlock P.K)
    (hblock : block =
      ordinaryNumericWordEvenBlock word heven records hoff)
    (i j : Fin (2 * block.pairs)) :
    block.matrix i j =
      numericSkewCell
        (word.get (Fin.cast (by
            rw [hblock, ordinaryNumericWordEvenBlock_pairs]
            omega : 2 * block.pairs = word.length) i),
         word.get (Fin.cast (by
            rw [hblock, ordinaryNumericWordEvenBlock_pairs]
            omega : 2 * block.pairs = word.length) j))
        records := by
  cases hblock
  rfl

/-- The even-block family is indexed by exactly the source words from
which it was made. This relation keeps empty vertex words in place. -/
theorem ordinaryNumericEvenWords_blockRelation
    (words : List (List ℕ))
    (heven : ∀ word ∈ words, word.length % 2 = 0)
    (records : List (NumericWeightedEdge P.K))
    (hoff : EdgeListOffDiagonal records) :
    List.Forall₂
      (fun word block => ∃ h : word.length % 2 = 0,
        block = ordinaryNumericWordEvenBlock word h records hoff)
      words
      (words.pmap
        (fun word hword =>
          ordinaryNumericWordEvenBlock word hword records hoff)
        heven) := by
  induction words with
  | nil => exact List.Forall₂.nil
  | cons word rest ih =>
      have hword : word.length % 2 = 0 :=
        heven word (by simp)
      have hrest : ∀ other ∈ rest, other.length % 2 = 0 := by
        intro other hother
        exact heven other (by simp [hother])
      simp only [List.pmap_cons]
      exact List.Forall₂.cons ⟨hword, rfl⟩ (ih hrest)

/-- The paired local word and skew block have identical mode counts. -/
theorem ordinaryNumericEvenWords_lengthRelation
    (words : List (List ℕ))
    (heven : ∀ word ∈ words, word.length % 2 = 0)
    (records : List (NumericWeightedEdge P.K))
    (hoff : EdgeListOffDiagonal records) :
    List.Forall₂
      (fun word block => 2 * block.pairs = word.length)
      words
      (words.pmap
        (fun word hword =>
          ordinaryNumericWordEvenBlock word hword records hoff)
        heven) := by
  have hrel := ordinaryNumericEvenWords_blockRelation
    words heven records hoff
  exact List.Forall₂.imp (fun word block hword => by
    obtain ⟨hevenWord, rfl⟩ := hword
    simp only [ordinaryNumericWordEvenBlock_pairs]
    omega) hrel

/-- The actual ordered numeric vertex blocks for any assignment
whose filtered source-paid words are even. The witness is local
parity only; no chart coefficient is required to be nonzero. -/
noncomputable def ordinaryFilteredEvenBlockFamilyOfEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    List (EvenSkewBlock P.K) := by
  let records :=
    ((planeInputOrdinarySignedSparseDataProgram
      tables signing).run input).2.1
  have hoff : EdgeListOffDiagonal records := by
    obtain ⟨_, _, hlocal, _⟩ :=
      planeInputOrdinarySignedSparseDataProgram_certified
        tables signing input
    exact hlocal
  exact (ordinaryFilteredPlacedModeBlocks
    tables input.val assignment).pmap
      (fun word hword =>
        ordinaryNumericWordEvenBlock word hword records hoff)
      heven

/-- Each generalized block is the even skew realization of the
corresponding exact filtered source-paid numeric word. -/
theorem ordinaryFilteredEvenBlockFamilyOfEven_blockRelation
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    List.Forall₂
      (fun word block => ∃ h : word.length % 2 = 0,
        block = ordinaryNumericWordEvenBlock word h
          ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run input).2.1
          (by
            obtain ⟨_, _, hlocal, _⟩ :=
              planeInputOrdinarySignedSparseDataProgram_certified
                tables signing input
            exact hlocal))
      (ordinaryFilteredPlacedModeBlocks
        tables input.val assignment)
      (ordinaryFilteredEvenBlockFamilyOfEven tables signing
        input assignment heven) := by
  unfold ordinaryFilteredEvenBlockFamilyOfEven
  exact ordinaryNumericEvenWords_blockRelation
    (ordinaryFilteredPlacedModeBlocks tables input.val assignment)
    heven _ _

/-- The generalized family retains the exact filtered numeric word
at each vertex, including empty blocks. -/
theorem ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    List.Forall₂
      (fun word block => 2 * block.pairs = word.length)
      (ordinaryFilteredPlacedModeBlocks tables input.val assignment)
      (ordinaryFilteredEvenBlockFamilyOfEven tables signing
        input assignment heven) := by
  unfold ordinaryFilteredEvenBlockFamilyOfEven
  exact ordinaryNumericEvenWords_lengthRelation
    (ordinaryFilteredPlacedModeBlocks tables input.val assignment)
    heven _ _

/-- The generalized family's canonical word is the actual compiler
word, independent of zero-valued chart coefficients. -/
theorem ordinaryFilteredEvenBlockFamilyOfEven_word
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    let words := ordinaryFilteredPlacedModeBlocks
      tables input.val assignment
    let blocks := ordinaryFilteredEvenBlockFamilyOfEven
      tables signing input assignment heven
    List.ofFn (fun position : Fin (2 * evenBlockFamilyPairs blocks) =>
      evenBlockFamilyWordAt words blocks
        (ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
          tables signing input assignment heven)
        (evenBlockFamilySigmaFinEquiv blocks position)) =
      (interleavedModeBlocks
        (ordinaryCompiledModeBlocks tables input.val assignment)).map
          ordinaryCompilerModeNumber := by
  exact (evenBlockFamilyWordAt_flatten
    (ordinaryFilteredPlacedModeBlocks tables input.val assignment)
    (ordinaryFilteredEvenBlockFamilyOfEven tables signing
      input assignment heven)
    (ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
      tables signing input assignment heven)).trans
        (ordinaryFilteredPlacedModeBlocks_flatten
          tables input.val input.property.1 assignment)

/-- A generalized block's cell is the actual official sparse cell at
its two filtered numeric mode positions. -/
theorem ordinaryFilteredEvenBlockFamilyOfEven_localCell
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    let words := ordinaryFilteredPlacedModeBlocks
      tables input.val assignment
    let blocks := ordinaryFilteredEvenBlockFamilyOfEven
      tables signing input assignment heven
    let hlength := ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
      tables signing input assignment heven
    ∀ (index : Fin blocks.length)
      (i j : Fin (2 * (blocks.get index).pairs)),
      (blocks.get index).matrix i j =
        numericSkewCell
          (evenBlockFamilyWordAt words blocks hlength ⟨index, i⟩,
           evenBlockFamilyWordAt words blocks hlength ⟨index, j⟩)
          ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run input).2.1 := by
  intro words blocks hlength index i j
  let wordIndex : Fin words.length :=
    Fin.cast hlength.length_eq.symm index
  have hrel := ordinaryFilteredEvenBlockFamilyOfEven_blockRelation
    tables signing input assignment heven
  obtain ⟨hevenWord, hblock⟩ :=
    hrel.get wordIndex.isLt index.isLt
  have hoff : EdgeListOffDiagonal
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 := by
    obtain ⟨_, _, hlocal, _⟩ :=
      planeInputOrdinarySignedSparseDataProgram_certified
        tables signing input
    exact hlocal
  have hblock' :
      blocks.get index =
        ordinaryNumericWordEvenBlock (words.get wordIndex)
          hevenWord
          ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run input).2.1 hoff := by
    simpa [blocks, words, wordIndex] using hblock
  let word := words.get wordIndex
  have hsize : 2 * (blocks.get index).pairs = word.length :=
    hlength.get wordIndex.isLt index.isLt
  change (blocks.get index).matrix i j =
    numericSkewCell
      (word.get (Fin.cast hsize i),
       word.get (Fin.cast hsize j))
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1
  exact ordinaryNumericWordEvenBlock_cell_of_eq
    word hevenWord _ hoff (blocks.get index) hblock' i j

/-- Different generalized vertex blocks have zero local sparse
coupling, regardless of chart values. -/
theorem ordinaryFilteredEvenBlockFamilyOfEven_crossCell_zero
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    let words := ordinaryFilteredPlacedModeBlocks
      tables input.val assignment
    let blocks := ordinaryFilteredEvenBlockFamilyOfEven
      tables signing input assignment heven
    let hlength := ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
      tables signing input assignment heven
    ∀ (first second : Fin blocks.length)
      (_hne : first ≠ second)
      (i : Fin (2 * (blocks.get first).pairs))
      (j : Fin (2 * (blocks.get second).pairs)),
      numericSkewCell
        (evenBlockFamilyWordAt words blocks hlength ⟨first, i⟩,
         evenBlockFamilyWordAt words blocks hlength ⟨second, j⟩)
        ((planeInputOrdinarySignedSparseDataProgram
          tables signing).run input).2.1 = 0 := by
  intro words blocks hlength first second hne i j
  let firstWord : Fin words.length :=
    Fin.cast hlength.length_eq.symm first
  let secondWord : Fin words.length :=
    Fin.cast hlength.length_eq.symm second
  have hwordNe : firstWord ≠ secondWord := by
    intro h
    exact hne ((Fin.cast_injective hlength.length_eq.symm) h)
  let hraw :
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val).length = words.length := by
    simp [words, ordinaryFilteredPlacedModeBlocks]
  let firstRaw : Fin
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val).length :=
    Fin.cast hraw.symm firstWord
  let secondRaw : Fin
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val).length :=
    Fin.cast hraw.symm secondWord
  have hrawNe : firstRaw ≠ secondRaw := by
    intro h
    exact hwordNe ((Fin.cast_injective hraw.symm) h)
  have hrow :
      evenBlockFamilyWordAt words blocks hlength ⟨first, i⟩ ∈
        words.get (Fin.cast hraw firstRaw) := by
    change (words.get firstWord).get _ ∈
      words.get (Fin.cast hraw firstRaw)
    simpa [firstRaw] using
      (List.get_mem (words.get firstWord) _)
  have hcolumn :
      evenBlockFamilyWordAt words blocks hlength ⟨second, j⟩ ∈
        words.get (Fin.cast hraw secondRaw) := by
    change (words.get secondWord).get _ ∈
      words.get (Fin.cast hraw secondRaw)
    simpa [secondRaw] using
      (List.get_mem (words.get secondWord) _)
  exact ordinaryFilteredPlacedModeBlocks_crossCell_zero
    tables signing input assignment firstRaw secondRaw hrawNe
      _ _ hrow hcolumn

/-- The generalized local packet is entrywise the direct sum of its
even vertex blocks in their exact numeric source order. -/
theorem ordinaryFilteredEvenBlockFamilyOfEven_entry
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0) :
    let words := ordinaryFilteredPlacedModeBlocks
      tables input.val assignment
    let blocks := ordinaryFilteredEvenBlockFamilyOfEven
      tables signing input assignment heven
    let hlength := ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
      tables signing input assignment heven
    ∀ (p q : Σ index : Fin blocks.length,
        Fin (2 * (blocks.get index).pairs)),
      numericSkewCell
        (evenBlockFamilyWordAt words blocks hlength p,
         evenBlockFamilyWordAt words blocks hlength q)
        ((planeInputOrdinarySignedSparseDataProgram
          tables signing).run input).2.1 =
      Matrix.blockDiagonal'
        (fun index : Fin blocks.length =>
          (blocks.get index).matrix) p q := by
  intro words blocks hlength p q
  rcases p with ⟨first, i⟩
  rcases q with ⟨second, j⟩
  by_cases heq : first = second
  · subst second
    rw [Matrix.blockDiagonal'_apply_eq]
    exact (ordinaryFilteredEvenBlockFamilyOfEven_localCell
      tables signing input assignment heven first i j).symm
  · rw [Matrix.blockDiagonal'_apply_ne
      (fun index : Fin blocks.length => (blocks.get index).matrix)
      i j heq]
    exact ordinaryFilteredEvenBlockFamilyOfEven_crossCell_zero
      tables signing input assignment heven first second
        heq i j

end SymPlGH.Bridge.Gaussian
