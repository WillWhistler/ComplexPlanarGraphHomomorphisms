module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenVertexPfaffian
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalEvenBlockEntry

/-!
# Locally even principal matrix as an actual vertex direct sum

The source-paid vertex word enumerates every principal mode whenever
all local blocks are even. Reindexing the official local sparse
matrix by that word gives exactly the ordered direct sum of its
vertex blocks. The statement permits singular charts and zero row
coefficients.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- Under a locally even assignment, the principal local matrix at the images of auxiliary vertices
    `i` and `j` is the signed sparse skew cell of their compiled mode numbers. -/
theorem ordinaryLocallyEvenPrincipalMatrix_vertexEntry
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (i j : Fin (ordinaryPrincipalLocalSupport
      tables input mask).card) :
    let haux := ordinaryLocallyEven_auxiliaryCount_even
      tables input assignment heven
    ordinaryPrincipalLocalMatrix tables signing input mask
      (ordinaryEvenAuxiliaryVertexToPrincipalPerm
        tables input.val input.property.1 assignment haux mask
          hoccupation i)
      (ordinaryEvenAuxiliaryVertexToPrincipalPerm
        tables input.val input.property.1 assignment haux mask
          hoccupation j) =
      numericSkewCell
        (ordinaryCompilerModeNumber
          ((interleavedModeBlocks
            (ordinaryCompiledModeBlocks tables input.val assignment)).get
              (finCongr
                (ordinaryEvenAuxiliaryCompiledModeWord_card
                  tables input.val input.property.1 assignment
                    haux mask hoccupation).symm i)),
         ordinaryCompilerModeNumber
          ((interleavedModeBlocks
            (ordinaryCompiledModeBlocks tables input.val assignment)).get
              (finCongr
                (ordinaryEvenAuxiliaryCompiledModeWord_card
                  tables input.val input.property.1 assignment
                    haux mask hoccupation).symm j)))
        ((planeInputOrdinarySignedSparseDataProgram
          tables signing).run input).2.1 := by
  intro haux
  change Fin (canonicalFockModesOutsideMask
    (physicalMaskEmbedding
      (auxiliaryPairs := ordinaryAuxiliaryPairCount
        tables input.val) mask)).card at i j
  change numericSkewCell
    (((canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs := ordinaryAuxiliaryPairCount
            tables input.val) mask)).orderEmbOfFin
        rfl (ordinaryEvenAuxiliaryVertexToPrincipalPerm
          tables input.val input.property.1 assignment haux mask
            hoccupation i)).val,
     ((canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs := ordinaryAuxiliaryPairCount
            tables input.val) mask)).orderEmbOfFin
        rfl (ordinaryEvenAuxiliaryVertexToPrincipalPerm
          tables input.val input.property.1 assignment haux mask
            hoccupation j)).val)
    ((planeInputOrdinarySignedSparseDataProgram
      tables signing).run input).2.1 = _
  rw [ordinaryEvenAuxiliaryVertexToPrincipalPerm_numericValue,
    ordinaryEvenAuxiliaryVertexToPrincipalPerm_numericValue]

/-- Every entry of the reindexed official principal matrix is the
corresponding entry of the actual ordered vertex direct sum. -/
theorem ordinaryLocallyEvenPrincipalMatrix_evenBlockEntry
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    let blocks := ordinaryLocallyEvenBlockFamily tables signing
      input assignment heven
    let hdim := ordinaryLocallyEvenBlockFamily_dimension
      tables signing input assignment heven mask hoccupation
    let haux := ordinaryLocallyEven_auxiliaryCount_even
      tables input assignment heven
    ∀ i j : Fin (ordinaryPrincipalLocalSupport tables input mask).card,
      ordinaryPrincipalLocalMatrix tables signing input mask
        (ordinaryEvenAuxiliaryVertexToPrincipalPerm tables
          input.val input.property.1 assignment haux mask
            hoccupation i)
        (ordinaryEvenAuxiliaryVertexToPrincipalPerm tables
          input.val input.property.1 assignment haux mask
            hoccupation j) =
      Matrix.blockDiagonal'
        (fun index : Fin blocks.length =>
          (blocks.get index).matrix)
        (evenBlockFamilySigmaFinEquiv blocks
          (Fin.cast hdim.symm i))
        (evenBlockFamilySigmaFinEquiv blocks
          (Fin.cast hdim.symm j)) := by
  intro blocks hdim haux i j
  let words := ordinaryFilteredPlacedModeBlocks
    tables input.val assignment
  let hlength := ordinaryFilteredEvenBlockFamilyOfEven_lengthRelation
    tables signing input assignment
      (ordinaryLocallyEven_filteredBlocks
        tables input assignment heven)
  let numericWord :=
    interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables input.val assignment)
  let hcard := ordinaryEvenAuxiliaryCompiledModeWord_card
    tables input.val input.property.1 assignment haux
      mask hoccupation
  have hmode (index : Fin
      (ordinaryPrincipalLocalSupport tables input mask).card) :
      evenBlockFamilyWordAt words blocks hlength
        (evenBlockFamilySigmaFinEquiv blocks
          (Fin.cast hdim.symm index)) =
      ordinaryCompilerModeNumber
        (numericWord.get (finCongr hcard.symm index)) := by
    have hword :
        List.ofFn (fun p : Fin (2 * evenBlockFamilyPairs blocks) =>
          evenBlockFamilyWordAt words blocks hlength
            (evenBlockFamilySigmaFinEquiv blocks p)) =
        numericWord.map ordinaryCompilerModeNumber :=
      ordinaryFilteredEvenBlockFamilyOfEven_word
        tables signing input assignment
          (ordinaryLocallyEven_filteredBlocks
            tables input assignment heven)
    have hget := congrArg
      (fun word : List ℕ => word[index.val]?) hword
    have hleft :
        (List.ofFn (fun p : Fin (2 * evenBlockFamilyPairs blocks) =>
          evenBlockFamilyWordAt words blocks hlength
            (evenBlockFamilySigmaFinEquiv blocks p)))[index.val]? =
        some (evenBlockFamilyWordAt words blocks hlength
          (evenBlockFamilySigmaFinEquiv blocks
            (Fin.cast hdim.symm index))) := by
      have hfamily : index.val <
          2 * evenBlockFamilyPairs blocks := by
        rw [hdim]
        exact index.isLt
      simp [hfamily, Fin.cast]
    have htarget : index.val <
        (numericWord.map ordinaryCompilerModeNumber).length := by
      rw [List.length_map, hcard]
      exact index.isLt
    have hright :
        (numericWord.map ordinaryCompilerModeNumber)[index.val]? =
        some (ordinaryCompilerModeNumber
          (numericWord.get (finCongr hcard.symm index))) := by
      rw [List.getElem?_eq_getElem htarget]
      simp [List.get_eq_getElem, List.getElem_map,
        finCongr, Fin.cast]
    rw [hleft, hright] at hget
    exact Option.some.inj hget
  rw [ordinaryLocallyEvenPrincipalMatrix_vertexEntry
    tables signing input assignment heven mask hoccupation i j]
  rw [← hmode i, ← hmode j]
  exact ordinaryFilteredEvenBlockFamilyOfEven_entry
    tables signing input assignment
      (ordinaryLocallyEven_filteredBlocks
        tables input assignment heven)
      (evenBlockFamilySigmaFinEquiv blocks
        (Fin.cast hdim.symm i))
      (evenBlockFamilySigmaFinEquiv blocks
        (Fin.cast hdim.symm j))

private theorem locallyEven_pfaffian_finCast
    {K : Type} [Field K] {n m : ℕ}
    (h : n = m) (matrix : Matrix (Fin n) (Fin n) K) :
    pfaffian (fun i j : Fin m =>
      matrix (Fin.cast h.symm i) (Fin.cast h.symm j)) =
      pfaffian matrix := by
  cases h
  rfl

/-- For every locally even assignment, the actual official
complementary principal Pfaffian is the signed product of all actual
vertex-block Pfaffians, including zero factors. -/
theorem ordinaryLocallyEvenPrincipalPfaffian_blockProduct
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    let blocks := ordinaryLocallyEvenBlockFamily tables signing
      input assignment heven
    let haux := ordinaryLocallyEven_auxiliaryCount_even
      tables input assignment heven
    pfaffian (ordinaryPrincipalLocalMatrix
      tables signing input mask) =
      (((ordinaryEvenAuxiliaryVertexToPrincipalPerm tables
        input.val input.property.1 assignment haux mask
          hoccupation).sign : ℤ) : P.K) *
        (blocks.map fun block => pfaffian block.matrix).prod := by
  intro blocks haux
  let hdim := ordinaryLocallyEvenBlockFamily_dimension
    tables signing input assignment heven mask hoccupation
  let order : Equiv.Perm (Fin (ordinaryPrincipalLocalSupport
      tables input mask).card) :=
    ordinaryEvenAuxiliaryVertexToPrincipalPerm
      tables input.val input.property.1 assignment haux mask
        hoccupation
  let matrix := ordinaryPrincipalLocalMatrix
    tables signing input mask
  let direct : Matrix
      (Fin (2 * evenBlockFamilyPairs blocks))
      (Fin (2 * evenBlockFamilyPairs blocks)) P.K :=
    fun i j => Matrix.blockDiagonal'
      (fun index : Fin blocks.length =>
        (blocks.get index).matrix)
      (evenBlockFamilySigmaFinEquiv blocks i)
      (evenBlockFamilySigmaFinEquiv blocks j)
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ P.K).injective
  have hentry :
      (fun i j : Fin (ordinaryPrincipalLocalSupport
        tables input mask).card =>
          matrix (order i) (order j)) =
        (fun i j => direct
          (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)) := by
    funext i j
    exact ordinaryLocallyEvenPrincipalMatrix_evenBlockEntry
      tables signing input assignment heven mask hoccupation i j
  have hsign :
      (((order.sign : ℤ) : P.K) *
        ((order.sign : ℤ) : P.K)) = 1 := by
    rcases Int.units_eq_one_or order.sign with h | h <;> simp [h]
  calc
    pfaffian matrix =
        ((order.sign : ℤ) : P.K) *
          pfaffian (fun i j => matrix (order i) (order j)) := by
      rw [reindex matrix order]
      simp [← mul_assoc, hsign]
    _ = ((order.sign : ℤ) : P.K) *
          pfaffian (fun i j => direct
            (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)) := by
      rw [hentry]
    _ = ((order.sign : ℤ) : P.K) * pfaffian direct := by
      rw [locallyEven_pfaffian_finCast hdim direct]
    _ = ((order.sign : ℤ) : P.K) *
          (blocks.map fun block => pfaffian block.matrix).prod := by
      exact congrArg
        (fun value : P.K => ((order.sign : ℤ) : P.K) * value)
        (pfaffian_evenBlockFamilySigmaDiagonal blocks)

end SymPlGH.Bridge.Gaussian
