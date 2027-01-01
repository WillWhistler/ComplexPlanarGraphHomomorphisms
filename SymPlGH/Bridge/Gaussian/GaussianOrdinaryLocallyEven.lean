module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalOddVertexZero
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryActualVertexChartCell
/-!
# Local parity split for the ordinary Pfaffian contraction

Every Boolean assignment either has an odd actual vertex block, in
which case its principal Pfaffian vanishes, or all actual vertex
blocks are even. The latter condition also rules out the compiler's
auxiliary dummy. This split uses only the printed matrix placement;
it does not assume that any chart coefficient is nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {P : Presentation 2}

/-- Every actual source-paid vertex has an even number of occupied
physical-plus-auxiliary modes. Zero local coefficients are allowed. -/
def OrdinaryLocallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2) : Prop :=
  ∀ selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length,
    ((((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
      selected).indices).filter
        (ordinaryKeepNumericMode assignment)).length % 2 = 0

/-- Every supported assignment is locally even. -/
theorem ordinarySupported_locallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      input.val assignment) :
    OrdinaryLocallyEven tables input assignment := by
  intro selected
  have heven := ordinaryFilteredPlacedModeBlocks_localEven
    tables input.val input.property.1 assignment hsupported
  have h := heven
    ((ordinaryFilteredPlacedModeBlocks
      tables input.val assignment).get
        (Fin.cast (by
          simp [ordinaryFilteredPlacedModeBlocks] :
          (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length =
            (ordinaryFilteredPlacedModeBlocks
              tables input.val assignment).length) selected))
    (List.get_mem _ _)
  simpa only [ordinaryFilteredPlacedModeBlocks_get] using h

/-- Without local evenness, the exact official principal Pfaffian
vanishes for the associated assignment and physical mask. -/
theorem ordinaryPrincipalLocalPfaffian_zero_of_not_locallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (hnot : ¬ OrdinaryLocallyEven tables input assignment) :
    pfaffian (ordinaryPrincipalLocalMatrix
      tables signing input mask) = 0 := by
  have hsome : ∃ selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length,
      ((((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        selected).indices).filter
          (ordinaryKeepNumericMode assignment)).length % 2 ≠ 0 := by
    simpa only [OrdinaryLocallyEven, not_forall] using hnot
  obtain ⟨selected, hne⟩ := hsome
  have hodd : ((((rawCodeOrdinaryNumericPlacedBlocks tables
      input.val).get selected).indices).filter
        (ordinaryKeepNumericMode assignment)).length % 2 = 1 := by
    omega
  exact ordinaryPrincipalLocalPfaffian_zero_of_odd_vertex
    tables signing input assignment mask hoccupation selected hodd

/-- On the same wrong-local-parity assignments, the official Holant
summand vanishes as well. This uses only the proved implication from
nonzero row coefficients to local evenness. -/
theorem ordinaryHolantSummand_zero_of_not_locallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (hnot : ¬ OrdinaryLocallyEven tables input assignment) :
    (input.val.left.map
        (rowValue P.palette.left assignment)).prod *
      (input.val.right.map
        (rowValue P.palette.right assignment)).prod = 0 := by
  by_contra hterm
  have hleftProd :
      (input.val.left.map
        (rowValue P.palette.left assignment)).prod ≠ 0 := by
    intro hz
    exact hterm (by simp [hz])
  have hrightProd :
      (input.val.right.map
        (rowValue P.palette.right assignment)).prod ≠ 0 := by
    intro hz
    exact hterm (by simp [hz])
  have hsupported : OrdinaryChartSupported (P := P)
      input.val assignment := by
    constructor
    · intro row hrow hzero
      apply hleftProd
      exact List.prod_eq_zero
        (List.mem_map.mpr ⟨row, hrow, hzero⟩)
    · intro row hrow hzero
      apply hrightProd
      exact List.prod_eq_zero
        (List.mem_map.mpr ⟨row, hrow, hzero⟩)
  exact hnot (ordinarySupported_locallyEven
    tables input assignment hsupported)

private theorem even_blocks_flatten_even
    {α : Type} (blocks : List (List α))
    (heven : ∀ block ∈ blocks, block.length % 2 = 0) :
    blocks.flatten.length % 2 = 0 := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      have hblock := heven block (by simp)
      have hrest : ∀ b ∈ rest, b.length % 2 = 0 := by
        intro b hb
        exact heven b (by simp [hb])
      have htail := ih hrest
      simp only [List.flatten_cons, List.length_append]
      omega

/-- The local-parity predicate is exactly evenness of each filtered
source-paid numeric vertex word. -/
theorem ordinaryLocallyEven_filteredBlocks
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    ∀ word ∈ ordinaryFilteredPlacedModeBlocks
      tables input.val assignment, word.length % 2 = 0 := by
  let words := ordinaryFilteredPlacedModeBlocks
    tables input.val assignment
  intro word hword
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hword
  have hlength := ordinaryFilteredPlacedModeBlocks_length
    tables input.val assignment
  let selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length :=
    Fin.cast (by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      exact hlength) index
  have h := heven selected
  have hget := ordinaryFilteredPlacedModeBlocks_get
    tables input.val assignment selected
  have hidx : Fin.cast (by
      simp [ordinaryFilteredPlacedModeBlocks] :
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length =
        (ordinaryFilteredPlacedModeBlocks
          tables input.val assignment).length) selected = index := by
    apply Fin.ext
    rfl
  rw [hidx] at hget
  rw [hget]
  exact h

/-- Local parity also gives the even block-size hypothesis used by
the semantic augmented mode-word phase theorem. -/
theorem ordinaryLocallyEven_compiledModeBlocks_localEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    ∀ block ∈ ordinaryCompiledModeBlocks
      tables input.val assignment,
      (block.1.length + block.2.length) % 2 = 0 := by
  have hwords := ordinaryLocallyEven_filteredBlocks
    tables input assignment heven
  rw [ordinaryFilteredPlacedModeBlocks_eq_semantic
    tables input.val input.property.1 assignment] at hwords
  intro block hblock
  have h := hwords ((block.1 ++ block.2).map
      ordinaryCompilerModeNumber)
    (List.mem_map.mpr ⟨block, hblock, rfl⟩)
  simpa only [List.length_map,
    List.length_append] using h

/-- Local evenness forces the total auxiliary count to be even:
physical modes occur in matched left/right pairs, so an odd
auxiliary total would require an odd vertex block. -/
theorem ordinaryLocallyEven_auxiliaryCount_even
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      input.val).sum % 2 = 0 := by
  let words := ordinaryFilteredPlacedModeBlocks
    tables input.val assignment
  have hwords : ∀ word ∈ words, word.length % 2 = 0 :=
    ordinaryLocallyEven_filteredBlocks
      tables input assignment heven
  have htotal := even_blocks_flatten_even words hwords
  have hword := ordinaryFilteredPlacedModeBlocks_flatten
    tables input.val input.property.1 assignment
  have htotal' : (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables input.val assignment)).length %
        2 = 0 := by
    rw [hword, List.length_map] at htotal
    exact htotal
  let blocks := ordinaryCompiledModeBlocks tables input.val assignment
  have hperm := interleavedModeBlocks_perm_split blocks
  have hsplit : (interleavedModeBlocks blocks).length =
      (physicalModeBlocks blocks).length +
        (auxiliaryModeBlocks blocks).length := by
    simpa only [List.length_append] using hperm.length_eq
  have hphysical := ordinaryCompiledPhysicalWord_length
    tables input.val input.property.1 assignment
  have haux := congrArg List.length
    (ordinaryCompiledModeBlocks_auxiliaryWord
      tables input.val assignment)
  simp only [List.length_map, List.length_range] at haux
  change (interleavedModeBlocks blocks).length % 2 = 0 at htotal'
  change (physicalModeBlocks blocks).length = _ at hphysical
  change (auxiliaryModeBlocks blocks).length = _ at haux
  rw [hsplit] at htotal'
  omega

end SymPlGH.Bridge.Gaussian
