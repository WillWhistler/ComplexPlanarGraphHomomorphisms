module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryDummyMode
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryFilteredPlacedBlocks

/-!
# Odd actual vertex blocks vanish in the ordinary principal packet

The exact placed sparse records have no coupling between a vertex's
numeric modes and its complement. The principal support meets one
vertex block in precisely its occupied filtered indices. An odd such
intersection forces every Pfaffian pairing to cross a zero cell.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open scoped Classical

variable {P : Presentation 2}

/-- Principal positions whose numeric row belongs to one actual
source-paid vertex block. -/
noncomputable def ordinaryPrincipalVertexMask
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (mask : Finset (Fin input.val.edgeCount))
    (selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length) :
    Finset (Fin (ordinaryPrincipalLocalSupport
      tables input mask).card) :=
  Finset.univ.filter fun index =>
    ((ordinaryPrincipalLocalSupport tables input mask).orderEmbOfFin
      rfl index).val ∈
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        selected).indices

/-- The size of the principal part of a vertex is exactly the size
of its numeric mode word after occupation filtering. This holds even
when the global compiler has an auxiliary dummy. -/
theorem ordinaryPrincipalVertexMask_card
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length) :
    (ordinaryPrincipalVertexMask tables input mask selected).card =
      ((((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        selected).indices).filter
          (ordinaryKeepNumericMode assignment)).length := by
  let blocks := rawCodeOrdinaryNumericPlacedBlocks tables input.val
  let block := blocks.get selected
  let support := ordinaryPrincipalLocalSupport tables input mask
  let filtered := block.indices.filter
    (ordinaryKeepNumericMode assignment)
  have hvalid := rawCodeOrdinaryNumericPlacedBlocks_valid
    tables input.val input.property.1
  have hnodup := rawCodeOrdinaryNumericPlacedBlocks_indices_nodup
    tables input.val input.property.1
  have hblockMem : block ∈ blocks := List.get_mem blocks selected
  have hblockNodup : block.indices.Nodup :=
    (List.nodup_flatten.mp hnodup).1 block.indices
      (List.mem_map.mpr ⟨block, hblockMem, rfl⟩)
  have hfilteredNodup : filtered.Nodup := hblockNodup.filter _
  have hcard :
      (ordinaryPrincipalVertexMask tables input mask selected).card =
        filtered.toFinset.card := by
    apply Finset.card_bij
      (fun index _ => (support.orderEmbOfFin rfl index).val)
    · intro index hindex
      have hblock : (support.orderEmbOfFin rfl index).val ∈
          block.indices := by
        simpa [ordinaryPrincipalVertexMask, blocks, block, support]
          using hindex
      have hsupport : support.orderEmbOfFin rfl index ∈
          canonicalFockModesOutsideMask
            (physicalMaskEmbedding
              (auxiliaryPairs :=
                ordinaryAuxiliaryPairCount tables input.val) mask) := by
        exact Finset.orderEmbOfFin_mem support rfl index
      have hkeep := ordinaryKeepNumericMode_eq_principalMembership
        assignment mask hoccupation
          (support.orderEmbOfFin rfl index)
      have hkeepTrue : ordinaryKeepNumericMode assignment
          (support.orderEmbOfFin rfl index).val = true := by
        rw [hkeep]
        simp [hsupport]
      simp only [List.mem_toFinset, filtered, List.mem_filter]
      exact ⟨hblock, hkeepTrue⟩
    · intro first hfirst second hsecond heq
      exact (support.orderEmbOfFin rfl).injective
        (Fin.ext heq)
    · intro number hnumber
      have hfiltered : number ∈ filtered := by
        simpa using hnumber
      have hparts := List.mem_filter.mp hfiltered
      have hlt := ordinaryNumericPlacedBlockIndex_lt_unpadded
        tables input.val input.property.1 block hblockMem
          number hparts.1
      have hpad : number < 2 *
          (input.val.edgeCount +
            ordinaryAuxiliaryPairCount tables input.val) := by
        let a := ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
          input.val).length
        have hpair : 2 * ordinaryAuxiliaryPairCount tables input.val =
            a + a % 2 := by
          dsimp [ordinaryAuxiliaryPairCount, a]
          omega
        omega
      let mode : Fin (2 * (input.val.edgeCount +
        ordinaryAuxiliaryPairCount tables input.val)) :=
          ⟨number, hpad⟩
      have hmode : mode ∈ support := by
        have hkeep := ordinaryKeepNumericMode_eq_principalMembership
          assignment mask hoccupation mode
        have htrue : ordinaryKeepNumericMode assignment mode.val =
            true := hparts.2
        rw [hkeep] at htrue
        exact of_decide_eq_true htrue
      let index : Fin support.card :=
        (support.orderIsoOfFin rfl).symm ⟨mode, hmode⟩
      refine ⟨index, ?_, ?_⟩
      · simp only [ordinaryPrincipalVertexMask,
          Finset.mem_filter, Finset.mem_univ, true_and]
        change (support.orderEmbOfFin rfl index).val ∈
          block.indices
        change (((support.orderIsoOfFin rfl)
          ((support.orderIsoOfFin rfl).symm ⟨mode, hmode⟩)).val).val ∈
            block.indices
        rw [(support.orderIsoOfFin rfl).apply_symm_apply]
        exact hparts.1
      · change (((support.orderIsoOfFin rfl)
          ((support.orderIsoOfFin rfl).symm ⟨mode, hmode⟩)).val).val =
            number
        rw [(support.orderIsoOfFin rfl).apply_symm_apply]
  simpa only [blocks, block, filtered] using
    hcard.trans (List.toFinset_card_of_nodup hfilteredNodup)

/-- A selected vertex has no local matrix coupling to a principal
position outside its own placed numeric block. -/
theorem ordinaryPrincipalVertexMask_cross_zero
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (mask : Finset (Fin input.val.edgeCount))
    (selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    (first second : Fin (ordinaryPrincipalLocalSupport
      tables input mask).card)
    (hfirst : first ∈ ordinaryPrincipalVertexMask
      tables input mask selected)
    (hsecond : second ∉ ordinaryPrincipalVertexMask
      tables input mask selected) :
    ordinaryPrincipalLocalMatrix tables signing input mask
      first second = 0 ∧
    ordinaryPrincipalLocalMatrix tables signing input mask
      second first = 0 := by
  let blocks := rawCodeOrdinaryNumericPlacedBlocks tables input.val
  let support := ordinaryPrincipalLocalSupport tables input mask
  have hrow : (support.orderEmbOfFin rfl first).val ∈
      (blocks.get selected).indices := by
    simpa [ordinaryPrincipalVertexMask, blocks, support]
      using hfirst
  have hcolumn : (support.orderEmbOfFin rfl second).val ∉
      (blocks.get selected).indices := by
    simpa [ordinaryPrincipalVertexMask, blocks, support]
      using hsecond
  have hvalid := rawCodeOrdinaryNumericPlacedBlocks_valid
    tables input.val input.property.1
  have hnodup := rawCodeOrdinaryNumericPlacedBlocks_indices_nodup
    tables input.val input.property.1
  constructor
  · rw [ordinaryPrincipalLocalMatrix_apply,
      planeInputOrdinarySignedSparseData_localRecords]
    exact numericPlacedBlocksCell_zero_outside_block
      blocks hvalid hnodup selected _ _ hrow hcolumn
  · rw [ordinaryPrincipalLocalMatrix_apply,
      planeInputOrdinarySignedSparseData_localRecords]
    exact numericPlacedBlocksCell_zero_into_block
      blocks hvalid hnodup selected _ _ hcolumn hrow

/-- An odd occupied vertex block kills the actual complementary
principal Pfaffian, including zero-valued chart terms. -/
theorem ordinaryPrincipalLocalPfaffian_zero_of_odd_vertex
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    (hodd : ((((rawCodeOrdinaryNumericPlacedBlocks tables
      input.val).get selected).indices).filter
        (ordinaryKeepNumericMode assignment)).length % 2 = 1) :
    pfaffian (ordinaryPrincipalLocalMatrix
      tables signing input mask) = 0 := by
  have hcard : (ordinaryPrincipalLocalSupport
      tables input mask).card =
        2 * ((input.val.edgeCount - mask.card) +
          ordinaryAuxiliaryPairCount tables input.val) := by
    exact ordinaryPrincipalModeSupport_card
      (auxiliaryPairs := ordinaryAuxiliaryPairCount tables input.val)
        mask
  apply pfaffian_zero_of_odd_closed_subset_of_card
    hcard (ordinaryPrincipalLocalMatrix tables signing input mask)
      (ordinaryPrincipalVertexMask tables input mask selected)
  · rw [ordinaryPrincipalVertexMask_card
      tables input assignment mask hoccupation selected]
    exact hodd
  · intro first second hfirst hsecond
    exact ordinaryPrincipalVertexMask_cross_zero
      tables signing input mask selected first second hfirst hsecond

end SymPlGH.Bridge.Gaussian
