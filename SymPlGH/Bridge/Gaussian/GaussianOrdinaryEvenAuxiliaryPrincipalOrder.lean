module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalOrder

/-!
# Principal mode order without chart support

When the auxiliary total is even, the compiler has no dummy mode.
Its vertex-interleaved numeric word therefore enumerates the exact
principal support for every Boolean assignment, including terms with
zero chart coefficients. This order equivalence is the basis for
proving that wrong-parity terms have zero Pfaffian.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

variable {P : Presentation 2}

/-- Cardinality of the actual vertex mode word when the auxiliary
total is even, with no chart-support hypothesis. -/
theorem ordinaryEvenAuxiliaryCompiledModeWord_card
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (heven : ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code).sum % 2 = 0)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length =
      (canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs :=
            ordinaryAuxiliaryPairCount tables code) mask)).card := by
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  let aux := ordinaryAuxiliaryPairCount tables code
  have hset : (Finset.univ.filter
      (fun edge : Fin code.edgeCount => assignment edge = 1)) =
      maskᶜ := by
    ext edge
    simpa using
      (ordinaryAssignment_occupied_iff_not_wireMask
        assignment mask hoccupation edge)
  have hphysical := ordinaryCompiledPhysicalWord_length
    tables code hcode assignment
  rw [hset, Finset.card_compl] at hphysical
  simp only [Fintype.card_fin] at hphysical
  have haux := congrArg List.length
    (ordinaryCompiledModeBlocks_auxiliaryWord
      tables code assignment)
  simp only [List.length_map, List.length_range] at haux
  have hpair := ordinaryEvenAuxiliaryPairCount_exact
    tables code hcode heven
  have hcard := ordinaryPrincipalModeSupport_card
    (auxiliaryPairs := aux) mask
  have hinterleaved :
      (interleavedModeBlocks blocks).length =
        (physicalModeBlocks blocks).length +
          (auxiliaryModeBlocks blocks).length := by
    have hperm := interleavedModeBlocks_perm_split blocks
    have h := hperm.length_eq
    simpa only [List.length_append] using h
  change (interleavedModeBlocks blocks).length = _
  rw [hinterleaved, hphysical, haux, hcard]
  omega

/-- One vertex-word position as an actual retained principal row. -/
noncomputable def ordinaryEvenAuxiliaryPrincipalModeAt
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (index : Fin (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length) :
    {mode : Fin (2 * (code.edgeCount +
      ordinaryAuxiliaryPairCount tables code)) //
      mode ∈ canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs :=
            ordinaryAuxiliaryPairCount tables code) mask)} := by
  let word := interleavedModeBlocks
    (ordinaryCompiledModeBlocks tables code assignment)
  let letter := word.get index
  have hletter : letter ∈ word := List.get_mem word index
  exact ⟨⟨ordinaryCompilerModeNumber letter,
      ordinaryCompiledNumericMode_lt_padded
        tables code hcode assignment letter hletter⟩,
    ordinaryCompiledNumericMode_mem_principal
      tables code hcode assignment mask hoccupation
        letter hletter⟩

/-- The principal mode at position `index` of the even auxiliary order has as value the compiler
    mode number of the `index`-th interleaved mode block. -/
@[simp] theorem ordinaryEvenAuxiliaryPrincipalModeAt_value
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (index : Fin (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length) :
    ((ordinaryEvenAuxiliaryPrincipalModeAt tables code hcode
      assignment mask hoccupation index).val :
      Fin (2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code))).val =
      ordinaryCompilerModeNumber
        ((interleavedModeBlocks
          (ordinaryCompiledModeBlocks tables code assignment)).get
            index) := rfl

/-- The unpadded vertex word is a bijective enumeration of the
complementary principal support. -/
noncomputable def ordinaryEvenAuxiliaryPrincipalModeEquiv
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (heven : ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code).sum % 2 = 0)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    Fin (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length ≃
      {mode : Fin (2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code)) //
        mode ∈ canonicalFockModesOutsideMask
          (physicalMaskEmbedding
            (auxiliaryPairs :=
              ordinaryAuxiliaryPairCount tables code) mask)} := by
  let word := interleavedModeBlocks
    (ordinaryCompiledModeBlocks tables code assignment)
  let support := canonicalFockModesOutsideMask
    (physicalMaskEmbedding
      (auxiliaryPairs := ordinaryAuxiliaryPairCount tables code) mask)
  let f := ordinaryEvenAuxiliaryPrincipalModeAt tables code hcode
    assignment mask hoccupation
  have hnum := ordinaryCompiledNumericWord_nodup
    tables code hcode assignment
  have hinj : Function.Injective f := by
    intro first second hsame
    have hvalues := congrArg
      (fun value : support => (value.val : Fin _).val) hsame
    change ordinaryCompilerModeNumber (word.get first) =
      ordinaryCompilerModeNumber (word.get second) at hvalues
    have hpoints :
        (word.map ordinaryCompilerModeNumber)[first.val]'(by
          simpa only [List.length_map, word] using first.isLt) =
        (word.map ordinaryCompilerModeNumber)[second.val]'(by
          simpa only [List.length_map, word] using second.isLt) := by
      simpa only [List.getElem_map,
        List.get_eq_getElem] using hvalues
    exact Fin.ext ((hnum.getElem_inj_iff).mp hpoints)
  have hcard := ordinaryEvenAuxiliaryCompiledModeWord_card
    tables code hcode assignment heven mask hoccupation
  have hcardTypes : Fintype.card (Fin word.length) =
      Fintype.card support := by
    simpa only [Fintype.card_fin,
      Fintype.card_coe] using hcard
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, hcardTypes⟩)

/-- The concrete permutation from vertex-interleaved order to the
increasing principal support order, available on every locally even
term regardless of zero chart values. -/
noncomputable def ordinaryEvenAuxiliaryVertexToPrincipalPerm
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (heven : ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code).sum % 2 = 0)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    Equiv.Perm (Fin (canonicalFockModesOutsideMask
      (physicalMaskEmbedding
        (auxiliaryPairs :=
          ordinaryAuxiliaryPairCount tables code) mask)).card) := by
  let support := canonicalFockModesOutsideMask
    (physicalMaskEmbedding
      (auxiliaryPairs := ordinaryAuxiliaryPairCount tables code) mask)
  let hcard := ordinaryEvenAuxiliaryCompiledModeWord_card
    tables code hcode assignment heven mask hoccupation
  let ordered : Fin support.card ≃ support :=
    (support.orderIsoOfFin rfl).toEquiv
  exact (finCongr hcard.symm).trans
    ((ordinaryEvenAuxiliaryPrincipalModeEquiv tables code hcode
      assignment heven mask hoccupation).trans ordered.symm)

/-- The numeric row selected by this permutation is precisely the
corresponding vertex-word letter's compiler number. -/
theorem ordinaryEvenAuxiliaryVertexToPrincipalPerm_numericValue
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (heven : ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code).sum % 2 = 0)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (index : Fin (canonicalFockModesOutsideMask
      (physicalMaskEmbedding
        (auxiliaryPairs :=
          ordinaryAuxiliaryPairCount tables code) mask)).card) :
    ((canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs :=
            ordinaryAuxiliaryPairCount tables code) mask)).orderEmbOfFin
              rfl
              (ordinaryEvenAuxiliaryVertexToPrincipalPerm
                tables code hcode assignment heven mask
                  hoccupation index)).val =
      ordinaryCompilerModeNumber
        ((interleavedModeBlocks
          (ordinaryCompiledModeBlocks tables code assignment)).get
            (finCongr
              (ordinaryEvenAuxiliaryCompiledModeWord_card
                tables code hcode assignment heven
                  mask hoccupation).symm index)) := by
  let word := interleavedModeBlocks
    (ordinaryCompiledModeBlocks tables code assignment)
  let support := canonicalFockModesOutsideMask
    (physicalMaskEmbedding
      (auxiliaryPairs := ordinaryAuxiliaryPairCount tables code) mask)
  let hcard := ordinaryEvenAuxiliaryCompiledModeWord_card
    tables code hcode assignment heven mask hoccupation
  let O := support.orderIsoOfFin rfl
  let F := ordinaryEvenAuxiliaryPrincipalModeEquiv tables code hcode
    assignment heven mask hoccupation
  let σ := ordinaryEvenAuxiliaryVertexToPrincipalPerm
    tables code hcode assignment heven mask hoccupation
  change (support.orderEmbOfFin rfl (σ index)).val = _
  rw [← Finset.coe_orderIsoOfFin_apply]
  change ((O (O.symm (F (finCongr hcard.symm index)))).val).val = _
  rw [O.apply_symm_apply]
  rfl

end SymPlGH.Bridge.Gaussian
