module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompiledModeNodup
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompilerAuxiliarySizes
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryWireSignCharacter
public import SymPlGH.Algorithm.Pfaffian.GaussianPartialCupPhysicalMasks
public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalMaskCard

/-!
# Physical modes retained by an ordinary cup mask

The partial-cup expansion removes both modes of every selected
physical wire and keeps all auxiliary modes. These equalities expose
that precise support using the compiler's `2e,2e+1` numbering.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Core.Gaussian

/-- The physical wire mask of an exact binary assignment keeps
precisely the occupied wires. This uses value equality in `ZMod 2`,
so it does not infer chart support from a parity equation. -/
theorem ordinaryAssignment_occupied_iff_not_wireMask
    {e : ℕ}
    (assignment : Fin e → Fin 2)
    (mask : Finset (Fin e))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (edge : Fin e) :
    assignment edge = 1 ↔ edge ∉ mask := by
  have h := congrFun hoccupation edge
  by_cases ha : assignment edge = 1 <;>
    by_cases hm : edge ∈ mask <;>
      simp [ordinaryOccupationBits,
        ordinaryOccupationOfWireMask, ha, hm] at h ⊢

/-- Each occupied edge contributes exactly one physical mode at
each shore of the actual compiled vertex word. -/
theorem ordinaryCompiledPhysicalWord_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    (physicalModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length =
      2 * (Finset.univ.filter
        (fun edge : Fin code.edgeCount =>
          assignment edge = 1)).card := by
  rw [ordinaryCompiledModeBlocks_physicalWord]
  simp only [List.length_map, List.length_append]
  let width := ordinaryOccupiedWidth assignment
  have hleft : (sidePorts code.left).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.1, List.count_finRange]
  have hright : (sidePorts code.right).Perm
      (List.finRange code.edgeCount) := by
    apply List.perm_iff_count.mpr
    intro edge
    rw [hcode.2.2.2, List.count_finRange]
  have hleftLen :
      (leftWireModeWord width (sidePorts code.left)).length =
        ((sidePorts code.left).map width).sum := by
    simp [leftWireModeWord, leftWireModeBlock,
      wireModeBlock, List.length_flatMap]
  have hrightLen :
      (rightWireModeWord width (sidePorts code.right)).length =
        ((sidePorts code.right).map width).sum := by
    simp [rightWireModeWord, rightWireModeBlock,
      wireModeBlock, List.length_flatMap]
  rw [hleftLen, hrightLen,
    (hleft.map width).sum_eq,
    (hright.map width).sum_eq]
  simp only [List.finRange, List.map_ofFn,
    List.sum_ofFn]
  change (∑ edge, ordinaryOccupiedWidth assignment edge) +
    (∑ edge, ordinaryOccupiedWidth assignment edge) = _
  have hcount :
      (∑ edge, ordinaryOccupiedWidth assignment edge) =
        (Finset.univ.filter
          (fun edge : Fin code.edgeCount =>
            assignment edge = 1)).card := by
    simp [ordinaryOccupiedWidth]
  rw [hcount]
  omega

/-- The complementary principal set has two modes for every
unselected physical pair and every forced auxiliary pair. -/
theorem ordinaryPrincipalModeSupport_card
    {physicalPairs auxiliaryPairs : ℕ}
    (mask : Finset (Fin physicalPairs)) :
    (canonicalFockModesOutsideMask
      (physicalMaskEmbedding
        (auxiliaryPairs := auxiliaryPairs) mask)).card =
      2 * ((physicalPairs - mask.card) + auxiliaryPairs) := by
  rw [canonicalFockModesOutsideMask_card_twice]
  have hcard :
      Fintype.card
        {pair : Fin (physicalPairs + auxiliaryPairs) //
          pair ∉ physicalMaskEmbedding
            (auxiliaryPairs := auxiliaryPairs) mask} =
        physicalPairs + auxiliaryPairs - mask.card := by
    let s : Finset (Fin (physicalPairs + auxiliaryPairs)) :=
      physicalMaskEmbedding
        (auxiliaryPairs := auxiliaryPairs) mask
    change Fintype.card {pair : Fin _ // pair ∉ s} = _
    rw [Fintype.card_subtype]
    have hf : (Finset.univ.filter (fun pair => pair ∉ s)) =
        sᶜ := by ext pair; simp
    rw [hf, Finset.card_compl]
    simp [s, physicalMaskEmbedding]
  rw [hcard]
  have hle : mask.card ≤ physicalPairs := by
    simpa using Finset.card_le_univ mask
  omega

end SymPlGH.Bridge.Gaussian
