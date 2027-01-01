module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalOrderSign

/-!
# Compressed versus actual ordinary compiler mode rank

The public mode-word proof compresses away unoccupied Boolean
wires, while the sparse packet retains literal `2e,2e+1` slots.
Both rank orders agree on the occupied physical letters. This is
the remaining order comparison before using the checked word phase
as the sign of the actual principal Pfaffian permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions
open SymPlGH.Core
open SymPlGH.Core.Gaussian

/-- Occupied physical endpoints have the same relative order under
the compressed Fock rank and the compiler's actual sparse index. -/
theorem ordinaryPhysicalRanks_compare
    {e : ℕ}
    (assignment : Fin e → Fin 2)
    (first second : EdgeModeLetter e)
    (hfirst : first.2.1 <
      ordinaryOccupiedWidth assignment first.1)
    (hsecond : second.2.1 <
      ordinaryOccupiedWidth assignment second.1) :
    edgeModePhysicalRank
        (ordinaryOccupiedWidth assignment) first >
      edgeModePhysicalRank
        (ordinaryOccupiedWidth assignment) second ↔
      ordinaryCompilerModeNumber (Sum.inl first) >
        ordinaryCompilerModeNumber (Sum.inl second) := by
  rcases first with ⟨firstEdge, firstMode, firstRight⟩
  rcases second with ⟨secondEdge, secondMode, secondRight⟩
  change firstMode < ordinaryOccupiedWidth assignment firstEdge
    at hfirst
  change secondMode < ordinaryOccupiedWidth assignment secondEdge
    at hsecond
  have hfirstZero : firstMode = 0 := by
    unfold ordinaryOccupiedWidth at hfirst
    split_ifs at hfirst <;> omega
  have hsecondZero : secondMode = 0 := by
    unfold ordinaryOccupiedWidth at hsecond
    split_ifs at hsecond <;> omega
  by_cases hedge : firstEdge = secondEdge
  · subst secondEdge
    rw [hfirstZero, hsecondZero]
    change (edgeMajorPhysicalRank
        (edgeBlockPrefixOffset (ordinaryOccupiedWidth assignment))
          firstEdge 0 firstRight >
        edgeMajorPhysicalRank
          (edgeBlockPrefixOffset (ordinaryOccupiedWidth assignment))
            firstEdge 0 secondRight) ↔
      (2 * firstEdge.val + if firstRight then 1 else 0) >
        (2 * firstEdge.val + if secondRight then 1 else 0)
    cases firstRight <;> cases secondRight <;>
      simp [edgeMajorPhysicalRank]
  · have hcompressed :=
      edgeMajorPrefixRank_gt_iff_publicPairedEdgeRank_gt
        (ordinaryOccupiedWidth assignment)
        firstEdge secondEdge hedge firstMode secondMode
        hfirst hsecond firstRight secondRight
    have hactual :
        (publicPairedEdgeRank firstEdge firstRight >
            publicPairedEdgeRank secondEdge secondRight) ↔
          (ordinaryCompilerModeNumber
              (Sum.inl (firstEdge, firstMode, firstRight)) >
            ordinaryCompilerModeNumber
              (Sum.inl (secondEdge, secondMode, secondRight))) := by
      rcases lt_or_gt_of_ne hedge with hlt | hgt
      · cases firstRight <;> cases secondRight <;>
          simp [publicPairedEdgeRank,
            ordinaryCompilerModeNumber] <;> omega
      · cases firstRight <;> cases secondRight <;>
          simp [publicPairedEdgeRank,
            ordinaryCompilerModeNumber] <;> omega
    exact hcompressed.trans hactual

private theorem ordinaryCompiled_inl_mem_physical
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (letter : EdgeModeLetter code.edgeCount)
    (hletter : Sum.inl letter ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    Sum.inl letter ∈ physicalModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment) := by
  have hsplit := (interleavedModeBlocks_perm_split
    (ordinaryCompiledModeBlocks tables code assignment)).mem_iff.mp
      hletter
  rcases List.mem_append.mp hsplit with hphysical | hauxiliary
  · exact hphysical
  · rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hauxiliary
    obtain ⟨_, _, h⟩ := List.mem_map.mp hauxiliary
    cases h

private theorem ordinaryCompiled_inr_mem_auxiliary
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (index : ℕ)
    (hletter : Sum.inr index ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    Sum.inr index ∈ auxiliaryModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment) := by
  have hsplit := (interleavedModeBlocks_perm_split
    (ordinaryCompiledModeBlocks tables code assignment)).mem_iff.mp
      hletter
  rcases List.mem_append.mp hsplit with hphysical | hauxiliary
  · rw [ordinaryCompiledModeBlocks_physicalWord] at hphysical
    obtain ⟨_, _, h⟩ := List.mem_map.mp hphysical
    cases h
  · exact hauxiliary

private theorem ordinaryCompiledPhysicalLetter_bound
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (letter : EdgeModeLetter code.edgeCount)
    (hletter : Sum.inl letter ∈ physicalModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    letter.2.1 < ordinaryOccupiedWidth assignment letter.1 := by
  rw [ordinaryCompiledModeBlocks_physicalWord] at hletter
  obtain ⟨physical, hphysical, heq⟩ :=
    List.mem_map.mp hletter
  have h := Sum.inl.inj heq
  subst physical
  exact mem_wireModeWords_mode_bound
    (ordinaryOccupiedWidth assignment)
      (sidePorts code.left) (sidePorts code.right)
      letter hphysical

/-- On every pair of actual compiler letters, compressed Fock rank
and literal sparse-matrix rank induce the same strict order. -/
theorem ordinaryCompiledModeRanks_compare
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2)
    (first second : EdgeModeLetter code.edgeCount ⊕ ℕ)
    (hfirst : first ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment))
    (hsecond : second ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    ordinaryAugmentedModeRank
        (ordinaryOccupiedWidth assignment) first >
      ordinaryAugmentedModeRank
        (ordinaryOccupiedWidth assignment) second ↔
      ordinaryCompilerModeNumber first >
        ordinaryCompilerModeNumber second := by
  cases first with
  | inl first =>
      have hphysical := ordinaryCompiled_inl_mem_physical
        tables code assignment first hfirst
      cases second with
      | inl second =>
          have hphysical' := ordinaryCompiled_inl_mem_physical
            tables code assignment second hsecond
          exact ordinaryPhysicalRanks_compare assignment
            first second
            (ordinaryCompiledPhysicalLetter_bound tables code
              assignment first hphysical)
            (ordinaryCompiledPhysicalLetter_bound tables code
              assignment second hphysical')
      | inr second =>
          have hauxiliary := ordinaryCompiled_inr_mem_auxiliary
            tables code assignment second hsecond
          have hbefore :=
            ordinaryCompiledModeBlocks_physicalBeforeAuxiliary
              tables code assignment
                (Sum.inl first) hphysical
                (Sum.inr second) hauxiliary
          rcases first with ⟨edge, mode, right⟩
          have hedge := edge.isLt
          cases right <;>
            simp [ordinaryCompilerModeNumber] <;> omega
  | inr first =>
      have hauxiliary := ordinaryCompiled_inr_mem_auxiliary
        tables code assignment first hfirst
      cases second with
      | inl second =>
          have hphysical := ordinaryCompiled_inl_mem_physical
            tables code assignment second hsecond
          have hbefore :=
            ordinaryCompiledModeBlocks_physicalBeforeAuxiliary
              tables code assignment
                (Sum.inl second) hphysical
                (Sum.inr first) hauxiliary
          rcases second with ⟨edge, mode, right⟩
          have hedge := edge.isLt
          cases right <;>
            simp [ordinaryCompilerModeNumber] <;> omega
      | inr second =>
          rfl

/-- Numeric compiler indices and compressed Fock indices produce
the same inversion parity of the actual vertex mode word. -/
theorem ordinaryCompiled_numericPhase_eq_augmentedPhase
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    listOddPhase
        (fun _ : EdgeModeLetter code.edgeCount ⊕ ℕ => true)
        ordinaryCompilerModeNumber
        (interleavedModeBlocks
          (ordinaryCompiledModeBlocks tables code assignment)) =
      listOddPhase
        (fun _ : EdgeModeLetter code.edgeCount ⊕ ℕ => true)
        (ordinaryAugmentedModeRank
          (ordinaryOccupiedWidth assignment))
        (interleavedModeBlocks
          (ordinaryCompiledModeBlocks tables code assignment)) := by
  apply listOddPhase_constTrue_rank_congr
  intro first hfirst second hsecond
  exact (ordinaryCompiledModeRanks_compare
    tables code assignment first second hfirst hsecond).symm

end SymPlGH.Bridge.Gaussian
