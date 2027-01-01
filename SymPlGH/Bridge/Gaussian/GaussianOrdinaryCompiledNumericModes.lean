module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalModeSupport

/-!
# Numeric labels of ordinary compiled modes

The compiler puts the left and right physical modes of edge `e` at
`2e` and `2e+1`, followed by a contiguous auxiliary suffix. These
lemmas show that the same numeric map is injective on the semantic
vertex mode word. This is needed before an order equivalence with
the complementary principal matrix can be constructed.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian

/-- The numeric label of a compiled mode: `2e` or `2e + 1` for a physical mode, a shifted number
    for an auxiliary one. -/
def ordinaryCompilerModeNumber {e : ℕ} :
    EdgeModeLetter e ⊕ ℕ → ℕ
  | .inl letter =>
      2 * letter.1.val + if letter.2.2 then 1 else 0
  | .inr auxiliary => 2 * e + auxiliary

/-- The numeric compiler map is injective on the actual split
physical/auxiliary mode word, including zero-auxiliary palettes. -/
theorem ordinaryCompiledSplitNumbers_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    ((physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) ++
      auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment)).map
          ordinaryCompilerModeNumber).Nodup := by
  let physical := physicalModeBlocks
    (ordinaryCompiledModeBlocks tables code assignment)
  let auxiliary := auxiliaryModeBlocks
    (ordinaryCompiledModeBlocks tables code assignment)
  have hsplit : (physical ++ auxiliary).Nodup :=
    ordinaryCompiled_splitWord_nodup
      tables code hcode assignment
  apply hsplit.map_on
  intro first hfirst second hsecond heq
  rcases List.mem_append.mp hfirst with hfp | hfa <;>
    rcases List.mem_append.mp hsecond with hsp | hsa
  · change first ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hfp
    change second ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hsp
    rw [ordinaryCompiledModeBlocks_physicalWord] at hfp hsp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsp
    rcases f with ⟨ef, mf, rf⟩
    rcases s with ⟨es, ms, rs⟩
    have hmf := mem_wireModeWords_mode_bound
      (ordinaryOccupiedWidth assignment)
        (sidePorts code.left) (sidePorts code.right)
        (ef, mf, rf) hf
    have hms := mem_wireModeWords_mode_bound
      (ordinaryOccupiedWidth assignment)
        (sidePorts code.left) (sidePorts code.right)
        (es, ms, rs) hs
    change mf < ordinaryOccupiedWidth assignment ef at hmf
    change ms < ordinaryOccupiedWidth assignment es at hms
    have hmf0 : mf = 0 := by
      unfold ordinaryOccupiedWidth at hmf
      split_ifs at hmf <;> omega
    have hms0 : ms = 0 := by
      unfold ordinaryOccupiedWidth at hms
      split_ifs at hms <;> omega
    change (2 * ef.val + if rf then 1 else 0) =
      (2 * es.val + if rs then 1 else 0) at heq
    cases rf <;> cases rs <;> simp at heq
    · have hedge : ef = es := Fin.ext (by omega)
      subst es
      rw [hmf0, hms0]
    · omega
    · omega
    · have hedge : ef = es := Fin.ext (by omega)
      subst es
      rw [hmf0, hms0]
  · change first ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hfp
    change second ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hsa
    rw [ordinaryCompiledModeBlocks_physicalWord] at hfp
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hsa
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hfp
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hsa
    rcases f with ⟨ef, mf, rf⟩
    dsimp only [ordinaryCompilerModeNumber] at heq
    have hlt := ef.isLt
    cases rf <;> simp at heq <;> omega
  · change first ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hfa
    change second ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hsp
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hfa
    rw [ordinaryCompiledModeBlocks_physicalWord] at hsp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hfa
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hsp
    rcases s with ⟨es, ms, rs⟩
    dsimp only [ordinaryCompilerModeNumber] at heq
    have hlt := es.isLt
    cases rs <;> simp at heq <;> omega
  · change first ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hfa
    change second ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hsa
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hfa hsa
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hfa
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hsa
    dsimp only [ordinaryCompilerModeNumber] at heq
    congr 1
    omega

/-- Vertex interleaving preserves the numeric injectivity, despite
changing the physical/auxiliary order and its Pfaffian sign. -/
theorem ordinaryCompiledNumericWord_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    ((interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).map
        ordinaryCompilerModeNumber).Nodup := by
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  have hperm :=
    (interleavedModeBlocks_perm_split blocks).map
      ordinaryCompilerModeNumber
  exact hperm.nodup_iff.mpr
    (ordinaryCompiledSplitNumbers_nodup
      tables code hcode assignment)

/-- Every genuine compiler mode lies in the unpadded physical and
auxiliary range, for any assignment. In particular, when the
auxiliary length is odd, the one extra matrix row is absent from
every vertex's placed mode word. -/
theorem ordinaryCompiledNumericMode_lt_unpadded
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (letter : EdgeModeLetter code.edgeCount ⊕ ℕ)
    (hletter : letter ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    ordinaryCompilerModeNumber letter <
      2 * code.edgeCount +
        ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
          code).length := by
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  have hsplit : letter ∈
      physicalModeBlocks blocks ++ auxiliaryModeBlocks blocks :=
    (interleavedModeBlocks_perm_split blocks).mem_iff.mp hletter
  rcases List.mem_append.mp hsplit with hphysical | hauxiliary
  · change letter ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hphysical
    rw [ordinaryCompiledModeBlocks_physicalWord] at hphysical
    obtain ⟨physical, _, rfl⟩ := List.mem_map.mp hphysical
    rcases physical with ⟨edge, mode, right⟩
    have hedge := edge.isLt
    cases right <;> simp [ordinaryCompilerModeNumber] <;> omega
  · change letter ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hauxiliary
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hauxiliary
    obtain ⟨auxiliary, hauxiliary, rfl⟩ :=
      List.mem_map.mp hauxiliary
    have hlt : auxiliary <
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
          code).sum := by
      simpa using hauxiliary
    have hcount := rawCodeOrdinaryAuxiliaryTokens_length_eq_counts_sum
      tables code hcode
    simp only [ordinaryCompilerModeNumber]
    omega

/-- Every actual vertex mode fits the padded sparse matrix, even on
an unsupported assignment with a dummy auxiliary mode. -/
theorem ordinaryCompiledNumericMode_lt_padded
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (letter : EdgeModeLetter code.edgeCount ⊕ ℕ)
    (hletter : letter ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    ordinaryCompilerModeNumber letter <
      2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code) := by
  have hlt := ordinaryCompiledNumericMode_lt_unpadded
    tables code hcode assignment letter hletter
  let a := ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
    code).length
  have hpair : 2 * ordinaryAuxiliaryPairCount tables code =
      a + a % 2 := by
    dsimp [ordinaryAuxiliaryPairCount, a]
    omega
  omega

/-- Every compiler vertex mode survives the principal restriction
for its Boolean occupation, without a chart-support premise. -/
theorem ordinaryCompiledNumericMode_mem_principal
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (letter : EdgeModeLetter code.edgeCount ⊕ ℕ)
    (hletter : letter ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    (⟨ordinaryCompilerModeNumber letter,
      ordinaryCompiledNumericMode_lt_padded
        tables code hcode assignment letter hletter⟩ :
      Fin (2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code))) ∈
      canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs :=
            ordinaryAuxiliaryPairCount tables code) mask) := by
  let aux := ordinaryAuxiliaryPairCount tables code
  let position : Fin (2 * (code.edgeCount + aux)) :=
    ⟨ordinaryCompilerModeNumber letter,
      ordinaryCompiledNumericMode_lt_padded
        tables code hcode assignment letter hletter⟩
  change position ∈ _
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  have hsplit : letter ∈
      physicalModeBlocks blocks ++ auxiliaryModeBlocks blocks :=
    (interleavedModeBlocks_perm_split blocks).mem_iff.mp hletter
  rcases List.mem_append.mp hsplit with hphysical | hauxiliary
  · change letter ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hphysical
    rw [ordinaryCompiledModeBlocks_physicalWord] at hphysical
    obtain ⟨physical, hwire, rfl⟩ :=
      List.mem_map.mp hphysical
    rcases physical with ⟨edge, mode, right⟩
    have hbound := mem_wireModeWords_mode_bound
      (ordinaryOccupiedWidth assignment)
        (sidePorts code.left) (sidePorts code.right)
        (edge, mode, right) hwire
    change mode < ordinaryOccupiedWidth assignment edge at hbound
    have hoccupied : assignment edge = 1 := by
      unfold ordinaryOccupiedWidth at hbound
      split_ifs at hbound with h
      · exact h
      · omega
    have hnot :=
      (ordinaryAssignment_occupied_iff_not_wireMask
        assignment mask hoccupation edge).mp hoccupied
    have hpair : canonicalPairIndex position =
        Fin.castAdd aux edge := by
      apply Fin.ext
      change (ordinaryCompilerModeNumber
        (Sum.inl (edge, mode, right))) / 2 = edge.val
      cases right with
      | false => simp [ordinaryCompilerModeNumber]
      | true =>
          simp only [ordinaryCompilerModeNumber, ite_true]
          omega
    simp only [canonicalFockModesOutsideMask,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpair]
    exact (mem_physicalMaskEmbedding_physical
      (auxiliaryPairs := aux) mask edge).not.mpr hnot
  · change letter ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hauxiliary
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hauxiliary
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hauxiliary
    apply auxiliaryMode_mem_canonicalFockModesOutsideMask
      (mask := physicalMaskEmbedding
        (auxiliaryPairs := aux) mask)
      (fun auxiliary =>
        not_mem_physicalMaskEmbedding_auxiliary mask auxiliary)
    change code.edgeCount ≤
      (2 * code.edgeCount + index) / 2
    omega

/-- A supported term has no dummy, so every printed numeric label
falls inside the actual augmented packet matrix dimension. -/
theorem ordinarySupportedNumericMode_lt
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment)
    (letter : EdgeModeLetter code.edgeCount ⊕ ℕ)
    (hletter : letter ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    ordinaryCompilerModeNumber letter <
      2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code) := by
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  have hsplit : letter ∈
      physicalModeBlocks blocks ++ auxiliaryModeBlocks blocks :=
    (interleavedModeBlocks_perm_split blocks).mem_iff.mp hletter
  rcases List.mem_append.mp hsplit with hphysical | hauxiliary
  · change letter ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hphysical
    rw [ordinaryCompiledModeBlocks_physicalWord] at hphysical
    obtain ⟨physical, _, rfl⟩ := List.mem_map.mp hphysical
    rcases physical with ⟨edge, mode, right⟩
    have hedge := edge.isLt
    cases right <;> simp [ordinaryCompilerModeNumber] <;> omega
  · change letter ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hauxiliary
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hauxiliary
    obtain ⟨auxiliary, hauxiliary, rfl⟩ :=
      List.mem_map.mp hauxiliary
    have hlt : auxiliary <
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
          code).sum := by
      simpa using hauxiliary
    have heven := ordinarySupported_auxiliaryPairCount_exact
      tables code hcode assignment hsupported
    simp only [ordinaryCompilerModeNumber]
    omega

/-- Every numeric label printed by a supported compiler term is
an actual row or column of the complementary principal matrix.
This is the inclusion half of the exact mode-order equivalence. -/
theorem ordinarySupportedNumericMode_mem_principal
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (letter : EdgeModeLetter code.edgeCount ⊕ ℕ)
    (hletter : letter ∈ interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)) :
    (⟨ordinaryCompilerModeNumber letter,
      ordinarySupportedNumericMode_lt
        tables code hcode assignment hsupported
          letter hletter⟩ :
      Fin (2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code))) ∈
      canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs :=
            ordinaryAuxiliaryPairCount tables code) mask) := by
  let aux := ordinaryAuxiliaryPairCount tables code
  let position : Fin (2 * (code.edgeCount + aux)) :=
    ⟨ordinaryCompilerModeNumber letter,
      ordinarySupportedNumericMode_lt
        tables code hcode assignment hsupported
          letter hletter⟩
  change position ∈ _
  let blocks := ordinaryCompiledModeBlocks tables code assignment
  have hsplit : letter ∈
      physicalModeBlocks blocks ++ auxiliaryModeBlocks blocks :=
    (interleavedModeBlocks_perm_split blocks).mem_iff.mp hletter
  rcases List.mem_append.mp hsplit with hphysical | hauxiliary
  · change letter ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hphysical
    rw [ordinaryCompiledModeBlocks_physicalWord] at hphysical
    obtain ⟨physical, hwire, rfl⟩ :=
      List.mem_map.mp hphysical
    rcases physical with ⟨edge, mode, right⟩
    have hbound := mem_wireModeWords_mode_bound
      (ordinaryOccupiedWidth assignment)
        (sidePorts code.left) (sidePorts code.right)
        (edge, mode, right) hwire
    change mode < ordinaryOccupiedWidth assignment edge at hbound
    have hoccupied : assignment edge = 1 := by
      unfold ordinaryOccupiedWidth at hbound
      split_ifs at hbound with h
      · exact h
      · omega
    have hnot :=
      (ordinaryAssignment_occupied_iff_not_wireMask
        assignment mask hoccupation edge).mp hoccupied
    have hpair : canonicalPairIndex position =
        Fin.castAdd aux edge := by
      apply Fin.ext
      change (ordinaryCompilerModeNumber
        (Sum.inl (edge, mode, right))) / 2 = edge.val
      cases right with
      | false => simp [ordinaryCompilerModeNumber]
      | true =>
          simp only [ordinaryCompilerModeNumber, ite_true]
          omega
    simp only [canonicalFockModesOutsideMask,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpair]
    exact (mem_physicalMaskEmbedding_physical
      (auxiliaryPairs := aux) mask edge).not.mpr hnot
  · change letter ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) at hauxiliary
    rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hauxiliary
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hauxiliary
    apply auxiliaryMode_mem_canonicalFockModesOutsideMask
      (mask := physicalMaskEmbedding
        (auxiliaryPairs := aux) mask)
      (fun auxiliary =>
        not_mem_physicalMaskEmbedding_auxiliary mask auxiliary)
    change code.edgeCount ≤
      (2 * code.edgeCount + index) / 2
    omega

end SymPlGH.Bridge.Gaussian
