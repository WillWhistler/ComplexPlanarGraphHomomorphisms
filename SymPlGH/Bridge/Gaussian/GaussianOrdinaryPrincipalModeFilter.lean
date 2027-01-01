module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalLocalCells

/-!
# Filtering the full ordinary vertex word to an occupied term

The exact sparse compiler prints one physical mode at each shore of
every edge. A Boolean term keeps both shore modes precisely when the
edge is occupied; its auxiliary modes are always retained. The
lemmas here identify that filtering operation with the
semantic compiled mode blocks, row by row.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian

/-- Whether a mode letter is kept in the occupied term: physical modes by the assignment, auxiliary
    ones always. -/
def ordinaryKeepPhysical
    {e : ℕ} (assignment : Fin e → Fin 2)
    (letter : EdgeModeLetter e ⊕ ℕ) : Bool :=
  match letter with
  | .inl physical => decide (assignment physical.1 = 1)
  | .inr _ => true

/-- A single occupied wire block is the corresponding full one-mode
block filtered by the edge's Boolean occupation bit. -/
theorem ordinaryWireModeBlock_filter_allOne
    {e : ℕ} (assignment : Fin e → Fin 2)
    (edge : Fin e) (right : Bool) :
    (wireModeBlock (ordinaryOccupiedWidth assignment)
      edge right).map
        (Sum.inl : EdgeModeLetter e → EdgeModeLetter e ⊕ ℕ) =
      ((wireModeBlock (ordinaryOccupiedWidth
        (fun _ : Fin e => (1 : Fin 2))) edge right).map
          (Sum.inl : EdgeModeLetter e →
            EdgeModeLetter e ⊕ ℕ)).filter
              (ordinaryKeepPhysical assignment) := by
  by_cases h : assignment edge = 1
  · simp [wireModeBlock, ordinaryOccupiedWidth, h,
      ordinaryKeepPhysical]
  · simp [wireModeBlock, ordinaryOccupiedWidth, h,
      ordinaryKeepPhysical]

/-- A complete public vertex's physical mode list is the full
one-mode row filtered by the same occupation bits. -/
theorem ordinaryPhysicalRow_filter_allOne
    {e : ℕ} (assignment : Fin e → Fin 2)
    (right : Bool) (ports : List (Fin e)) :
    (ports.flatMap fun edge =>
      (wireModeBlock (ordinaryOccupiedWidth assignment)
        edge right).map
          (Sum.inl : EdgeModeLetter e →
            EdgeModeLetter e ⊕ ℕ)) =
      (ports.flatMap fun edge =>
        (wireModeBlock (ordinaryOccupiedWidth
          (fun _ : Fin e => (1 : Fin 2))) edge right).map
            (Sum.inl : EdgeModeLetter e →
              EdgeModeLetter e ⊕ ℕ)).filter
                (ordinaryKeepPhysical assignment) := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
      simp only [List.flatMap_cons, List.filter_append]
      rw [ordinaryWireModeBlock_filter_allOne,
        ih]

/-- Every physical vertex row of an arbitrary term is its row in
the all-occupied compiler word filtered by the assignment. -/
theorem ordinaryCodePhysicalBlocks_filter_allOne
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    ordinaryCodePhysicalBlocks code assignment =
      (ordinaryCodePhysicalBlocks code
        (fun _ => (1 : Fin 2))).map
          (fun row => row.filter
            (ordinaryKeepPhysical assignment)) := by
  simp only [ordinaryCodePhysicalBlocks, List.map_append,
    List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro row _
  · exact ordinaryPhysicalRow_filter_allOne
      assignment false row.ports
  · exact ordinaryPhysicalRow_filter_allOne
      assignment true row.ports

/-- Filtering each physical row commutes with interleaving the
unaffected auxiliary rows. -/
private theorem ordinaryInterleavedZip_filter
    {e : ℕ} (assignment : Fin e → Fin 2)
    (physical : List (List (EdgeModeLetter e ⊕ ℕ)))
    (auxiliary : List (List ℕ)) :
    interleavedModeBlocks
      ((physical.map fun row =>
        row.filter (ordinaryKeepPhysical assignment)).zip
        (auxiliary.map fun row =>
          row.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ))) =
      (interleavedModeBlocks
        (physical.zip
          (auxiliary.map fun row =>
            row.map (Sum.inr : ℕ →
              EdgeModeLetter e ⊕ ℕ)))).filter
                (ordinaryKeepPhysical assignment) := by
  induction physical generalizing auxiliary with
  | nil => cases auxiliary <;> rfl
  | cons row rest ih =>
      cases auxiliary with
      | nil => rfl
      | cons aux remainder =>
          change
            (row.filter (ordinaryKeepPhysical assignment) ++
              aux.map Sum.inr) ++
                interleavedModeBlocks
                  ((rest.map fun next =>
                    next.filter (ordinaryKeepPhysical assignment)).zip
                    (remainder.map fun (next : List ℕ) =>
                      next.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ))) =
              ((row ++ aux.map Sum.inr) ++
                interleavedModeBlocks
                  (rest.zip (remainder.map
                    fun (next : List ℕ) =>
                      next.map (Sum.inr : ℕ → EdgeModeLetter e ⊕ ℕ)))).filter
                  (ordinaryKeepPhysical assignment)
          rw [List.filter_append, List.filter_append]
          have haux :
              (aux.map (Sum.inr : ℕ →
                EdgeModeLetter e ⊕ ℕ)).filter
                  (ordinaryKeepPhysical assignment) =
                aux.map Sum.inr := by
            simp [ordinaryKeepPhysical]
          rw [haux, ih]

/-- At the complete vertex-word level, an arbitrary term is the
all-occupied word filtered by its physical edge choices; every
auxiliary letter remains. -/
theorem ordinaryCompiledInterleaved_filter_allOne
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment) =
      (interleavedModeBlocks
        (ordinaryCompiledModeBlocks tables code
          (fun _ => (1 : Fin 2)))).filter
            (ordinaryKeepPhysical assignment) := by
  unfold ordinaryCompiledModeBlocks
  rw [ordinaryCodePhysicalBlocks_filter_allOne]
  exact ordinaryInterleavedZip_filter assignment
    (ordinaryCodePhysicalBlocks code
      (fun _ => (1 : Fin 2)))
    (ordinaryAuxiliaryRows
      ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code) 0)

/-- Numeric form of the occupation filter. The first `2e` indices
are physical shore modes; every index after them is auxiliary. -/
def ordinaryKeepNumericMode
    {e : ℕ} (assignment : Fin e → Fin 2) (number : ℕ) : Bool :=
  if h : number < 2 * e then
    decide (assignment ⟨number / 2, by omega⟩ = 1)
  else true

/-- The compiler's numeric label remembers exactly the physical edge
whose occupation bit controls a mode; auxiliary modes always pass. -/
theorem ordinaryKeepNumericMode_modeNumber
    {e : ℕ} (assignment : Fin e → Fin 2)
    (letter : EdgeModeLetter e ⊕ ℕ) :
    ordinaryKeepNumericMode assignment
      (ordinaryCompilerModeNumber letter) =
        ordinaryKeepPhysical assignment letter := by
  cases letter with
  | inl physical =>
    obtain ⟨edge, modeRight⟩ := physical
    obtain ⟨mode, right⟩ := modeRight
    cases right with
    | false =>
        have hlt : 2 * edge.val < 2 * e := by omega
        simp only [ordinaryCompilerModeNumber, Bool.false_eq_true,
          ite_false, Nat.add_zero, ordinaryKeepNumericMode,
          dite_eq_left hlt, ordinaryKeepPhysical]
        have hindex :
            (⟨(2 * edge.val) / 2, by omega⟩ : Fin e) = edge := by
          apply Fin.ext
          change (2 * edge.val) / 2 = edge.val
          omega
        rw [hindex]
    | true =>
        have hlt : 2 * edge.val + 1 < 2 * e := by omega
        simp only [ordinaryCompilerModeNumber, ite_true,
          ordinaryKeepNumericMode, dite_eq_left hlt,
          ordinaryKeepPhysical]
        have hindex :
            (⟨(2 * edge.val + 1) / 2, by omega⟩ : Fin e) = edge := by
          apply Fin.ext
          change (2 * edge.val + 1) / 2 = edge.val
          omega
        rw [hindex]
  | inr auxiliary =>
    have hge : ¬ 2 * e + auxiliary < 2 * e := by omega
    simp [ordinaryKeepNumericMode,
      ordinaryCompilerModeNumber, ordinaryKeepPhysical, hge]

/-- The left mode of an edge is kept exactly when the edge is assigned `1`. -/
@[simp] theorem ordinaryKeepNumericMode_leftIndex
    {e : ℕ} (assignment : Fin e → Fin 2)
    (edge : Fin e) :
    ordinaryKeepNumericMode assignment (2 * edge.val) =
      decide (assignment edge = 1) := by
  simpa [ordinaryCompilerModeNumber,
    ordinaryKeepPhysical] using
    (ordinaryKeepNumericMode_modeNumber assignment
      (Sum.inl (edge, 0, false)))

/-- The right mode of an edge is kept exactly when the edge is assigned `1`. -/
@[simp] theorem ordinaryKeepNumericMode_rightIndex
    {e : ℕ} (assignment : Fin e → Fin 2)
    (edge : Fin e) :
    ordinaryKeepNumericMode assignment (2 * edge.val + 1) =
      decide (assignment edge = 1) := by
  simpa [ordinaryCompilerModeNumber,
    ordinaryKeepPhysical] using
    (ordinaryKeepNumericMode_modeNumber assignment
      (Sum.inl (edge, 0, true)))

/-- Auxiliary modes are always kept. -/
@[simp] theorem ordinaryKeepNumericMode_auxIndex
    {e : ℕ} (assignment : Fin e → Fin 2)
    (auxiliary : ℕ) :
    ordinaryKeepNumericMode assignment (2 * e + auxiliary) =
      true := by
  have hge : ¬ 2 * e + auxiliary < 2 * e := by omega
  simp [ordinaryKeepNumericMode, hge]

/-- On the actual padded matrix range, the Boolean numeric filter is
exactly membership in the complementary principal row set. -/
theorem ordinaryKeepNumericMode_eq_principalMembership
    {physicalPairs auxiliaryPairs : ℕ}
    (assignment : Fin physicalPairs → Fin 2)
    (mask : Finset (Fin physicalPairs))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (number : Fin (2 * (physicalPairs + auxiliaryPairs))) :
    ordinaryKeepNumericMode assignment number.val =
      decide (number ∈ canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs := auxiliaryPairs) mask)) := by
  by_cases hphysical : number.val < 2 * physicalPairs
  · let edge : Fin physicalPairs :=
      ⟨number.val / 2, by omega⟩
    have hpair : canonicalPairIndex number =
        Fin.castAdd auxiliaryPairs edge := by
      apply Fin.ext
      rfl
    have hmem :
        number ∈ canonicalFockModesOutsideMask
          (physicalMaskEmbedding
            (auxiliaryPairs := auxiliaryPairs) mask) ↔
          edge ∉ mask := by
      simp [canonicalFockModesOutsideMask, hpair]
    have hocc := ordinaryAssignment_occupied_iff_not_wireMask
      assignment mask hoccupation edge
    by_cases hassign : assignment edge = 1
    · have hnot : edge ∉ mask := hocc.mp hassign
      simp [ordinaryKeepNumericMode, hphysical,
        edge, hmem, hassign, hnot]
    · have hin : edge ∈ mask := by
        by_contra hnot
        exact hassign (hocc.mpr hnot)
      simp [ordinaryKeepNumericMode, hphysical,
        edge, hmem, hassign, hin]
  · let auxiliary : Fin auxiliaryPairs :=
      ⟨number.val / 2 - physicalPairs, by omega⟩
    have hpair : canonicalPairIndex number =
        Fin.natAdd physicalPairs auxiliary := by
      apply Fin.ext
      change number.val / 2 =
        physicalPairs + (number.val / 2 - physicalPairs)
      omega
    have hnot : canonicalPairIndex number ∉
        physicalMaskEmbedding mask := by
      rw [hpair]
      exact not_mem_physicalMaskEmbedding_auxiliary
        mask auxiliary
    have hmem : number ∈ canonicalFockModesOutsideMask
        (physicalMaskEmbedding mask) := by
      simpa [canonicalFockModesOutsideMask] using hnot
    simp [ordinaryKeepNumericMode, hphysical, hmem]

/-- Numeric encoding commutes with filtering any compiler-letter
word by its physical occupation bits. -/
theorem ordinaryModeWord_map_filter
    {e : ℕ} (assignment : Fin e → Fin 2)
    (word : List (EdgeModeLetter e ⊕ ℕ)) :
    (word.filter (ordinaryKeepPhysical assignment)).map
      ordinaryCompilerModeNumber =
      (word.map ordinaryCompilerModeNumber).filter
        (ordinaryKeepNumericMode assignment) := by
  induction word with
  | nil => rfl
  | cons letter rest ih =>
      simp only [List.filter_cons, List.map_cons]
      rw [ordinaryKeepNumericMode_modeNumber]
      cases ordinaryKeepPhysical assignment letter <;> simp [ih]

/-- Numeric compiler mode words are obtained by filtering the
all-occupied word. This preserves the vertex-interleaved order. -/
theorem ordinaryCompiledNumericWord_filter_allOne
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).map
        ordinaryCompilerModeNumber =
      ((interleavedModeBlocks
        (ordinaryCompiledModeBlocks tables code
          (fun _ => (1 : Fin 2)))).map
            ordinaryCompilerModeNumber).filter
              (ordinaryKeepNumericMode assignment) := by
  rw [ordinaryCompiledInterleaved_filter_allOne]
  exact ordinaryModeWord_map_filter assignment _

private alias ordinaryFlattenMappedBlockNumbers := SymPlGH.Bridge.Gaussian.numericInterleavedBlocks_flatten

/-- The exact source-paid placed-block word is the all-occupied
numeric compiler word, including its interleaved auxiliary rows. -/
theorem ordinaryNumericPlacedBlocks_flatten_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    ((rawCodeOrdinaryNumericPlacedBlocks tables code).map
      NumericPlacedBlock.indices).flatten =
      (interleavedModeBlocks
        (ordinaryCompiledModeBlocks tables code
          (fun _ => (1 : Fin 2)))).map
            ordinaryCompilerModeNumber := by
  have h := congrArg List.flatten
    (rawCodeOrdinaryNumericPlacedBlocks_indices_allOne
      tables code hwell)
  exact h.trans (ordinaryFlattenMappedBlockNumbers
    (ordinaryCompiledModeBlocks tables code
      (fun _ => (1 : Fin 2))))

/-- Every supported term's numeric vertex word is the actual
source-paid placed-block mode word with unoccupied physical indices
removed. -/
theorem ordinaryCompiledNumericWord_eq_placedFilter
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).map
        ordinaryCompilerModeNumber =
      (((rawCodeOrdinaryNumericPlacedBlocks tables code).map
        NumericPlacedBlock.indices).flatten).filter
          (ordinaryKeepNumericMode assignment) := by
  rw [ordinaryCompiledNumericWord_filter_allOne,
    ← ordinaryNumericPlacedBlocks_flatten_indices tables code hwell]

end SymPlGH.Bridge.Gaussian
