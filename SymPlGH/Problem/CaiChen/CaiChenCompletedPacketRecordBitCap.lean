module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassEntryStructuralBitCap
public import SymPlGH.Problem.CaiChen.CaiChenOriginalRayTableSourceBitCap
public import SymPlGH.Problem.CaiChen.CaiChenUniformPacketRecord

/-!
# Direct source-relative envelope for one completed physical packet record

The record stores its original checked CSP, suffix, physical ray
table, ambient support frame, faithful type cache, and exactly `d`
tagged class entries. Every component is charged from its literal
product/list encoding. The ambient-frame row count and the table's
original-source bit cap remain explicit hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Direct word allowance for `n` markers and at most `rowCount`
finite-domain rows of length `n`. -/
def physicalClassStateBitBudget
    (d n rowCount : ℕ) : ℕ :=
  4 * (n + 1) + 1 +
    2 * (rowCount *
      (2 * (n *
        (finBitEncodingUniformBound d + 1) + 1) + 1) +
      1)

/-- The ambient support frame fits its explicit row-count budget. -/
theorem physicalClassState_size_le
    (d n rowCount : ℕ)
    (state : SplitLocalClassState d)
    (hmarkers : state.1.length = n)
    (hcount : state.2.length ≤ rowCount)
    (hrows : ∀ row ∈ state.2,
      row.length = n) :
    (splitLocalClassStateEncoding d).size state ≤
      physicalClassStateBitBudget d n rowCount := by
  let rowBits :=
    2 * (n *
      (finBitEncodingUniformBound d + 1) + 1)
  have hmarkersBits :
      (listBitEncoding unitBitEncoding).size state.1 ≤
        2 * (n + 1) := by
    have h := listBitEncoding_size_le unitBitEncoding
      state.1 0 (by intro value _; simp)
    simpa [hmarkers] using h
  have hrowBits : ∀ row ∈ state.2,
      (listBitEncoding (finBitEncoding d)).size row ≤
        rowBits := by
    intro row hmem
    simpa only [rowBits, hrows row hmem] using
      finListBitEncoding_size_le_uniformBound d row
  have hframe :
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))).size
          state.2 ≤
        2 * (rowCount * (rowBits + 1) + 1) := by
    have h := listBitEncoding_size_le
      (listBitEncoding (finBitEncoding d))
      state.2 rowBits hrowBits
    exact h.trans (by gcongr)
  simp only [splitLocalClassStateEncoding,
    prodBitEncoding_size]
  unfold physicalClassStateBitBudget
  simp only [rowBits] at hframe
  omega

private theorem natBitEncoding_size_le_self
    (value : ℕ) :
    natBitEncoding.size value ≤ value := by
  induction value with
  | zero =>
      rw [natBitEncoding_size_eq_natSize]
      decide
  | succ value ih =>
      have h := natBitEncoding_size_succ_le value
      omega

/-- The checked source, suffix, and physically bounded ray table
give a direct bit cap for their proof-erased source record. -/
theorem originalRaySource_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 =
          source.val.1.1.val.variableCount)
    (tableBits : ℕ)
    (htable :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          source.val.2 ≤ tableBits) :
    (originalRaySourceEncoding P L).size source ≤
      6 * (checkedRawCSPBitEncoding L).size
        source.val.1.1 + 3 + tableBits := by
  let S := (checkedRawCSPBitEncoding L).size
    source.val.1.1
  have hvars : source.val.1.1.val.variableCount ≤ S := by
    have hraw :=
      source.val.1.1.val.variableCount_le_complexityBitEncoding_size
    change source.val.1.1.val.variableCount ≤ S
    exact hraw
  have hsuffix : natBitEncoding.size source.val.1.2 ≤
      S := by
    have hsize := natBitEncoding_size_le_self
      source.val.1.2
    omega
  have hsourceEq :
      (originalRaySourceEncoding P L).size source =
      (rayClassTableContextEncoding P
        (prodBitEncoding
          (checkedRawCSPBitEncoding L)
          natBitEncoding)).size source.val := by
    rfl
  rw [hsourceEq]
  simp only [rayClassTableContextEncoding,
    prodBitEncoding_size]
  change
    2 * (2 * S + 1 +
      natBitEncoding.size source.val.1.2) + 1 +
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          source.val.2 ≤
      6 * S + 3 + tableBits
  omega

/-- Original-source bit allowance for one complete packet record.
The fixed domain and presentation determine every coefficient. -/
noncomputable def completedPhysicalPacketRecordBitBudget
    {d : ℕ} (P : Presentation d)
    (_L : WeightedLanguage P.K d)
    (sourceBits tableBits ambientRowsBound : ℕ) : ℕ :=
  4 * (6 * sourceBits + 3 + tableBits) +
    4 * physicalClassStateBitBudget d sourceBits
      ambientRowsBound +
    2 * physicalTypeSearchCacheBitBudget d sourceBits +
    5 +
    physicalClassEntryFamilyBitBudget d sourceBits
      (P.bitEncoding.size 0 + tableBits)

/-- Each stored field value is paid by the complete ray-table word;
the frame and cache are paid by their checked finite-domain shape.
The ambient row-count and table-bit hypotheses expose the two source
connections required by an actual completed-record constructor. -/
theorem originalMarginalPacketRecord_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (record : OriginalMarginalPacketRecord P L)
    (hcount :
      (originalMarginalPrefixArity P L
        record.1.1.val.1 + 1) +
      record.1.1.val.1.2 =
        record.1.1.val.1.1.val.variableCount)
    (tableBits : ℕ)
    (htable :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          record.1.1.val.2 ≤ tableBits)
    (hmarkers : record.1.2.1.1.length =
      originalMarginalPrefixArity P L
        record.1.1.val.1)
    (ambientRowsBound : ℕ)
    (hambientCount : record.1.2.1.2.length ≤
      ambientRowsBound)
    (hambientRows : ∀ row ∈ record.1.2.1.2,
      row.length = originalMarginalPrefixArity P L
        record.1.1.val.1)
    (support :
      (Fin (originalMarginalPrefixArity P L
        record.1.1.val.1) → Fin d) → Prop)
    (label :
      (Fin (originalMarginalPrefixArity P L
        record.1.1.val.1) → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (hcache : IsFaithfulPhysicalTypeCache support label
      record.1.2.2)
    (hentryCount : record.2.length = d)
    (hentries : ∀ entry ∈ record.2,
      entry.2.1 = List.ofFn
        (physicalRayVector P record.1.1.val.2 entry.1) ∧
      entry.2.2.1.length =
        originalMarginalPrefixArity P L
          record.1.1.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length =
          originalMarginalPrefixArity P L
            record.1.1.val.1) ∧
      entry.2.2.2.length ≤
        originalMarginalPrefixArity P L
          record.1.1.val.1 * d +
        originalMarginalPrefixArity P L
          record.1.1.val.1 * d * d) :
    (originalMarginalPacketRecordEncoding P L).size
      record ≤
    completedPhysicalPacketRecordBitBudget P L
      ((checkedRawCSPBitEncoding L).size
        record.1.1.val.1.1) tableBits
          ambientRowsBound := by
  let n := originalMarginalPrefixArity P L
    record.1.1.val.1
  let S := (checkedRawCSPBitEncoding L).size
    record.1.1.val.1.1
  have hvars : record.1.1.val.1.1.val.variableCount ≤
      S := by
    have hraw :=
      record.1.1.val.1.1.val.variableCount_le_complexityBitEncoding_size
    change record.1.1.val.1.1.val.variableCount ≤ S
    exact hraw
  have hn : n ≤ S := by omega
  have hray :
      (originalRaySourceEncoding P L).size
        record.1.1 ≤ 6 * S + 3 + tableBits :=
    originalRaySource_size_le_source P L record.1.1
      hcount tableBits htable
  have hstate :
      (splitLocalClassStateEncoding d).size
        record.1.2.1 ≤
      physicalClassStateBitBudget d n
        ambientRowsBound :=
    physicalClassState_size_le d n
      ambientRowsBound record.1.2.1
      hmarkers hambientCount hambientRows
  have hcacheBits :
      (splitLocalClassCacheEncoding d).size
        record.1.2.2 ≤
      physicalTypeSearchCacheBitBudget d n := by
    exact faithfulPhysicalTypeCache_size_le
      support label hpartition record.1.2.2 hcache
  have hentryBits :
      (listBitEncoding
        (splitLocalClassEntryEncoding P)).size
          record.2 ≤
      physicalClassEntryFamilyBitBudget d n
        (P.bitEncoding.size 0 + tableBits) := by
    apply physicalClassEntryFamily_size_le P n
      (P.bitEncoding.size 0 + tableBits)
      record.2 hentryCount
    intro entry hmem
    obtain ⟨hvector, hmarker, hrows, hrowCount⟩ :=
      hentries entry hmem
    refine ⟨?_, ?_, hmarker, hrows, hrowCount⟩
    · rw [hvector]
      exact List.length_ofFn
    · intro value hvalue
      rw [hvector] at hvalue
      have hbound :=
        physicalRayVector_fieldSize_le_tableWord
          P L record.1.1 entry.1 value hvalue
      omega
  have hstateMono :
      physicalClassStateBitBudget d n
        ambientRowsBound ≤
      physicalClassStateBitBudget d S
        ambientRowsBound := by
    unfold physicalClassStateBitBudget
    gcongr
  have hcacheMono :
      physicalTypeSearchCacheBitBudget d n ≤
      physicalTypeSearchCacheBitBudget d S := by
    unfold physicalTypeSearchCacheBitBudget
    gcongr
  have hentryMono :
      physicalClassEntryFamilyBitBudget d n
        (P.bitEncoding.size 0 + tableBits) ≤
      physicalClassEntryFamilyBitBudget d S
        (P.bitEncoding.size 0 + tableBits) := by
    unfold physicalClassEntryFamilyBitBudget
      physicalClassEntryBitBudget
    dsimp only
    gcongr
  simp only [originalMarginalPacketRecordEncoding,
    originalMarginalPhysicalRecordEncoding,
    prodBitEncoding_size]
  unfold completedPhysicalPacketRecordBitBudget
  simp only [S] at hstateMono hcacheMono hentryMono
  simp only [splitLocalClassStateEncoding,
    prodBitEncoding_size] at hstate
  omega

/-- The actual completed-record printer inherits the direct bound
when its completed source has a valid support frame and faithful
cache, its ambient row count is source-paid, and its physical ray
table has the stated source-relative cap. -/
theorem completedHigherPacketRecordProgram_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar)
    (hpositive : 0 <
      originalMarginalPrefixArity P L
        retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId))
    (ambientRowsBound : ℕ)
    (hambientCount : retained.2.1.2.length ≤
      ambientRowsBound)
    (tableBits : ℕ)
    (htable :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          retained.1.val.val.2 ≤ tableBits) :
    (originalMarginalPacketRecordEncoding P L).size
      ((completedHigherPacketRecordProgram P L scalar
        fallback operation reset).run retained) ≤
    completedPhysicalPacketRecordBitBudget P L
      ((checkedRawCSPBitEncoding L).size
        retained.1.val.val.1.1) tableBits
          ambientRowsBound := by
  obtain ⟨hsource, hcache, hclosed, hroot⟩ :=
    hvalid
  obtain ⟨hcount, hscalar, hpreservesSupport,
    hmarkers, hrows, hframe⟩ := hsource
  have hpartition :=
    originalMarginalSuppliedRayLabel_typePartition_at
      P L certificate scalar fallback retained.1.val
      retained.1.property.1 retained.1.property.2
  have hprops :=
    originalMarginalHigherClassSweepProgram_at_properties
      P L certificate scalar fallback operation
      hmalTsev reset retained.1 hpositive
      hpreservesSupport retained.2.1.1 hmarkers
      retained.2.1.2 hrows hframe retained.2.2
      hcache hclosed hroot hpreservesClass
  let entries :=
    (originalMarginalHigherClassSweepProgramAt P L
      scalar fallback operation reset).run retained
  have hshape : ∀ entry ∈ entries,
      entry.2.1 = List.ofFn
        (physicalRayVector P retained.1.val.val.2
          entry.1) ∧
      entry.2.2.1.length =
        originalMarginalPrefixArity P L
          retained.1.val.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length =
          originalMarginalPrefixArity P L
            retained.1.val.val.1) ∧
      entry.2.2.2.length ≤
        originalMarginalPrefixArity P L
          retained.1.val.val.1 * d +
        originalMarginalPrefixArity P L
          retained.1.val.val.1 * d * d := by
    intro entry hmem
    obtain ⟨hvector, hmarkers', hrows', _, _, _,
      hbound⟩ := hprops.1 entry hmem
    exact ⟨hvector, hmarkers', hrows', hbound⟩
  rw [completedHigherPacketRecordProgram_run]
  exact originalMarginalPacketRecord_size_le_source
    P L ((retained.1.val, retained.2), entries)
      hcount tableBits htable hmarkers ambientRowsBound
      hambientCount
      hrows
      (OriginalMarginalRowSupported P L
        retained.1.val.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback retained.1.val)
      hpartition hcache
      (originalMarginalHigherClassSweepProgram_at_length
        P L scalar fallback operation reset retained)
      hshape

end SymPlGH.Problem.CaiChen
