module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedPrimitive
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatibleTypeSymmetry

/-!
# Compatible type of zero and nonzero contractions

The zero slice splits the selected old block into coherent singleton
pins. Unaffected blocks remain whole factors. These are the two
factor-support alternatives in Cai–Fu Definition 2.24.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- On a partition compared with itself, any factor supported in
one antipodal pair satisfies the whole-factor clause. -/
theorem caiFuFineFactorPairCompatible_self_of_support
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (block : Quotient partition)
    (alpha beta : caiFuPartitionPorts partition block → Fin 2)
    (hsupport : ∀ bits, factor block bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    CaiFuFineFactorPairCompatible partition partition
      (fun {_ _} h => h) factor block alpha beta := by
  right
  refine ⟨block, ?_, ?_, ?_⟩
  · induction block using Quotient.inductionOn with
    | _ port => rfl
  · intro other hmap
    induction other using Quotient.inductionOn with
    | _ port =>
        exact hmap
  · intro bits hvalue
    rcases hsupport bits hvalue with hα | hβ
    · left
      simpa only [caiFuFinePortToCoarsePort] using hα
    · right
      simpa only [caiFuFinePortToCoarsePort] using hβ

/-- An unaffected split factor satisfies the whole-factor clause
against any antipodal envelope of its restricted coarse factor. -/
theorem caiFuZeroPinnedSplitFactor_outside_compatible
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hother : block ≠ selected)
    (alpha beta : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        block → Fin 2)
    (hsupport : ∀ bits, coarseFactor block bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    CaiFuFineFactorPairCompatible
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed)
      (caiFuZeroPinnedSplitFactor partition removed
        selected hselected coarseFactor pinned)
      block alpha beta := by
  let fine := caiFuZeroPinnedPartition partition removed
  let coarse := caiFuRestrictedPartition partition removed
  let hcontains : ∀ {first second : {port : Port //
      port ≠ removed}}, fine.r first second →
        coarse.r first second :=
    fun {_ _} h =>
      caiFuZeroPinnedPartition_refines_restricted
        partition removed h
  let map := caiFuPartitionQuotientMap fine coarse hcontains
  have hotherOld : caiFuRestrictedQuotientMap
      partition removed block ≠
        Quotient.mk partition removed := by
    intro hsame
    exact hother
      ((caiFuRestrictedQuotientMap_injective
        partition removed) (hsame.trans hselected.symm))
  obtain ⟨wholeBlock, hmap, hunique⟩ :=
    caiFuZeroPinnedPartition_outside_whole
      partition removed block hotherOld
  subst block
  right
  refine ⟨wholeBlock, rfl, hunique, ?_⟩
  intro fineBits hvalue
  have houtsideFine : map wholeBlock ≠ selected := by
    exact hother
  let equiv := caiFuZeroPinnedOutsidePortEquiv
    partition removed selected hselected
    wholeBlock houtsideFine
  have hfactor := caiFuZeroPinnedSplitFactor_other_value
    partition removed selected hselected
    coarseFactor pinned wholeBlock houtsideFine
    fineBits
  rw [hfactor] at hvalue
  rcases hsupport
    (fun port => fineBits (equiv.symm port)) hvalue with
    hα | hβ
  · left
    funext port
    have h := congrFun hα (equiv port)
    simp only [equiv.symm_apply_apply] at h
    have hport : equiv port =
        caiFuFinePortToCoarsePort fine coarse
          hcontains wholeBlock (map wholeBlock) rfl port :=
      Subtype.ext rfl
    simpa only [hport] using h
  · right
    funext port
    have h := congrFun hβ (equiv port)
    simp only [equiv.symm_apply_apply] at h
    have hport : equiv port =
        caiFuFinePortToCoarsePort fine coarse
          hcontains wholeBlock (map wholeBlock) rfl port :=
      Subtype.ext rfl
    simpa only [hport] using h

/-- Local factor compatibility on each restricted block transports
to the actual pairwise common partition of the split and restricted
primitive presentations. The containment witnesses are quantified
before rewriting the equal setoids, so dependent proof arguments do
not obstruct the transport. -/
theorem caiFuZeroPinnedFactorPairCompatible_of_local
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port) (removed : Port)
    (fineFactor : (block : Quotient
      (caiFuZeroPinnedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuZeroPinnedPartition partition removed)
          block → Fin 2) → K)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (hlocal : ∀ block : Quotient
      (caiFuRestrictedPartition partition removed),
      ∃ alpha beta : caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2,
        (∀ port, alpha port ≠ beta port) ∧
        CaiFuFineFactorPairCompatible
          (caiFuZeroPinnedPartition partition removed)
          (caiFuRestrictedPartition partition removed)
          (caiFuZeroPinnedPartition_refines_restricted
            partition removed)
          fineFactor block alpha beta ∧
        CaiFuFineFactorPairCompatible
          (caiFuRestrictedPartition partition removed)
          (caiFuRestrictedPartition partition removed)
          (fun {_ _} h => h)
          coarseFactor block alpha beta) :
    CaiFuPrimitiveFactorPairCompatible
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_compatible_restricted
        partition removed)
      fineFactor coarseFactor := by
  let fine := caiFuZeroPinnedPartition partition removed
  let coarse := caiFuRestrictedPartition partition removed
  let Family : Setoid {port : Port // port ≠ removed} → Prop :=
    fun common =>
      ∀ (hf : ∀ {a b : {port : Port // port ≠ removed}},
          fine.r a b → common.r a b)
        (hc : ∀ {a b : {port : Port // port ≠ removed}},
          coarse.r a b → common.r a b)
        (block : Quotient common),
        ∃ alpha beta : caiFuPartitionPorts common block → Fin 2,
          (∀ port, alpha port ≠ beta port) ∧
          CaiFuFineFactorPairCompatible fine common hf
            fineFactor block alpha beta ∧
          CaiFuFineFactorPairCompatible coarse common hc
            coarseFactor block alpha beta
  have hbase : Family coarse := by
    intro hf hc block
    exact hlocal block
  have hcommon : Family
      (caiFuCommonTwoPrimitivePartitions fine coarse
        (caiFuZeroPinnedPartition_compatible_restricted
          partition removed)) := by
    exact (caiFuZeroPinnedPartition_common_eq_restricted
      partition removed).symm ▸ hbase
  exact hcommon
    (caiFuCommonTwo_containsFirst fine coarse
      (caiFuZeroPinnedPartition_compatible_restricted
        partition removed))
    (caiFuCommonTwo_containsSecond fine coarse
      (caiFuZeroPinnedPartition_compatible_restricted
        partition removed))

/-- The explicit split zero-weight factors and ordinary restricted
factors at any other normalized unary weight have compatible Cai–Fu
primitive type. The selected pin is one of the shared antipodal
support patterns; every outside factor remains whole. -/
theorem CaiFuPrimitivePresentation.zeroPinnedSplitFactor_pairCompatible
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hselected : caiFuRestrictedQuotientMap
      presentation.partition removed selected =
        Quotient.mk presentation.partition removed)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition
        presentation.partition removed) selected → Fin 2)
    (hpinValue : presentation.deletedFactor
      removed 0 selected pinned ≠ 0)
    (weight : K) :
    CaiFuPrimitiveFactorPairCompatible
      (caiFuZeroPinnedPartition
        presentation.partition removed)
      (caiFuRestrictedPartition
        presentation.partition removed)
      (caiFuZeroPinnedPartition_compatible_restricted
        presentation.partition removed)
      (caiFuZeroPinnedSplitFactor
        presentation.partition removed selected hselected
        (presentation.deletedFactor removed 0) pinned)
      (presentation.deletedFactor removed weight) := by
  apply caiFuZeroPinnedFactorPairCompatible_of_local
    presentation.partition removed
    (caiFuZeroPinnedSplitFactor
      presentation.partition removed selected hselected
      (presentation.deletedFactor removed 0) pinned)
    (presentation.deletedFactor removed weight)
  intro block
  obtain ⟨alpha, beta, hantipodal,
    hzeroSupport, hweightSupport⟩ :=
    presentation.deletedFactor_pairEnvelope
      removed 0 weight block
  refine ⟨alpha, beta, hantipodal, ?_, ?_⟩
  · by_cases hblock : block = selected
    · subst block
      exact caiFuZeroPinnedSplitFactor_selected_compatible
        presentation.partition removed selected hselected
        (presentation.deletedFactor removed 0)
        pinned alpha beta
        (hzeroSupport pinned hpinValue)
    · exact caiFuZeroPinnedSplitFactor_outside_compatible
        presentation.partition removed selected hselected
        (presentation.deletedFactor removed 0)
        pinned block hblock alpha beta hzeroSupport
  · exact caiFuFineFactorPairCompatible_self_of_support
      (caiFuRestrictedPartition
        presentation.partition removed)
      (presentation.deletedFactor removed weight)
      block alpha beta hweightSupport

/-- The remaining zero-weight branch of Cai–Fu Lemma 3.4: zero
and nonzero normalized unary contractions of one primitive table
have compatible type when the selected old block has a survivor. -/
theorem CaiFuPrimitivePresentation.zero_nonzero_weights_compatible
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (weight : K) (hweight : weight ≠ 0) :
    CaiFuCompatibleType
      (caiFuDeletePortUnary table removed 0)
      (caiFuDeletePortUnary table removed weight) := by
  classical
  let selected : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed) :=
    Quotient.mk
      (caiFuRestrictedPartition
        presentation.partition removed)
      ⟨survivor, hsurvivor⟩
  have hselected : caiFuRestrictedQuotientMap
      presentation.partition removed selected =
        Quotient.mk presentation.partition removed :=
    Quotient.sound hrelated
  let hpin := presentation.selectedDeletedFactor_zero_unaryProduct
    removed survivor hsurvivor hrelated selected hselected
  let pinned := Classical.choose hpin
  have hpinValue : presentation.deletedFactor
      removed 0 selected pinned ≠ 0 :=
    (Classical.choose_spec hpin).1
  refine ⟨presentation.deletePortZero
      removed survivor hsurvivor hrelated,
    presentation.deletePort removed survivor hsurvivor
      hrelated weight hweight,
    caiFuZeroPinnedPartition_compatible_restricted
      presentation.partition removed, ?_⟩
  exact presentation.zeroPinnedSplitFactor_pairCompatible
    removed selected hselected pinned hpinValue weight

/-- Cai–Fu Lemma 3.4 at the primitive table interface: two
distinct normalized unary weights with nonzero contractions have
compatible type, including a zero or cancelling weight. -/
theorem CaiFuPrimitivePresentation.allWeights_compatibleType
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (hnonzero : ∃ bits, table bits ≠ 0)
    (removed : Port) (firstWeight secondWeight : K)
    (hdistinct : firstWeight ≠ secondWeight)
    (hfirstValue : ∃ bits,
      caiFuDeletePortUnary table removed firstWeight bits ≠ 0)
    (hsecondValue : ∃ bits,
      caiFuDeletePortUnary table removed secondWeight bits ≠ 0) :
    CaiFuCompatibleType
      (caiFuDeletePortUnary table removed firstWeight)
      (caiFuDeletePortUnary table removed secondWeight) := by
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · exact presentation.singletonBlock_weightsCompatible
      removed hsingleton firstWeight secondWeight
  · push Not at hsingleton
    obtain ⟨survivor, hrelated, hsurvivor⟩ :=
      hsingleton
    have hreverse : presentation.partition.r
        survivor removed :=
      presentation.partition.iseqv.symm hrelated
    by_cases hfirstZero : firstWeight = 0
    · subst firstWeight
      have hsecondNonzero : secondWeight ≠ 0 := by
        intro hzero
        exact hdistinct hzero.symm
      exact presentation.zero_nonzero_weights_compatible
        removed survivor hsurvivor hreverse
        secondWeight hsecondNonzero
    · by_cases hsecondZero : secondWeight = 0
      · subst secondWeight
        exact (presentation.zero_nonzero_weights_compatible
          removed survivor hsurvivor hreverse
          firstWeight hfirstZero).symm
      · exact presentation.nonzeroWeights_compatibleType
          hnonzero removed firstWeight secondWeight
          hfirstZero hsecondZero hfirstValue hsecondValue

end SymPlGH.Bridge
