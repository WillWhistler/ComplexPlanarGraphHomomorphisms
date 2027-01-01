module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassSweep
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSelectedRepresentative
public import SymPlGH.Problem.CaiChen.CaiChenLocalHigherRowPacket

/-!
# Higher-row packet from a source-paid successor table

The row values are the original CSP's suffix marginal at the
runtime stack length. A complete table supplies physical ray vectors
and the stack-aware exact row writer supplies their numeric labels.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

theorem sourcePaidSuccessor_selected_scale
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1) → Fin d)
    (hsupport : SourcePaidSuccessorRowSupported P L fallback
      operation table.val.1 pre) :
    ∃ scale : P.K, scale ≠ 0 ∧
      ∀ colour : Fin d,
        (originalSplitMarginal P L
          (table.val.1.val.1, table.val.1.val.2.length)
          hcount) (Fin.snoc pre colour) =
          scale * physicalRayVector P table.val.2
            (suppliedRayClassLabel P
              (sourcePaidPacketStackSourceEncoding P L
                fallback operation)
              (sourcePaidSuccessorRowProgram P L fallback
                operation capConstant capExponent)
              default table pre) colour := by
  obtain ⟨scale, hscale, hcoordinate⟩ :=
    suppliedRayClassLabel_selected_physical_scale_at P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent)
      default table hrow pre hsupport
  refine ⟨scale, hscale, ?_⟩
  intro colour
  have hpoint := hcoordinate colour
  have hrowEq := originalSplitMarginal_row P L
    (table.val.1.val.1, table.val.1.val.2.length)
      hcount pre
  change originalMarginalRowValue P L
    (table.val.1.val.1, table.val.1.val.2.length) pre
      colour = _ at hpoint
  rw [hrowEq] at hpoint
  exact hpoint

/-- The complete source-paid table defines a local higher packet
for the actual original-language successor marginal. -/
noncomputable def sourcePaidSuccessorHigherPacket
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre)) :
    LocalHigherRowPacket P
      (originalSplitMarginal P L
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount) := by
  classical
  let label :
      (Fin (sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1) → Fin d) → Option (Fin d) :=
    fun pre =>
      if SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre
      then some (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table pre)
      else none
  let scale :
      (Fin (sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1) → Fin d) → P.K :=
    fun pre =>
      if h : SourcePaidSuccessorRowSupported P L fallback
          operation table.val.1 pre
      then Classical.choose (sourcePaidSuccessor_selected_scale
        P L fallback operation default capConstant
        capExponent table hcount hrow pre h)
      else 0
  refine {
    label := label
    vector := physicalRayVector P table.val.2
    scale := scale
    row_zero := ?_
    row_some := ?_
  }
  · intro pre hnone colour
    have hunsupported :
        ¬ SourcePaidSuccessorRowSupported P L fallback
          operation table.val.1 pre := by
      intro hsupport
      simp [label, hsupport] at hnone
    have hzero : sourcePaidSuccessorRowValue P L fallback
        operation table.val.1 pre = 0 := by
      by_contra hnonzero
      exact hunsupported hnonzero
    change originalMarginalRowValue P L
      (table.val.1.val.1, table.val.1.val.2.length) pre =
        0 at hzero
    rw [originalSplitMarginal_row P L
      (table.val.1.val.1, table.val.1.val.2.length)
        hcount pre] at hzero
    exact congrFun hzero colour
  · intro pre classId hsome
    have hsupport : SourcePaidSuccessorRowSupported P L
        fallback operation table.val.1 pre := by
      by_contra hunsupported
      simp [label, hunsupported] at hsome
    have hclass :
        suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback operation
            capConstant capExponent) default table pre =
        classId := by
      simpa [label, hsupport] using hsome
    have hscale := Classical.choose_spec
      (sourcePaidSuccessor_selected_scale P L fallback
        operation default capConstant capExponent table
        hcount hrow pre hsupport)
    change
      (if h : SourcePaidSuccessorRowSupported P L fallback
          operation table.val.1 pre then
        Classical.choose (sourcePaidSuccessor_selected_scale
          P L fallback operation default capConstant
          capExponent table hcount hrow pre h)
        else 0) ≠ 0 ∧ _
    simp only [dite_eq_left hsupport]
    refine ⟨hscale.1, ?_⟩
    intro colour
    simpa only [scale, dite_eq_left hsupport,
      hclass] using hscale.2 colour

/-- The higher packet labels a row with `classId` exactly when the row is supported and its
    supplied ray label is `classId`. -/
theorem sourcePaidSuccessorHigherPacket_label_iff
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1) → Fin d)
    (classId : Fin d) :
    (sourcePaidSuccessorHigherPacket P L fallback operation
      default capConstant capExponent table hcount hrow).label
        pre = some classId ↔
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre ∧
      suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table pre =
        classId := by
  classical
  by_cases hsupport : SourcePaidSuccessorRowSupported P L
    fallback operation table.val.1 pre
  · simp [sourcePaidSuccessorHigherPacket, hsupport]
  · simp [sourcePaidSuccessorHigherPacket, hsupport]

/-- Every physical representative selected by a numeric class has
the full domain width, including the default vector for unused
class names. -/
theorem sourcePaidSuccessorTable_vector_ofFn
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (classId : Fin d) :
    List.ofFn (physicalRayVector P table.val.2 classId) =
      table.val.2.getD classId.val (List.replicate d 0) := by
  obtain ⟨representatives, hphysical, _, _⟩ :=
    table.property
  rw [hphysical]
  change List.ofFn (fun colour : Fin d =>
      ((representatives.map List.ofFn).getD classId.val
        (List.replicate d 0)).getD colour.val 0) =
    (representatives.map List.ofFn).getD classId.val
      (List.replicate d 0)
  by_cases hindex : classId.val < representatives.length
  · have hmap : classId.val <
        (representatives.map List.ofFn).length := by
      simpa using hindex
    rw [List.getD_eq_getElem
      (representatives.map List.ofFn)
      (List.replicate d 0) hmap]
    simp
  · have hmap :
        (representatives.map List.ofFn).length ≤
          classId.val := by
      simpa using Nat.le_of_not_gt hindex
    rw [List.getD_eq_default
      (representatives.map List.ofFn)
      (List.replicate d 0) hmap]
    simp [List.ofFn_const]

/-- An occupied successor ray has a nonzero physical vector. -/
theorem sourcePaidSuccessorHigherPacket_vector_ne_zero_of_label
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1) → Fin d)
    (classId : Fin d)
    (hlabel :
      (sourcePaidSuccessorHigherPacket P L fallback operation
        default capConstant capExponent table hcount hrow).label
          pre = some classId) :
    (sourcePaidSuccessorHigherPacket P L fallback operation
      default capConstant capExponent table hcount hrow).vector
        classId ≠ 0 := by
  let packet := sourcePaidSuccessorHigherPacket P L fallback
    operation default capConstant capExponent table hcount
      hrow
  have hsupport : SourcePaidSuccessorRowSupported P L
      fallback operation table.val.1 pre :=
    (sourcePaidSuccessorHigherPacket_label_iff P L fallback
      operation default capConstant capExponent table hcount
      hrow pre classId).mp hlabel |>.1
  obtain ⟨_, hpacketRow⟩ :=
    packet.row_some pre classId hlabel
  intro hvectorZero
  have hrowZero :
      nonplanarRowVector
        (originalSplitMarginal P L
          (table.val.1.val.1, table.val.1.val.2.length)
          hcount) pre = 0 := by
    funext colour
    change (originalSplitMarginal P L
      (table.val.1.val.1, table.val.1.val.2.length)
      hcount) (Fin.snoc pre colour) = 0
    rw [hpacketRow colour, hvectorZero]
    simp
  have hvalueZero : sourcePaidSuccessorRowValue P L
      fallback operation table.val.1 pre = 0 := by
    change originalMarginalRowValue P L
      (table.val.1.val.1, table.val.1.val.2.length) pre = 0
    rw [originalSplitMarginal_row P L
      (table.val.1.val.1, table.val.1.val.2.length)
        hcount pre]
    exact hrowZero
  exact hsupport hvalueZero

end SymPlGH.Problem.CaiChen
