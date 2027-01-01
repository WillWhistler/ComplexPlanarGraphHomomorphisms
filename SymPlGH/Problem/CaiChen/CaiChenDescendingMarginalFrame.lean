module

public import SymPlGH.Problem.CaiChen.CaiChenLocalHigherRowPacket

/-!
# One cancellation-aware descending frame step

The input contains physical frames for the already known higher row
classes and their representative vectors. The exact sum test removes
classes that vanish under one suffix summation. Union expansion frames
the lower marginal's support; dropping its final coordinate frames
the next row support. No lower marginal ray table is an input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev CaiChenDescendingMarginalFrame.ClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
open CaiChenDescendingMarginalFrame
abbrev CaiChenDescendingMarginalFrame.ClassPacket {d : ℕ} (P : Presentation d) :=
  List P.K × ClassState d

/-- Given prior-level representative class packets and physical class
frames, the costed survivor filter, union expansion and last-cell
printer form a frame of the next marginal's row support. Every
constituent frame and preservation certificate is explicit. -/
theorem descendingMarginalRowFrame_of_higherPackets
    {d n : ℕ} (P : Presentation d)
    (f : (Fin ((n + 1) + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (fun pre : Fin (n + 1) → Fin d =>
        sumLastRow P f pre ≠ 0))
    (classOf : ClassState d → Fin d)
    (packets : List (ClassPacket P))
    (hpackets : ∀ entry ∈ packets,
      entry.1 = List.ofFn (packet.vector (classOf entry.2)) ∧
      entry.2.1.length = n + 1 ∧
      (∀ row ∈ entry.2.2, row.length = n + 1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre = some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => packet.label pre = some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2))
    (hcover : ∀ (pre : Fin (n + 1) → Fin d)
        (j : Fin d), packet.label pre = some j →
      ∃ entry ∈ packets, classOf entry.2 = j)
    (markers : List Unit)
    (hlen : markers.length = n + 1) :
    let selected :=
      (survivingClassStatesProgram P).run packets
    let functionRows :=
      (unionExpandedFrameProgram d fallback operation).run
        (markers, selected)
    let rowRows :=
      (malTsevDropLastFrameProgram d).run functionRows
    MalTsevFrame
      (lastCoordinateProjection
        (fun pre : Fin (n + 1) → Fin d =>
          sumLastRow P f pre ≠ 0))
      (fun pre => List.ofFn pre ∈ rowRows) := by
  let selected :=
    (survivingClassStatesProgram P).run packets
  let relation : ClassState d →
      (Fin (n + 1) → Fin d) → Prop :=
    fun state pre => packet.label pre = some (classOf state)
  have hselected : ∀ state ∈ selected,
      state.1.length = n + 1 ∧
      (∀ row ∈ state.2, row.length = n + 1) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun pre => List.ofFn pre ∈ state.2) := by
    intro state hstate
    obtain ⟨entry, hentry, heq, _⟩ :=
      (mem_survivingClassStatesProgram_iff
        P packets state).mp hstate
    subst state
    have h := hpackets entry hentry
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2⟩
  have hsupport :
      (fun pre : Fin (n + 1) → Fin d =>
        ∃ state ∈ selected, relation state pre) =
      (fun pre => sumLastRow P f pre ≠ 0) := by
    funext pre
    apply propext
    constructor
    · rintro ⟨state, hstate, hlabel⟩
      obtain ⟨entry, hentry, heq, hsum⟩ :=
        (mem_survivingClassStatesProgram_iff
          P packets state).mp hstate
      subst state
      have hvector := (hpackets entry hentry).1
      apply (packet.sumLastRow_ne_zero_iff P f pre).2
      refine ⟨classOf entry.2, hlabel, ?_⟩
      simpa only [← List.sum_ofFn, ← hvector] using hsum
    · intro hnonzero
      obtain ⟨j, hlabel, hsum⟩ :=
        (packet.sumLastRow_ne_zero_iff P f pre).1
          hnonzero
      obtain ⟨entry, hentry, hclass⟩ :=
        hcover pre j hlabel
      have hvector := (hpackets entry hentry).1
      have hsumPhysical : entry.1.sum ≠ 0 := by
        rw [hvector, List.sum_ofFn]
        simpa only [hclass] using hsum
      have hstate : entry.2 ∈ selected :=
        (mem_survivingClassStatesProgram_iff
          P packets entry.2).2
            ⟨entry, hentry, rfl, hsumPhysical⟩
      exact ⟨entry.2, hstate, by
        simpa only [relation, hclass] using hlabel⟩
  have hunionPreserves : PreservesRelation operation
      (fun pre : Fin (n + 1) → Fin d =>
        ∃ state ∈ selected, relation state pre) := by
    rw [hsupport]
    exact hpreserves
  let functionRows :=
    (unionExpandedFrameProgram d fallback operation).run
      (markers, selected)
  have hfunctionFrame : MalTsevFrame
      (fun pre : Fin (n + 1) → Fin d =>
        sumLastRow P f pre ≠ 0)
      (fun pre => List.ofFn pre ∈ functionRows) := by
    change MalTsevFrame
      (fun pre : Fin (n + 1) → Fin d =>
        sumLastRow P f pre ≠ 0)
      (fun pre => List.ofFn pre ∈
        (unionExpandedFrameProgram d fallback operation).run
          (markers, selected))
    rw [unionExpandedFrameProgram_run]
    rw [← hsupport]
    exact unionExpandedFrameRows_isFrame fallback
      operation hmalTsev relation selected hselected
      hunionPreserves markers hlen
  have hfunctionRows : ∀ row ∈ functionRows,
      row.length = n + 1 := by
    intro row hrow
    change row ∈
      (unionExpandedFrameProgram d fallback operation).run
        (markers, selected) at hrow
    rw [unionExpandedFrameProgram_run] at hrow
    exact unionExpandedFrameRows_length fallback
      operation hmalTsev relation selected hselected
      markers hlen row hrow
  exact malTsevDropLastFrameProgram_isFrame_of_raw
    fallback (fun pre : Fin (n + 1) → Fin d =>
      sumLastRow P f pre ≠ 0)
    functionRows hfunctionRows hfunctionFrame

end SymPlGH.Problem.CaiChen
