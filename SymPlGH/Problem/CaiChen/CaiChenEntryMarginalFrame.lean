module

public import SymPlGH.Problem.CaiChen.CaiChenDescendingMarginalSemanticBridge
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchBitCap

/-!
# Common-prefix frames for entry-defined marginals

A witness of the full support projects to a witness of the nonzero
terminal rows. At the next split, only higher row classes with a
nonzero coordinate sum contribute to the projected support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Problem SymPlGH.Statement SymPlGH.Complexity.Structured

/-- The typed function at one suffix depth of an entry-defined family. -/
def entryMarginalFunction {K : Type*} [CommSemiring K] {d t : ℕ}
    (entry : List (Fin d) → K) (suffix : ℕ) (tuple : Fin t → Fin d) : K :=
  suffixMarginal entry suffix (List.ofFn tuple)

/-- The entry marginal at a prefix extended by a colour is the suffix marginal of the entry weight
    at the list of the prefix followed by that colour. -/
theorem entryMarginalFunction_snoc {K : Type*} [CommSemiring K] {d t : ℕ}
    (entry : List (Fin d) → K) (suffix : ℕ) (pre : Fin t → Fin d) (colour : Fin d) :
    entryMarginalFunction entry suffix (Fin.snoc pre colour) =
      suffixMarginal entry suffix (List.ofFn pre ++ [colour]) := by
  rw [entryMarginalFunction, List.ofFn_succ']
  simp

/-- Summing out the last row of the entry marginal function with suffix `s` gives the entry
    marginal function with suffix `s + 1`. -/
theorem sumLastRow_entryMarginalFunction {d t : ℕ} (P : Presentation d)
    (entry : List (Fin d) → P.K) (suffix : ℕ) (pre : Fin t → Fin d) :
    sumLastRow P (entryMarginalFunction entry suffix) pre =
      entryMarginalFunction entry (suffix + 1) pre := by
  unfold sumLastRow
  simp_rw [entryMarginalFunction_snoc]
  rfl

/-- Drop the final marker and the final symbol in every witness row. -/
def entryMarginalRowFrameProgram (d : ℕ) :
    Program (List Unit × List (List (Fin d))) (List Unit × List (List (Fin d)))
      (physicalTypeSearchSourceEncoding d) (physicalTypeSearchSourceEncoding d) :=
  (dropLastFramedList unitBitEncoding).parallel (malTsevDropLastFrameProgram d)

/-- The physical projection frames the nonzero rows of any supported
function, including terminal entries and already summed marginals. -/
theorem entryMarginalRowFrameProgram_valid {d t : ℕ} (P : Presentation d)
    (entry : List (Fin d) → P.K) (suffix : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (fullRows : List (List (Fin d)))
    (arity : markers.length = t + 1)
    (rowArity : ∀ row ∈ fullRows, row.length = t + 1)
    (preserves : PreservesRelation operation
      (fun tuple : Fin (t + 1) → Fin d => entryMarginalFunction entry suffix tuple ≠ 0))
    (frame : MalTsevFrame
      (fun tuple : Fin (t + 1) → Fin d => entryMarginalFunction entry suffix tuple ≠ 0)
      (fun tuple => List.ofFn tuple ∈ fullRows)) :
    let rows := (entryMarginalRowFrameProgram d).run (markers, fullRows)
    let supported := fun pre : Fin t → Fin d =>
      nonplanarRowVector (entryMarginalFunction entry suffix) pre ≠ 0
    rows.1.length = t ∧ (∀ row ∈ rows.2, row.length = t) ∧
      PreservesRelation operation supported ∧
      MalTsevFrame supported (fun pre => List.ofFn pre ∈ rows.2) := by
  have supportEq :
      (fun pre : Fin t → Fin d =>
        nonplanarRowVector (entryMarginalFunction entry suffix) pre ≠ 0) =
      lastCoordinateProjection
        (fun tuple : Fin (t + 1) → Fin d => entryMarginalFunction entry suffix tuple ≠ 0) := by
    funext pre
    exact propext (nonplanarRowVector_ne_zero_iff_lastProjection _ pre)
  simp only [entryMarginalRowFrameProgram, Program.parallel_run, dropLastFramedList_run]
  rw [supportEq]
  refine ⟨by simp [arity], ?_, PreservesRelation.lastCoordinateProjection operation preserves, ?_⟩
  · intro row member
    rw [malTsevDropLastFrameProgram_run] at member
    obtain ⟨full, hfull, rfl⟩ := List.mem_map.mp member
    simp [rowArity full hfull]
  · exact malTsevDropLastFrameProgram_isFrame_of_raw fallback _ fullRows rowArity frame

/-- A descent uses the printed class frames of the preceding split,
filters them by normalized row sum, and projects the resulting
support. No lower row table or lower witness is supplied. -/
theorem entryMarginalNextRowFrame_of_higherPackets {d t : ℕ} (P : Presentation d)
    (entry : List (Fin d) → P.K) (suffix : ℕ)
    (packet : LocalHigherRowPacket P (entryMarginalFunction (t := (t + 1) + 1) entry suffix))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation
      (fun pre : Fin (t + 1) → Fin d => entryMarginalFunction entry (suffix + 1) pre ≠ 0))
    (classOf : (List Unit × List (List (Fin d))) → Fin d)
    (packets : List (List P.K × (List Unit × List (List (Fin d)))))
    (valid : ∀ item ∈ packets,
      item.1 = List.ofFn (packet.vector (classOf item.2)) ∧
      item.2.1.length = t + 1 ∧
      (∀ row ∈ item.2.2, row.length = t + 1) ∧
      PreservesRelation operation (fun pre => packet.label pre = some (classOf item.2)) ∧
      MalTsevFrame (fun pre => packet.label pre = some (classOf item.2))
        (fun pre => List.ofFn pre ∈ item.2.2))
    (covers : ∀ (pre : Fin (t + 1) → Fin d) (j : Fin d), packet.label pre = some j →
      ∃ item ∈ packets, classOf item.2 = j)
    (markers : List Unit) (arity : markers.length = t + 1) :
    let survivors := (survivingClassStatesProgram P).run packets
    let witnesses := (unionExpandedFrameProgram d fallback operation).run (markers, survivors)
    let rows := (entryMarginalRowFrameProgram d).run (markers, witnesses)
    rows.1.length = t ∧
      MalTsevFrame
        (fun pre : Fin t → Fin d =>
          nonplanarRowVector (entryMarginalFunction entry (suffix + 1)) pre ≠ 0)
        (fun pre => List.ofFn pre ∈ rows.2) := by
  have frame := descendingMarginalRowFrame_of_higherPackets P
    (entryMarginalFunction entry suffix) packet fallback operation malTsev
    (by simpa only [sumLastRow_entryMarginalFunction] using preserves)
    classOf packets valid covers markers arity
  have supportEq :
      (fun pre : Fin t → Fin d =>
        nonplanarRowVector (entryMarginalFunction entry (suffix + 1)) pre ≠ 0) =
      lastCoordinateProjection
        (fun tuple : Fin (t + 1) → Fin d => entryMarginalFunction entry (suffix + 1) tuple ≠ 0) := by
    funext pre
    exact propext (nonplanarRowVector_ne_zero_iff_lastProjection _ pre)
  simp only [entryMarginalRowFrameProgram, Program.parallel_run, dropLastFramedList_run]
  rw [supportEq]
  exact ⟨by simp [arity], by simpa only [sumLastRow_entryMarginalFunction] using frame⟩

end SymPlGH.Problem.CaiChen
