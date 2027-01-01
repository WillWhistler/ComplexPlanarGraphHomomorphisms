module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayClassEntries
public import SymPlGH.Problem.CaiChen.CaiChenTaggedClassPacketErasure
public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingProgram

/-!
# Descending from exact class entries of a marginal

Discard unused names and classes whose representative row sums to
zero. Union the remaining class witnesses and remove the final
coordinate. The result is a typed support frame for the next rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

/-- Descend to the next row-support frame using the current tagged
entry family and its arity markers. -/
def entryMarginalDescendWitnessProgram {d : ℕ} (P : Presentation d)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List Unit × List (SplitLocalClassEntry P)) (List Unit × List (List (Fin d)))
      (prodBitEncoding (listBitEncoding unitBitEncoding) (listBitEncoding (splitLocalClassEntryEncoding P)))
      (physicalTypeSearchSourceEncoding d) := by
  let markerBits := listBitEncoding unitBitEncoding
  let entryBits := listBitEncoding (splitLocalClassEntryEncoding P)
  let markers := projectFirst markerBits entryBits
  let survivors := (survivingClassStatesProgram P).comp
    ((taggedNonemptyPacketsProgram P).comp (projectSecond markerBits entryBits))
  let union := (unionExpandedFrameProgram d fallback operation).comp (markers.fanout survivors)
  exact (entryMarginalRowFrameProgram d).comp (markers.fanout union)

/-- The descend witness program computes the descend witness. -/
theorem entryMarginalDescendWitnessProgram_run {d : ℕ} (P : Presentation d)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (entries : List (SplitLocalClassEntry P)) :
    (entryMarginalDescendWitnessProgram P fallback operation).run (markers, entries) =
      (entryMarginalRowFrameProgram d).run
        (markers, (unionExpandedFrameProgram d fallback operation).run
          (markers, (survivingClassStatesProgram P).run ((taggedNonemptyPacketsProgram P).run entries))) := rfl

/-- The printed next witness frames the exact support of the
next marginal's nonzero rows, including cancellation before
projection. The common operation must preserve the support of
the next marginal function. -/
theorem entryMarginalDescendWitnessProgram_correct {d t : ℕ}
    (P : Presentation d) (entry : List (Fin d) → P.K) (suffix : ℕ)
    (packet : LocalHigherRowPacket P (entryMarginalFunction (t := (t + 1) + 1) entry suffix))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation
      (fun pre : Fin (t + 1) → Fin d => entryMarginalFunction entry (suffix + 1) pre ≠ 0))
    (markers : List Unit) (markerCount : markers.length = t + 1)
    (entries : List (SplitLocalClassEntry P))
    (valid : IsPhysicalHigherClassEntryFamily P (entryMarginalFunction (t := (t + 1) + 1) entry suffix)
      packet operation entries) :
    let after := (entryMarginalDescendWitnessProgram P fallback operation).run (markers, entries)
    let support := fun pre : Fin t → Fin d =>
      nonplanarRowVector (entryMarginalFunction entry (suffix + 1)) pre ≠ 0
    after.1.length = t ∧ (∀ row ∈ after.2, row.length = t) ∧
      PreservesRelation operation support ∧
      MalTsevFrame support (fun pre => List.ofFn pre ∈ after.2) := by
  let upper := entryMarginalFunction (t := (t + 1) + 1) entry suffix
  have tags (item : SplitLocalClassEntry P) (member : item ∈ entries) :
      item.2.1 = List.ofFn (packet.vector item.1) ∧ item.2.2.1.length = t + 1 ∧
        (∀ row ∈ item.2.2.2, row.length = t + 1) ∧
        (∀ row ∈ item.2.2.2, ∃ tuple : Fin (t + 1) → Fin d,
          List.ofFn tuple = row ∧ packet.label tuple = some item.1) ∧
        PreservesRelation operation (fun pre => packet.label pre = some item.1) ∧
        MalTsevFrame (fun pre => packet.label pre = some item.1)
          (fun pre => List.ofFn pre ∈ item.2.2.2) := by
    obtain ⟨vector, length, lengths, closed, frame⟩ := valid.1 item member
    refine ⟨vector, length, lengths, ?_, closed, frame⟩
    intro row present
    let tuple := malTsevRowTuple fallback (t + 1) row
    have printed : List.ofFn tuple = row := malTsevRowTuple_ofFn fallback row (lengths row present)
    exact ⟨tuple, printed, frame.subset tuple (by rw [printed]; exact present)⟩
  obtain ⟨packetsValid, covers⟩ := taggedNonemptyPackets_properties P upper packet fallback operation
    entries tags valid.2.1
  let occupied := (taggedNonemptyPacketsProgram P).run entries
  have occupiedValid := packetsValid
  have occupiedCovers := covers
  rw [← taggedNonemptyPacketsProgram_run] at occupiedValid occupiedCovers
  let className := classOfNonemptyFrameState P upper packet fallback
  have result := entryMarginalNextRowFrame_of_higherPackets P entry suffix packet fallback operation
    malTsev preserves className occupied occupiedValid occupiedCovers markers markerCount
  rw [entryMarginalDescendWitnessProgram_run]
  refine ⟨result.1, ?_, ?_, result.2⟩
  · intro row member
    simp only [entryMarginalRowFrameProgram, Program.parallel_run, malTsevDropLastFrameProgram_run] at member
    obtain ⟨full, fullIn, rfl⟩ := List.mem_map.mp member
    let survivors := (survivingClassStatesProgram P).run occupied
    let relation (state : SplitLocalClassState d) (pre : Fin (t + 1) → Fin d) :=
      packet.label pre = some (className state)
    have validSurvivor : ∀ state ∈ survivors,
        state.1.length = t + 1 ∧ (∀ row ∈ state.2, row.length = t + 1) ∧
          PreservesRelation operation (relation state) ∧
          MalTsevFrame (relation state) (fun pre => List.ofFn pre ∈ state.2) := by
      intro state member
      obtain ⟨item, tagged, rfl, _⟩ :=
        (mem_survivingClassStatesProgram_iff P occupied state).mp member
      exact (occupiedValid item tagged).2
    rw [unionExpandedFrameProgram_run] at fullIn
    have length := unionExpandedFrameRows_length fallback operation malTsev relation
      survivors validSurvivor markers markerCount full fullIn
    simp [length]
  · have supportEq :
        (fun pre : Fin t → Fin d =>
          nonplanarRowVector (entryMarginalFunction entry (suffix + 1)) pre ≠ 0) =
        lastCoordinateProjection
          (fun pre : Fin (t + 1) → Fin d => entryMarginalFunction entry (suffix + 1) pre ≠ 0) := by
      funext pre
      exact propext (nonplanarRowVector_ne_zero_iff_lastProjection _ pre)
    rw [supportEq]
    exact PreservesRelation.lastCoordinateProjection operation preserves

end SymPlGH.Problem.CaiChen
