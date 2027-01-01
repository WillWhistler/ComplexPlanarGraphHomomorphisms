module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocksProgram
public import SymPlGH.Algorithm.BlockProductFrameProgram
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# The start frame of the prefix witness

See Lemma 17.26
and Lemma 12.8.

* **The blocks of all tuples** (`fullBlocks`): every coordinate alone, with every value. They partition the
  coordinates (`partition_fullBlocks`), and every tuple lies in their product (`blockRel_fullBlocks`).
* **The start frame as a program** (`startFullProg`): from the group codes, one coordinate marker per reader of the
  groups (`readerMarkersProg`), and the frame of the product of the blocks of all tuples on these coordinates. It is a
  frame of all tuples of tags (`startFullProg_for`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.BlockFrame SymPlGH.Record

section Full

variable {d : ℕ} [NeZero d]

/-- **The blocks of all tuples** on `n` coordinates: every coordinate alone, with every value. -/
def fullBlocks (n : ℕ) : List (List ℕ × List (List (Fin d))) :=
  (List.range n).map fun i => ([i], (List.finRange d).map fun v => [v])

/-- **The blocks of all tuples partition the coordinates.** -/
theorem partition_fullBlocks (n : ℕ) : Partition (fullBlocks (d := d) n) n where
  nodup := by
    have e : (fullBlocks (d := d) n).flatMap Prod.fst = List.range n := by
      simp only [fullBlocks, List.flatMap_map, List.flatMap_singleton']
    rw [e]
    exact List.nodup_range
  lt := by
    intro b hb p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_singleton.mp hp]
    exact List.mem_range.mp hi
  cover := fun p hp => ⟨([p], (List.finRange d).map fun v => [v]), List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩,
    List.mem_singleton_self p⟩
  length := by
    intro b hb loc hloc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hloc
    rfl

/-- **Every tuple lies in the product of the blocks of all tuples.** -/
theorem blockRel_fullBlocks {n : ℕ} (z : Fin n → Fin d) : BlockRel (fullBlocks n) z := by
  intro b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨(List.ofFn z).getD i 0, List.mem_finRange _, rfl⟩

end Full

section Program

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M) {d : ℕ} [NeZero d]

/-- The block of one coordinate of all tuples. -/
def fullBlockClient : Program (Unit × (ℕ × Unit)) (List ℕ × List (List (Fin d)))
    (TM2IndexedRetainedWordRow.entryInputEncoding unitBitEncoding unitBitEncoding)
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding (finBitEncoding d)))) :=
  ((singletonFramedList natBitEncoding).comp ((projectFirst natBitEncoding unitBitEncoding).comp
    (projectSecond unitBitEncoding (prodBitEncoding natBitEncoding unitBitEncoding)))).fanout
    (constant _ (listBitEncoding (listBitEncoding (finBitEncoding d))) ((List.finRange d).map fun v => [v]))

/-- The full block client builds the full block of a reader. -/
theorem fullBlockClient_run (i : ℕ) (u : Unit) :
    (fullBlockClient (d := d)).run ((), (i, u)) = ([i], (List.finRange d).map fun v => [v]) := by
  simp [fullBlockClient]

/-- **One coordinate marker per reader of the groups**, from the group codes. -/
def readerMarkersProg : Program (List (GroupCode M)) (List Unit) (listBitEncoding (groupCodeBits M))
    (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp (mapFramedList ((ofFiniteDomain
    (prodBitEncoding boolBitEncoding (finBitEncoding M)) (listBitEncoding unitBitEncoding)
    fun p : Bool × Fin M => List.replicate (if p.1 then (portLetters ρ (roleCode.symm p.2)).length else 0) ()).comp
      (kindRoleProg (M := M))))

/-- The reader markers program lists the reader markers of the groups. -/
theorem readerMarkersProg_run (groups : List (Group N W)) :
    (readerMarkersProg ρ roleCode).run (groups.map (encodeGroup roleCode)) =
      List.replicate (totalReads ρ groups) () := by
  simp only [readerMarkersProg, Program.comp_run, flattenFramedList_run, mapFramedList_run, List.map_map]
  unfold totalReads
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, ih, List.replicate_add]
    congr 1
    cases g <;> simp [kindRoleProg, encodeGroup, groupReads]

/-- **The start frame**: the frame of all tuples on one coordinate per reader of the groups. -/
def startFullProg : Program (List (GroupCode M)) (RecordFrameCode d) (listBitEncoding (groupCodeBits M))
    (recordFrameCodeBits d) :=
  blockFrameProgram.comp ((readerMarkersProg ρ roleCode).fanout
    ((indexedRetainedWordRow (fullBlockClient (d := d))).comp
      ((constant (listBitEncoding (groupCodeBits M)) unitBitEncoding ()).fanout (readerMarkersProg ρ roleCode))))

/-- The start program computes the full start blocks. -/
theorem startFullProg_run (groups : List (Group N W)) :
    (startFullProg ρ roleCode (d := d)).run (groups.map (encodeGroup roleCode)) =
      blockFrameProgram.run (List.replicate (totalReads ρ groups) (), fullBlocks (totalReads ρ groups)) := by
  simp only [startFullProg, Program.comp_run, Program.fanout_run, constant_run, indexedRetainedWordRow_run,
    readerMarkersProg_run]
  congr 2
  apply List.ext_getElem (by simp [fullBlocks])
  intro i h1 h2
  simp only [List.getElem_mapIdx, fullBlockClient_run, fullBlocks, List.getElem_map, List.getElem_range]

/-- **The start frame is a frame of all tuples of tags.** -/
theorem startFullProg_for (groups : List (Group N W)) :
    RecordFrameFor (fun _ : Fin (totalReads ρ groups) → Fin d => True)
      ((startFullProg ρ roleCode (d := d)).run (groups.map (encodeGroup roleCode))) := by
  have h := blockFrameProgram_for (List.replicate (totalReads ρ groups) ()) (fullBlocks (d := d) (totalReads ρ groups))
    (by rw [List.length_replicate]; exact partition_fullBlocks _)
  rw [startFullProg_run]
  rw [List.length_replicate] at h
  have e : BlockRel (fullBlocks (d := d) (totalReads ρ groups)) (n := totalReads ρ groups) = fun _ => True :=
    funext fun z => propext ⟨fun _ => trivial, fun _ => blockRel_fullBlocks z⟩
  rw [e] at h
  exact h

end Program

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
