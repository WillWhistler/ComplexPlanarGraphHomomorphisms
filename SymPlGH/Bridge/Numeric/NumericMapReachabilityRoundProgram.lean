module

public import SymPlGH.Algorithm.Pfaffian.NumericMapAllFaceIdentifiersProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# One costed closure round on two numeric successor tables

The two rows encode the rotation and edge pairing of a finite map. The
current reached set is a framed numeric list. A round reads both tables at
every reached index, appends their successors, and removes duplicates.
Out-of-range table reads return zero, making the standard two-tape program
total on arbitrary encoded inputs. Its relationship with well-formed
`MapCode` tables is proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericMapReachabilityRoundProgram := natBitEncoding
abbrev NumericMapReachabilityRoundProgram.Row := listBitEncoding N_numericMapReachabilityRoundProgram
open NumericMapReachabilityRoundProgram
abbrev NumericMapReachabilityRoundProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapReachabilityRoundProgram.State := prodBitEncoding Tables Row

/-- Lookup a numeric successor while keeping the table as the retained
input of a framed-row scan. -/
noncomputable def numericMapSuccessorReadProgram :
    Program (List ℕ × ℕ) ℕ (prodBitEncoding Row N_numericMapReachabilityRoundProgram) N_numericMapReachabilityRoundProgram :=
  (selectFramedListGetD N_numericMapReachabilityRoundProgram 0).comp (swapProduct Row N_numericMapReachabilityRoundProgram)

/-- The successor read program reads the table at an index, or zero. -/
@[simp] theorem numericMapSuccessorReadProgram_run
    (table : List ℕ) (index : ℕ) :
    numericMapSuccessorReadProgram.run (table, index) =
      table[index]?.getD 0 := rfl

/-- For every reached index, read the corresponding entry of one
successor table, defaulting to zero outside the table. -/
noncomputable def numericMapSuccessorRowProgram :
    Program (List ℕ × List ℕ) (List ℕ)
      (prodBitEncoding Row Row) Row :=
  retainedWordRow numericMapSuccessorReadProgram

/-- The successor row program reads the table at each reached index. -/
@[simp] theorem numericMapSuccessorRowProgram_run
    (table reached : List ℕ) :
    numericMapSuccessorRowProgram.run (table, reached) =
      reached.map (fun index => table[index]?.getD 0) := rfl

/-- One standard polynomial-time two-tape round of the two-transition
reachability closure. The output is duplicate-free. -/
noncomputable def numericMapReachRoundProgram :
    Program ((List ℕ × List ℕ) × List ℕ) (List ℕ)
      State Row := by
  let tables : Program _ _ State Tables :=
    projectFirst Tables Row
  let reached : Program _ _ State Row :=
    projectSecond Tables Row
  let rotation : Program _ _ State Row :=
    (projectFirst Row Row).comp tables
  let pairing : Program _ _ State Row :=
    (projectSecond Row Row).comp tables
  let rotated : Program _ _ State Row :=
    numericMapSuccessorRowProgram.comp
      (rotation.fanout reached)
  let paired : Program _ _ State Row :=
    numericMapSuccessorRowProgram.comp
      (pairing.fanout reached)
  let oldAndRotated : Program _ _ State Row :=
    (appendFramedList N_numericMapReachabilityRoundProgram).comp
      (reached.fanout rotated)
  let all : Program _ _ State Row :=
    (appendFramedList N_numericMapReachabilityRoundProgram).comp
      (oldAndRotated.fanout paired)
  exact (dedupFramedList N_numericMapReachabilityRoundProgram).comp all

/-- Literal semantic list returned by the costed closure round. -/
theorem numericMapReachRoundProgram_run
    (rotation pairing reached : List ℕ) :
    numericMapReachRoundProgram.run
        ((rotation, pairing), reached) =
      (dedupFramedList N_numericMapReachabilityRoundProgram).run
        ((reached ++ reached.map
          (fun index => rotation[index]?.getD 0)) ++
          reached.map (fun index => pairing[index]?.getD 0)) := by
  simp [numericMapReachRoundProgram]

/-- A number is in the next reached list exactly when it was already
reached or is a successor of an already reached number. -/
theorem mem_numericMapReachRoundProgram_run
    (rotation pairing reached : List ℕ) (target : ℕ) :
    target ∈ numericMapReachRoundProgram.run
        ((rotation, pairing), reached) ↔
      target ∈ reached ∨
        (∃ index ∈ reached,
          rotation[index]?.getD 0 = target) ∨
        (∃ index ∈ reached,
          pairing[index]?.getD 0 = target) := by
  rw [numericMapReachRoundProgram_run,
    mem_dedupFramedList_run]
  simp only [List.mem_append, List.mem_map]
  rw [or_assoc]

/-- Deduplication makes every next-round state duplicate-free. -/
theorem numericMapReachRoundProgram_run_nodup
    (rotation pairing reached : List ℕ) :
    (numericMapReachRoundProgram.run
      ((rotation, pairing), reached)).Nodup := by
  rw [numericMapReachRoundProgram_run]
  exact dedupFramedList_run_nodup N_numericMapReachabilityRoundProgram _

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source

/-- On actual `MapCode` tables, one numeric round has exactly the
mathematical finite-set closure semantics. -/
theorem numericMapReachRoundProgram_mapCode_mem
    (code : MapCode) (reached : List (Fin code.dartCount))
    (target : Fin code.dartCount) :
    target.val ∈ numericMapReachRoundProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
          reached.map Fin.val) ↔
      target ∈ code.reachRound reached.toFinset := by
  rw [mem_numericMapReachRoundProgram_run]
  simp only [List.mem_map]
  simp only [MapCode.reachRound, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, List.mem_toFinset]
  constructor
  · rintro (⟨source, hsource, hval⟩ |
      ⟨index, ⟨source, hsource, rfl⟩, hvalue⟩ |
      ⟨index, ⟨source, hsource, rfl⟩, hvalue⟩)
    · exact Or.inl (Fin.val_injective hval ▸ hsource)
    · have hstep : (code.rotation source).val = target.val := by
        simpa only [numericSuccessorTable_getD] using hvalue
      exact Or.inr ⟨source, hsource,
        Or.inl (Fin.val_injective hstep).symm⟩
    · have hstep : (code.pairing source).val = target.val := by
        simpa only [numericSuccessorTable_getD] using hvalue
      exact Or.inr ⟨source, hsource,
        Or.inr (Fin.val_injective hstep).symm⟩
  · rintro (hsource | ⟨source, hsource, hrotation | hpairing⟩)
    · exact Or.inl ⟨target, hsource, rfl⟩
    · exact Or.inr (Or.inl
        ⟨source.val, ⟨source, hsource, rfl⟩,
          by simpa only [numericSuccessorTable_getD] using
            (congrArg Fin.val hrotation).symm⟩)
    · exact Or.inr (Or.inr
        ⟨source.val, ⟨source, hsource, rfl⟩,
          by simpa only [numericSuccessorTable_getD] using
            (congrArg Fin.val hpairing).symm⟩)

end SymPlGH.Bridge
