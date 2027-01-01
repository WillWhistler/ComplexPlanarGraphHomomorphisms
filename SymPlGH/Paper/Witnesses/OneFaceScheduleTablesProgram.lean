module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleRecode
public import SymPlGH.Paper.Witnesses.OneFaceScheduleTables
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# The schedule in polynomial time

Programs for the map tables of a component, the face names, the scheduled
faces in order of rank, their parent darts and the scheduled edges. Each list
is printed by framed-list programs over the nested list encoding of the
component; face names, ranks and parent darts are computed by the existing
programs on the map tables.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge

abbrev N_oneFaceScheduleTablesProgram := natBitEncoding
abbrev B_oneFaceScheduleTablesProgram := boolBitEncoding
abbrev LN_oneFaceScheduleTablesProgram := listBitEncoding natBitEncoding
abbrev OneFaceScheduleTablesProgram.EB := prodBitEncoding natBitEncoding natBitEncoding
open OneFaceScheduleTablesProgram
abbrev OneFaceScheduleTablesProgram.DB := prodBitEncoding natBitEncoding boolBitEncoding
abbrev OneFaceScheduleTablesProgram.TB := prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)

/-! ### List facts -/

theorem map_mapIdx_pair {α β : Type*} (g : ℕ → β) (l : List α) :
    (l.mapIdx fun i a => (i, a)).map (fun p => g p.1) = (List.range l.length).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem map_mapIdx_pair' {α β : Type*} (h : ℕ × α → β) (g : ℕ → β) (hg : ∀ i a, h (i, a) = g i)
    (l : List α) : (l.mapIdx fun i a => (i, a)).map h = (List.range l.length).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [hg]

theorem projectFirst_run_eq {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β) :
    (projectFirst ea eb).run = Prod.fst := rfl

theorem map_fst_mapIdx_pair {α : Type*} (l : List α) :
    (l.mapIdx fun i a => (i, a)).map Prod.fst = List.range l.length :=
  map_mapIdx_pair' Prod.fst id (fun _ _ => rfl) l |>.trans (List.map_id _)

/-! ### Small programs -/

/-- The vertex count of a component. -/
noncomputable def verticesProgram : Program RawComponent ℕ localComponentBits unaryNatBitEncoding :=
  projectFirst _ _

/-- The edges of a component. -/
noncomputable def edgesProgram : Program RawComponent (List (ℕ × ℕ)) localComponentBits
    (listBitEncoding EB) :=
  (projectFirst _ _).comp (projectSecond _ _)

/-- The rotation rows of a component. -/
noncomputable def rowsProgram :
    Program RawComponent (List (List (ℕ × Bool))) localComponentBits
        (listBitEncoding (listBitEncoding DB)) :=
  (projectSecond _ _).comp (projectSecond _ _)

theorem verticesProgram_run (x : RawComponent) : verticesProgram.run x = x.1 := rfl
theorem edgesProgram_run (x : RawComponent) : edgesProgram.run x = x.2.1 := rfl
theorem rowsProgram_run (x : RawComponent) : rowsProgram.run x = x.2.2 := rfl

/-- Negation. -/
noncomputable def notProgram : Program Bool Bool B_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram :=
  (selectByBool B_oneFaceScheduleTablesProgram).comp ((Program.identity B_oneFaceScheduleTablesProgram).fanout
      ((constant B_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram false).fanout (constant B_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram true)))

theorem notProgram_run (b : Bool) : notProgram.run b = !b := by cases b <;> rfl

/-- The number of a dart. -/
noncomputable def dartNumberProgram : Program (ℕ × Bool) ℕ DB N_oneFaceScheduleTablesProgram :=
  ((selectByBool N_oneFaceScheduleTablesProgram).comp ((projectSecond N_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram).fanout ((twoMulAddOne.comp (projectFirst N_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram)).fanout
    (add.comp ((projectFirst N_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram).fanout (projectFirst N_oneFaceScheduleTablesProgram B_oneFaceScheduleTablesProgram)))))).transport rawDartNumber (by
      rintro ⟨e, b⟩
      cases b
      · change e + e = 2 * e + 0
        omega
      · change 2 * e + 1 = 2 * e + 1
        rfl)

theorem dartNumberProgram_run (a : ℕ × Bool) : dartNumberProgram.run a = rawDartNumber a := rfl

/-- A two-entry list. -/
noncomputable def pairListProgram : Program (ℕ × ℕ) (List ℕ) EB LN_oneFaceScheduleTablesProgram :=
  (appendFramedList N_oneFaceScheduleTablesProgram).comp ((singletonFramedList N_oneFaceScheduleTablesProgram).parallel (singletonFramedList N_oneFaceScheduleTablesProgram))

theorem pairListProgram_run (a b : ℕ) : pairListProgram.run (a, b) = [a, b] := rfl

/-- The two dart numbers of an enumerated edge, in the given order. -/
noncomputable def dartBlockProgram (swap : Bool) : Program (ℕ × (ℕ × ℕ)) (List ℕ)
    (prodBitEncoding N_oneFaceScheduleTablesProgram EB) LN_oneFaceScheduleTablesProgram := by
  let doubled : Program _ _ (prodBitEncoding N_oneFaceScheduleTablesProgram EB) N_oneFaceScheduleTablesProgram :=
    add.comp ((projectFirst N_oneFaceScheduleTablesProgram EB).fanout (projectFirst N_oneFaceScheduleTablesProgram EB))
  let odd := successor.comp doubled
  exact if swap then pairListProgram.comp (odd.fanout doubled) else pairListProgram.comp
      (doubled.fanout odd)

theorem dartBlockProgram_run (swap : Bool) (i : ℕ) (e : ℕ × ℕ) :
    (dartBlockProgram swap).run (i, e) = if swap then [2 * i + 1, 2 * i] else
        [2 * i, 2 * i + 1] := by
  cases swap <;> simp only [dartBlockProgram, Bool.false_eq_true, ite_false, ite_true,
      Program.comp_run,
    Program.fanout_run, pairListProgram_run, successor_run, add_run, projectFirst_run] <;>
        rw [two_mul]

/-- The dart numbers, or the reversal table. -/
noncomputable def dartBlocksProgram (swap : Bool) : Program RawComponent
    (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  (flattenFramedList N_oneFaceScheduleTablesProgram).comp ((mapFramedList (dartBlockProgram swap)).comp
      ((enumerateFramedList EB).comp edgesProgram))

theorem dartBlocksProgram_run (swap : Bool) (x : RawComponent) :
    (dartBlocksProgram swap).run x =
      (List.range x.2.1.length).flatMap fun e => if swap then [2 * e + 1, 2 * e] else
          [2 * e, 2 * e + 1] := by
  simp only [dartBlocksProgram, Program.comp_run, flattenFramedList_run, mapFramedList_run,
      enumerateFramedList_run,
    edgesProgram_run]
  rw [map_mapIdx_pair' _ (fun i => if swap then [2 * i + 1, 2 * i] else [2 * i, 2 * i + 1])
    (fun i e => dartBlockProgram_run swap i e), List.flatMap_def]

theorem dartNumbersProgram_run (x : RawComponent) : (dartBlocksProgram false).run x =
    dartNumbers x := by
  rw [dartBlocksProgram_run]; rfl

theorem pairingTableProgram_run (x : RawComponent) : (dartBlocksProgram true).run x =
    pairingTable x := by
  rw [dartBlocksProgram_run]; rfl

/-- The cyclic successors of a row. -/
noncomputable def rowSuccProgram : Program (List ℕ) (List (ℕ × ℕ)) LN_oneFaceScheduleTablesProgram (listBitEncoding EB) :=
  (zipFramedListsWithDefault N_oneFaceScheduleTablesProgram N_oneFaceScheduleTablesProgram 0).comp ((Program.identity LN_oneFaceScheduleTablesProgram).fanout
    ((appendFramedList N_oneFaceScheduleTablesProgram).comp ((dropFirstFramedList N_oneFaceScheduleTablesProgram).fanout
      ((takeFramedList N_oneFaceScheduleTablesProgram).comp ((constant LN_oneFaceScheduleTablesProgram N_oneFaceScheduleTablesProgram 1).fanout (Program.identity LN_oneFaceScheduleTablesProgram))))))

theorem rowSuccProgram_run (l : List ℕ) : rowSuccProgram.run l = rowSuccessors l := by
  simp only [rowSuccProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
      appendFramedList_run,
    dropFirstFramedList_run, takeFramedList_run, constant_run, zipFramedListsWithDefault_run]
  rw [drop_one_append_take_one, mapIdx_getD_eq_zip _ _ (by simp)]
  rfl

/-- The successor pairs of all rows. -/
noncomputable def succPairsProgram : Program RawComponent (List (ℕ × ℕ)) localComponentBits
    (listBitEncoding EB) :=
  (flattenFramedList EB).comp ((mapFramedList rowSuccProgram).comp
    ((mapFramedList (mapFramedList dartNumberProgram)).comp rowsProgram))

theorem succPairsProgram_run (x : RawComponent) : succPairsProgram.run x = successorPairs x := by
  simp only [succPairsProgram, Program.comp_run, flattenFramedList_run, mapFramedList_run,
      rowsProgram_run,
      List.map_map,
    successorPairs, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, rowSuccProgram_run]
  rfl

/-- One rotation entry, looked up among the successor pairs. -/
noncomputable def lookupClient : Program ((List ℕ × List ℕ) × ℕ) ℕ (prodBitEncoding TB N_oneFaceScheduleTablesProgram) N_oneFaceScheduleTablesProgram :=
  (firstValueForKey N_oneFaceScheduleTablesProgram N_oneFaceScheduleTablesProgram 0).comp (swapProduct TB N_oneFaceScheduleTablesProgram)

/-- The rotation table. -/
noncomputable def rotationTableProgram : Program RawComponent (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  (retainedWordRow lookupClient).comp
    ((((mapFramedList (projectFirst N_oneFaceScheduleTablesProgram N_oneFaceScheduleTablesProgram)).comp succPairsProgram).fanout
      ((mapFramedList (projectSecond N_oneFaceScheduleTablesProgram N_oneFaceScheduleTablesProgram)).comp succPairsProgram)).fanout (dartBlocksProgram false))

theorem rotationTableProgram_run (x : RawComponent) : rotationTableProgram.run x =
    rotationTable x := by
  simp only [rotationTableProgram, Program.comp_run, Program.fanout_run, retainedWordRow_run,
      mapFramedList_run,
    dartNumbersProgram_run, succPairsProgram_run, lookupClient, swapProduct_run,
        firstValueForKey_run,
        rotationTable]
  rfl

/-- **The map tables.** -/
noncomputable def tablesProgram : Program RawComponent (List ℕ × List ℕ) localComponentBits TB :=
  rotationTableProgram.fanout (dartBlocksProgram true)

theorem tablesProgram_run (x : RawComponent) : tablesProgram.run x = mapTables x := by
  simp only [tablesProgram, Program.fanout_run, rotationTableProgram_run, pairingTableProgram_run,
      mapTables]

/-- The face names of all darts. -/
noncomputable def faceIdsProgram : Program RawComponent (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  numericMapAllFaceIdentifiersProgram.comp tablesProgram

theorem faceIdsProgram_run (x : RawComponent) : faceIdsProgram.run x = faceIds x := by
  simp only [faceIdsProgram, Program.comp_run, tablesProgram_run, faceIds]

/-- The rank of a face. -/
noncomputable def faceRankProgram : Program ((List ℕ × List ℕ) × ℕ) ℕ (prodBitEncoding TB N_oneFaceScheduleTablesProgram) N_oneFaceScheduleTablesProgram :=
  numericMapFaceFirstArrivalProgram.comp
    (((projectFirst TB N_oneFaceScheduleTablesProgram).fanout (constant _ N_oneFaceScheduleTablesProgram 0)).fanout (projectSecond TB N_oneFaceScheduleTablesProgram))

theorem faceRankProgram_run (T : List ℕ × List ℕ) (f : ℕ) :
    faceRankProgram.run (T, f) = numericMapFaceFirstArrivalProgram.run ((T, 0), f) := rfl

/-- The ranks `0, …, 2m + 1`. -/
noncomputable def rangeProgram : Program RawComponent (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  (mapFramedList (projectFirst N_oneFaceScheduleTablesProgram N_oneFaceScheduleTablesProgram)).comp ((enumerateFramedList N_oneFaceScheduleTablesProgram).comp
    ((appendFramedList N_oneFaceScheduleTablesProgram).comp ((dartBlocksProgram false).fanout (constant _ LN_oneFaceScheduleTablesProgram [0, 0]))))

theorem rangeProgram_run (x : RawComponent) : rangeProgram.run x = List.range
    (2 * x.2.1.length + 2) := by
  simp only [rangeProgram, Program.comp_run, Program.fanout_run, appendFramedList_run, constant_run,
    enumerateFramedList_run, mapFramedList_run, projectFirst_run_eq, map_fst_mapIdx_pair,
        dartNumbersProgram_run,
    dartNumbers_eq, List.length_append, List.length_ofFn]
  rfl

/-- The faces of one rank, other than the root. -/
noncomputable def blockClient :
    Program (((List ℕ × List ℕ) × List ℕ) × ℕ) (List ℕ)
        (prodBitEncoding (prodBitEncoding TB LN_oneFaceScheduleTablesProgram) N_oneFaceScheduleTablesProgram) LN_oneFaceScheduleTablesProgram := by
  let R := prodBitEncoding (prodBitEncoding TB LN_oneFaceScheduleTablesProgram) N_oneFaceScheduleTablesProgram
  let f : Program _ _ (prodBitEncoding R N_oneFaceScheduleTablesProgram) N_oneFaceScheduleTablesProgram := projectSecond R N_oneFaceScheduleTablesProgram
  let T : Program _ _ (prodBitEncoding R N_oneFaceScheduleTablesProgram) TB :=
    ((projectFirst TB LN_oneFaceScheduleTablesProgram).comp (projectFirst _ N_oneFaceScheduleTablesProgram)).comp (projectFirst R N_oneFaceScheduleTablesProgram)
  let r : Program _ _ (prodBitEncoding R N_oneFaceScheduleTablesProgram) N_oneFaceScheduleTablesProgram := (projectSecond _ N_oneFaceScheduleTablesProgram).comp (projectFirst R N_oneFaceScheduleTablesProgram)
  let nonzero : Program _ _ (prodBitEncoding R N_oneFaceScheduleTablesProgram) B_oneFaceScheduleTablesProgram :=
    notProgram.comp (equal.comp (f.fanout (constant _ N_oneFaceScheduleTablesProgram 0)))
  let ranked : Program _ _ (prodBitEncoding R N_oneFaceScheduleTablesProgram) B_oneFaceScheduleTablesProgram := equal.comp
      ((faceRankProgram.comp (T.fanout f)).fanout r)
  exact retainedFramedFilter R N_oneFaceScheduleTablesProgram ((projectSecond TB LN_oneFaceScheduleTablesProgram).comp (projectFirst _ N_oneFaceScheduleTablesProgram))
    (andBoolProgram.comp (nonzero.fanout ranked))

theorem blockClient_run (T : List ℕ × List ℕ) (reps : List ℕ) (r : ℕ) :
    blockClient.run ((T, reps), r) =
      reps.filter fun f => decide (f ≠ 0 ∧ numericMapFaceFirstArrivalProgram.run ((T, 0), f) =
          r) := by
  simp only [blockClient, retainedFramedFilter_run, Program.comp_run, Program.fanout_run,
      projectFirst_run,
    projectSecond_run, constant_run, equal_run, notProgram_run, andBoolProgram_run,
        faceRankProgram_run]
  congr 1

/-- **The scheduled faces.** -/
noncomputable def scheduleFacesProgram : Program RawComponent (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  (flattenFramedList N_oneFaceScheduleTablesProgram).comp ((retainedWordRow blockClient).comp
    ((tablesProgram.fanout (numericMapFaceRepresentativeProgram.comp tablesProgram)).fanout
        rangeProgram))

theorem scheduleFacesProgram_run (x : RawComponent) : scheduleFacesProgram.run x =
    scheduleFaces x := by
  simp only [scheduleFacesProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run,
      retainedWordRow_run,
    rangeProgram_run, tablesProgram_run, numericMapFaceRepresentativeProgram_run, blockClient_run,
    scheduleFaces, List.flatMap_def, faceRank]
  exact rfl

/-- The parent dart of a face. -/
noncomputable def parentClient : Program ((List ℕ × List ℕ) × ℕ) (Option ℕ) (prodBitEncoding TB N_oneFaceScheduleTablesProgram)
    (optionBitEncoding N_oneFaceScheduleTablesProgram) :=
  (mapOptionProgram (projectFirst N_oneFaceScheduleTablesProgram EB) (0, (0, 0))).comp (numericMapFaceParentDartProgram.comp
    (((projectFirst TB N_oneFaceScheduleTablesProgram).fanout (constant _ N_oneFaceScheduleTablesProgram 0)).fanout (projectSecond TB N_oneFaceScheduleTablesProgram)))

theorem parentClient_run (T : List ℕ × List ℕ) (f : ℕ) :
    parentClient.run (T, f) = (numericMapFaceParentDartProgram.run ((T, 0), f)).map Prod.fst := by
  simp only [parentClient, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    constant_run, mapOptionProgram_run, projectFirst_run_eq]

/-- **The parent darts.** -/
noncomputable def scheduleDartsProgram : Program RawComponent (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  (compactOptionFramedList N_oneFaceScheduleTablesProgram 0).comp ((retainedWordRow parentClient).comp
      (tablesProgram.fanout scheduleFacesProgram))

theorem scheduleDartsProgram_run (x : RawComponent) : scheduleDartsProgram.run x =
    scheduleDarts x := by
  simp only [scheduleDartsProgram, Program.comp_run, Program.fanout_run,
      compactOptionFramedList_run,
    retainedWordRow_run, scheduleFacesProgram_run, tablesProgram_run, parentClient_run,
        List.filterMap_map,
        scheduleDarts,
    Function.id_comp]

/-- **The scheduled edges.** -/
noncomputable def scheduleEdgesProgram : Program RawComponent (List ℕ) localComponentBits LN_oneFaceScheduleTablesProgram :=
  (mapFramedList divTwo).comp scheduleDartsProgram

theorem scheduleEdgesProgram_run (x : RawComponent) : scheduleEdgesProgram.run x =
    scheduleEdges x := by
  simp only [scheduleEdgesProgram, Program.comp_run, mapFramedList_run, scheduleDartsProgram_run]
  rfl

end SymPlGH.Paper.Witnesses
