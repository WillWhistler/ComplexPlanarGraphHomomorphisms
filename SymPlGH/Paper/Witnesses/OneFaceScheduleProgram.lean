module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleTablesProgram
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListNatMember

/-!
# The reading order and the stages in polynomial time

Programs for the vertices read along the schedule, the reading order, and,
after `k` read vertices, the deleted edges, the stage code, its rows and its
face dart.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge

abbrev N_oneFaceScheduleProgram := natBitEncoding
abbrev B_oneFaceScheduleProgram := boolBitEncoding
abbrev LN_oneFaceScheduleProgram := listBitEncoding natBitEncoding
abbrev OneFaceScheduleProgram.EB := prodBitEncoding natBitEncoding natBitEncoding
open OneFaceScheduleProgram
abbrev LE_oneFaceScheduleProgram := listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
abbrev OneFaceScheduleProgram.DB := prodBitEncoding natBitEncoding boolBitEncoding
abbrev OneFaceScheduleProgram.XB := localComponentBits
abbrev OneFaceScheduleProgram.SB := prodBitEncoding localComponentBits natBitEncoding
abbrev RD := prodBitEncoding (listBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)

/-! ### The vertices read -/

/-- The two ends of an edge. -/
noncomputable def edgeEndsClient : Program (List (ℕ × ℕ) × ℕ) (List ℕ) (prodBitEncoding LE_oneFaceScheduleProgram N_oneFaceScheduleProgram) LN_oneFaceScheduleProgram :=
  pairListProgram.comp ((selectFramedListGetD EB (0, 0)).comp (swapProduct LE_oneFaceScheduleProgram N_oneFaceScheduleProgram))

theorem edgeEndsClient_run (x : RawComponent) (e : ℕ) : edgeEndsClient.run (x.2.1, e) =
    edgeEnds x e := by
  simp only [edgeEndsClient, Program.comp_run, swapProduct_run, selectFramedListGetD_run, edgeEnds,
    List.getD_eq_getElem?_getD]
  rfl

/-- The vertices read once the first `i` scheduled edges are deleted. -/
noncomputable def readClient :
    Program ((List (ℕ × ℕ) × List ℕ) × ℕ) (List ℕ) (prodBitEncoding RD N_oneFaceScheduleProgram) LN_oneFaceScheduleProgram :=
  (dedupFramedList N_oneFaceScheduleProgram).comp ((flattenFramedList N_oneFaceScheduleProgram).comp ((retainedWordRow edgeEndsClient).comp
    (((projectFirst LE_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectFirst RD N_oneFaceScheduleProgram)).fanout
      ((takeFramedList N_oneFaceScheduleProgram).comp ((projectSecond RD N_oneFaceScheduleProgram).fanout
          ((projectSecond LE_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectFirst RD N_oneFaceScheduleProgram)))))))

theorem readClient_run (x : RawComponent) (i : ℕ) :
    readClient.run ((x.2.1, scheduleEdges x), i) = readUpTo x i := by
  simp only [readClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    takeFramedList_run, retainedWordRow_run, flattenFramedList_run, dedupFramedList_run,
        edgeEndsClient_run,
    readUpTo, firstOccurrences, List.flatMap_def]

/-- The edge list and the scheduled edges. -/
noncomputable def rdProgram : Program RawComponent (List (ℕ × ℕ) × List ℕ) XB RD :=
  edgesProgram.fanout scheduleEdgesProgram

theorem rdProgram_run (x : RawComponent) : rdProgram.run x = (x.2.1, scheduleEdges x) := by
  simp only [rdProgram, Program.fanout_run, edgesProgram_run, scheduleEdgesProgram_run]

/-- The vertices read along the schedule. -/
noncomputable def treeReadProgram : Program RawComponent (List ℕ) XB LN_oneFaceScheduleProgram :=
  readClient.comp (rdProgram.fanout ((lengthFramedList N_oneFaceScheduleProgram).comp scheduleEdgesProgram))

theorem treeReadProgram_run (x : RawComponent) : treeReadProgram.run x = treeRead x := by
  simp only [treeReadProgram, Program.comp_run, Program.fanout_run, rdProgram_run,
      lengthFramedList_run,
    scheduleEdgesProgram_run, readClient_run, treeRead]

/-- The vertices not read along the schedule, in index order. -/
noncomputable def restClient : Program (List ℕ × ℕ) (List ℕ)
    (prodBitEncoding LN_oneFaceScheduleProgram unaryNatBitEncoding) LN_oneFaceScheduleProgram := by
  let R := prodBitEncoding LN_oneFaceScheduleProgram unaryNatBitEncoding
  exact retainedFramedFilter R N_oneFaceScheduleProgram (unaryRange.comp (projectSecond LN_oneFaceScheduleProgram unaryNatBitEncoding))
    (notProgram.comp (natMemberProgram.comp ((projectSecond R N_oneFaceScheduleProgram).fanout
      ((projectFirst LN_oneFaceScheduleProgram unaryNatBitEncoding).comp (projectFirst R N_oneFaceScheduleProgram)))))

theorem restClient_run (t : List ℕ) (n : ℕ) :
    restClient.run (t, n) = (List.range n).filter fun v => decide (v ∉ t) := by
  simp only [restClient, retainedFramedFilter_run, Program.comp_run, Program.fanout_run,
      projectFirst_run,
    projectSecond_run, unaryRange_run, natMemberProgram_run, notProgram_run, decide_not]

/-- **The reading order** in the nested list encoding. -/
noncomputable def readingOrderLocal : Program RawComponent (List ℕ) XB LN_oneFaceScheduleProgram :=
  (appendFramedList N_oneFaceScheduleProgram).comp (treeReadProgram.fanout
      (restClient.comp (treeReadProgram.fanout verticesProgram)))

theorem readingOrderLocal_run (x : RawComponent) : readingOrderLocal.run x = readingOrder x := by
  simp only [readingOrderLocal, Program.comp_run, Program.fanout_run, appendFramedList_run,
      treeReadProgram_run,
    verticesProgram_run, restClient_run, readingOrder]

/-! ### The stage -/

/-- The indices of a list of edges. -/
noncomputable def indicesProgram {α : Type} (e : BitEncoding α) : Program (List α) (List ℕ)
    (listBitEncoding e) LN_oneFaceScheduleProgram :=
  (mapFramedList (projectFirst N_oneFaceScheduleProgram e)).comp (enumerateFramedList e)

theorem indicesProgram_run {α : Type} (e : BitEncoding α) (l : List α) : (indicesProgram e).run l =
    List.range l.length := by
  simp only [indicesProgram, Program.comp_run, mapFramedList_run, enumerateFramedList_run,
      projectFirst_run_eq,
    map_fst_mapIdx_pair]

/-- The number of edges deleted after `k` read vertices. -/
noncomputable def stageCountProgram : Program (RawComponent × ℕ) ℕ SB N_oneFaceScheduleProgram := by
  let R := prodBitEncoding RD N_oneFaceScheduleProgram
  let rd : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) RD := (projectFirst RD N_oneFaceScheduleProgram).comp (projectFirst R N_oneFaceScheduleProgram)
  let i : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) N_oneFaceScheduleProgram := projectSecond R N_oneFaceScheduleProgram
  let k : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) N_oneFaceScheduleProgram := (projectSecond RD N_oneFaceScheduleProgram).comp (projectFirst R N_oneFaceScheduleProgram)
  let len : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) N_oneFaceScheduleProgram :=
    (lengthFramedList N_oneFaceScheduleProgram).comp (readClient.comp (rd.fanout (successor.comp i)))
  let pred : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) B_oneFaceScheduleProgram := notProgram.comp (lessThan.comp (k.fanout len))
  let source : Program _ _ R LN_oneFaceScheduleProgram := (indicesProgram N_oneFaceScheduleProgram).comp
      ((projectSecond LE_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectFirst RD N_oneFaceScheduleProgram))
  exact (lengthFramedList N_oneFaceScheduleProgram).comp ((retainedFramedFilter R N_oneFaceScheduleProgram source pred).comp
    ((rdProgram.comp (projectFirst XB N_oneFaceScheduleProgram)).fanout (projectSecond XB N_oneFaceScheduleProgram)))

theorem stageCountProgram_run (x : RawComponent) (k : ℕ) : stageCountProgram.run (x, k) =
    stageCount x k := by
  simp only [stageCountProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    retainedFramedFilter_run, rdProgram_run, lengthFramedList_run, successor_run, readClient_run,
        lessThan_run,
    notProgram_run, indicesProgram_run]
  unfold stageCount
  congr 2
  funext j
  by_cases h : k < (readUpTo x (j + 1)).length
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

/-- The deleted edges. -/
noncomputable def stageEdgesProgram : Program (RawComponent × ℕ) (List ℕ) SB LN_oneFaceScheduleProgram :=
  (takeFramedList N_oneFaceScheduleProgram).comp (stageCountProgram.fanout (scheduleEdgesProgram.comp (projectFirst XB N_oneFaceScheduleProgram)))

theorem stageEdgesProgram_run (x : RawComponent) (k : ℕ) : stageEdgesProgram.run (x, k) =
    stageEdges x k := by
  simp only [stageEdgesProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      takeFramedList_run,
    stageCountProgram_run, scheduleEdgesProgram_run, stageEdges]

/-- The merged faces. -/
noncomputable def stageFacesProgram : Program (RawComponent × ℕ) (List ℕ) SB LN_oneFaceScheduleProgram :=
  (consFramedList N_oneFaceScheduleProgram).comp ((constant SB N_oneFaceScheduleProgram 0).fanout
    ((takeFramedList N_oneFaceScheduleProgram).comp (stageCountProgram.fanout
        (scheduleFacesProgram.comp (projectFirst XB N_oneFaceScheduleProgram)))))

theorem stageFacesProgram_run (x : RawComponent) (k : ℕ) : stageFacesProgram.run (x, k) =
    stageFaces x k := by
  simp only [stageFacesProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      takeFramedList_run,
    stageCountProgram_run, scheduleFacesProgram_run, consFramedList_run, constant_run, stageFaces]

/-- The number of the face dart. -/
noncomputable def stageFaceNumberProgram : Program (RawComponent × ℕ) ℕ SB N_oneFaceScheduleProgram := by
  let R := prodBitEncoding (prodBitEncoding LN_oneFaceScheduleProgram (prodBitEncoding LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram)) LN_oneFaceScheduleProgram
  let d : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) N_oneFaceScheduleProgram := projectSecond R N_oneFaceScheduleProgram
  let se : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) LN_oneFaceScheduleProgram :=
    ((projectFirst LN_oneFaceScheduleProgram (prodBitEncoding LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram)).comp (projectFirst _ LN_oneFaceScheduleProgram)).comp (projectFirst R N_oneFaceScheduleProgram)
  let ids : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) LN_oneFaceScheduleProgram :=
    (((projectFirst LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectSecond LN_oneFaceScheduleProgram _)).comp (projectFirst _ LN_oneFaceScheduleProgram)).comp
        (projectFirst R N_oneFaceScheduleProgram)
  let sf : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) LN_oneFaceScheduleProgram :=
    (((projectSecond LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectSecond LN_oneFaceScheduleProgram _)).comp (projectFirst _ LN_oneFaceScheduleProgram)).comp
        (projectFirst R N_oneFaceScheduleProgram)
  let kept : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) B_oneFaceScheduleProgram :=
    notProgram.comp (natMemberProgram.comp ((divTwo.comp d).fanout se))
  let merged : Program _ _ (prodBitEncoding R N_oneFaceScheduleProgram) B_oneFaceScheduleProgram :=
    natMemberProgram.comp (((selectFramedListGetD N_oneFaceScheduleProgram 0).comp (d.fanout ids)).fanout sf)
  let filtered := retainedFramedFilter R N_oneFaceScheduleProgram (projectSecond _ LN_oneFaceScheduleProgram)
      (andBoolProgram.comp (kept.fanout merged))
  exact (selectFramedListGetD N_oneFaceScheduleProgram 0).comp ((constant SB N_oneFaceScheduleProgram 0).fanout (filtered.comp
    ((stageEdgesProgram.fanout ((faceIdsProgram.comp (projectFirst XB N_oneFaceScheduleProgram)).fanout
        stageFacesProgram)).fanout
      ((dartBlocksProgram false).comp (projectFirst XB N_oneFaceScheduleProgram)))))

theorem headD_eq_getElem? (l : List ℕ) : l[0]?.getD 0 = l.headD 0 := by
  cases l <;> rfl

theorem stageFaceNumberProgram_run (x : RawComponent) (k : ℕ) : stageFaceNumberProgram.run (x, k) =
    stageFaceNumber x k := by
  simp only [stageFaceNumberProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    retainedFramedFilter_run, constant_run, selectFramedListGetD_run, stageEdgesProgram_run,
        faceIdsProgram_run,
    stageFacesProgram_run, dartNumbersProgram_run, natMemberProgram_run, divTwo_run, notProgram_run,
        andBoolProgram_run,
    headD_eq_getElem?, stageFaceNumber]
  congr 2

/-- The kept edges. -/
noncomputable def keptProgram : Program (RawComponent × ℕ) (List ℕ) SB LN_oneFaceScheduleProgram := by
  let R := prodBitEncoding LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram
  exact (retainedFramedFilter R N_oneFaceScheduleProgram (projectSecond LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram)
    (notProgram.comp (natMemberProgram.comp ((projectSecond R N_oneFaceScheduleProgram).fanout
      ((projectFirst LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectFirst R N_oneFaceScheduleProgram)))))).comp
    (stageEdgesProgram.fanout ((indicesProgram EB).comp (edgesProgram.comp (projectFirst XB N_oneFaceScheduleProgram))))

theorem keptProgram_run (x : RawComponent) (k : ℕ) : keptProgram.run (x, k) = keptEdges x
    (stageEdges x k) := by
  simp only [keptProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    retainedFramedFilter_run, stageEdgesProgram_run, indicesProgram_run, edgesProgram_run,
        natMemberProgram_run,
        notProgram_run,
    keptEdges, decide_not]

/-- The edges of the stage code. -/
noncomputable def codeEdgesProgram : Program (RawComponent × ℕ) (List (ℕ × ℕ)) SB LE_oneFaceScheduleProgram :=
  (retainedWordRow ((selectFramedListGetD EB (0, 0)).comp (swapProduct LE_oneFaceScheduleProgram N_oneFaceScheduleProgram))).comp
    ((edgesProgram.comp (projectFirst XB N_oneFaceScheduleProgram)).fanout keptProgram)

theorem codeEdgesProgram_run (x : RawComponent) (k : ℕ) : codeEdgesProgram.run (x, k) =
    (stageCode x k).edges := by
  simp only [codeEdgesProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      retainedWordRow_run,
    swapProduct_run, selectFramedListGetD_run, edgesProgram_run, keptProgram_run, stageCode,
        List.getD_eq_getElem?_getD]

/-- A dart renumbered among the kept edges. -/
noncomputable def renumberClient : Program (List ℕ × (ℕ × Bool)) (ℕ × Bool)
    (prodBitEncoding LN_oneFaceScheduleProgram DB) DB :=
  ((firstIndexFramedList N_oneFaceScheduleProgram).comp (((projectFirst N_oneFaceScheduleProgram B_oneFaceScheduleProgram).comp (projectSecond LN_oneFaceScheduleProgram DB)).fanout
      (projectFirst LN_oneFaceScheduleProgram DB))).fanout
    ((projectSecond N_oneFaceScheduleProgram B_oneFaceScheduleProgram).comp (projectSecond LN_oneFaceScheduleProgram DB))

theorem renumberClient_run (x : RawComponent) (S : List ℕ) (a : ℕ × Bool) :
    renumberClient.run (keptEdges x S, a) = renumberDart x S a := by
  simp only [renumberClient, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    firstIndexFramedList_run, renumberDart]

/-- One row of the stage. -/
noncomputable def rowClient :
    Program ((List ℕ × List ℕ) × List (ℕ × Bool)) (List (ℕ × Bool))
      (prodBitEncoding (prodBitEncoding LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram) (listBitEncoding DB)) (listBitEncoding DB) := by
  let I := prodBitEncoding (prodBitEncoding LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram) (listBitEncoding DB)
  let filtered : Program _ _ I (listBitEncoding DB) :=
    retainedFramedFilter I DB (projectSecond _ _)
      (notProgram.comp (natMemberProgram.comp (((projectFirst N_oneFaceScheduleProgram B_oneFaceScheduleProgram).comp (projectSecond I DB)).fanout
        (((projectFirst LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectFirst _ _)).comp (projectFirst I DB)))))
  exact (retainedWordRow renumberClient).comp
    (((projectSecond LN_oneFaceScheduleProgram LN_oneFaceScheduleProgram).comp (projectFirst _ _)).fanout filtered)

/-- The rows of the stage. -/
noncomputable def stageRowsProgram : Program (RawComponent × ℕ) (List (List (ℕ × Bool))) SB
    (listBitEncoding (listBitEncoding DB)) :=
  (retainedWordRow rowClient).comp ((stageEdgesProgram.fanout keptProgram).fanout
      (rowsProgram.comp (projectFirst XB N_oneFaceScheduleProgram)))

theorem stageRowsProgram_run (x : RawComponent) (k : ℕ) : stageRowsProgram.run (x, k) =
    stageRows x k := by
  simp only [stageRowsProgram, rowClient, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    retainedWordRow_run, retainedFramedFilter_run, stageEdgesProgram_run, keptProgram_run,
        rowsProgram_run,
        natMemberProgram_run,
    notProgram_run, renumberClient_run, stageRows, decide_not]

/-- The face dart of the stage. -/
noncomputable def stageFaceDartProgram : Program (RawComponent × ℕ) (ℕ × Bool) SB DB :=
  renumberClient.comp (keptProgram.fanout ((divTwo.comp stageFaceNumberProgram).fanout
      (parity.comp stageFaceNumberProgram)))

theorem stageFaceDartProgram_run (x : RawComponent) (k : ℕ) : stageFaceDartProgram.run (x, k) =
    stageFaceDart x k := by
  simp only [stageFaceDartProgram, Program.comp_run, Program.fanout_run, keptProgram_run,
      divTwo_run,
      parity_run,
    stageFaceNumberProgram_run, renumberClient_run, stageFaceDart]

/-- **The stage data** in the nested list encoding. -/
noncomputable def stageLocal :
    Program (RawComponent × ℕ) (List ℕ × (((ℕ × List (ℕ × ℕ)) × List (List (ℕ × Bool))) ×
        (ℕ × Bool)))
      SB stageDataBits :=
  stageEdgesProgram.fanout ((((verticesProgram.comp (projectFirst XB N_oneFaceScheduleProgram)).fanout
      codeEdgesProgram).fanout
      stageRowsProgram).fanout
    stageFaceDartProgram)

theorem stageLocal_run (x : RawComponent) (k : ℕ) : stageLocal.run (x, k) = stageData x k := by
  simp only [stageLocal, Program.comp_run, Program.fanout_run, projectFirst_run,
      verticesProgram_run,
      stageEdgesProgram_run,
    codeEdgesProgram_run, stageRowsProgram_run, stageFaceDartProgram_run, stageData]
  rfl

/-! ### The programs -/

/-- **The schedule in polynomial time.** -/
noncomputable def schedulePrograms : SchedulePrograms where
  order := readingOrderLocal.comp componentRecode
  order_run x := by
    rw [Program.comp_run, componentRecode_run, readingOrderLocal_run]
  stage := stageLocal.comp (componentRecode.parallel (Program.identity natBitEncoding))
  stage_run x k := by
    rw [Program.comp_run, Program.parallel_run, componentRecode_run, Program.identity_run,
        stageLocal_run]

end SymPlGH.Paper.Witnesses
