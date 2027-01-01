module

public import SymPlGH.Even.Direct.TrackRunsW
public import SymPlGH.Even.Direct.OccAtProgram
public import SymPlGH.Even.Direct.DerivedCutsProgram
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Even.Direct.Cut.CutStartsProgram
public import SymPlGH.Even.Direct.Cut.CutSysPrograms5
public import SymPlGH.Even.Direct.SortKeyProgram
public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Even.Direct.White.WhiteBigonChordFlags
public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# The tables of the tracking elimination of the decorated replay as a program

See Section 12. The tables of the tracking elimination of the decorated replay
of a recipe datum (`tracksW`) are computed from the state, a list of starts and the cuts of the circles inside the
owners (`tracksProgram`, `tracksP_run`), with no word expanded:

* the length of the decorated replay from the cuts (`derivedLenProgram`);
* the wrappers of the ribbons from the table of the wrappers, and the number of ribbons;
* at a port, the number of runs is the length of the word of the wrapper of its ribbon in the replay of the starts
  (`occCountT`); the read runs are the positions of the starts on the ribbon, reflected at a dual port, in increasing
  order (`readRunsT`, `sortKey_dedup_readListAt`); the occurrence read at a run is found by one descent
  (`occAtProgram`), and the exposed end at its position by one pass over the words of the target of the owner reading
  the port (`vertexEndT`, `walkFoldProgram`), or is the end of the coupon node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run portListProgram portListProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run consP consP_run)
open SymPlGH.Record.Direct.DerivedProg (derivedLenProgram derivedLenProgram_run ribbonShadowProgram
  ribbonShadowProgram_run wrapperTableProgram wrapperAddr_program verticesP verticesP_run ribbonsP ribbonsP_run)
open SymPlGH.Record.Direct.JoinProg (sortKeyProgram sortKeyProgram_run)
open SymPlGH.Algorithm.Bands (sortKey sortKey_perm sortKey_sorted)

/-! ## The read runs of a port -/

/-- **The read runs of a port in increasing order**: the positions of the starts on its ribbon below the number of runs,
reflected at a dual port, without repetition and sorted, are the runs read at the starts. -/
theorem sortKey_dedup_readListAt (n : ℕ) (q : ℕ × Bool) (S : List StrandStart) :
    sortKey (fun j => j) ((dedupFramedList NB).run ((readListAt n q S).map Prod.fst)) =
      (List.range n).filter fun j => decide ((q.1, if q.2 then n - 1 - j else j) ∈ S) := by
  have hmem : ∀ j, j ∈ (readListAt n q S).map Prod.fst ↔ j < n ∧ (q.1, if q.2 then n - 1 - j else j) ∈ S := by
    intro j
    simp only [readListAt, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨x, ⟨s, hs, hsx⟩, rfl⟩
      by_cases hc : s.1 = q.1 ∧ s.2 < n
      · rw [ite_eq_left hc, Option.some.injEq] at hsx
        subst hsx
        have hs' : (q.1, if q.2 then n - 1 - (if q.2 then n - 1 - s.2 else s.2) else
            (if q.2 then n - 1 - s.2 else s.2)) = s := by
          obtain ⟨s1, s2⟩ := s
          obtain ⟨h1, h2⟩ := hc
          simp only at h1 h2
          subst h1
          cases q.2
          · simp
          · simp
            omega
        refine ⟨by split_ifs <;> omega, ?_⟩
        rw [hs']
        exact hs
      · rw [ite_eq_right hc] at hsx
        exact absurd hsx (by simp)
    · rintro ⟨hj, hs⟩
      refine ⟨(j, 1), ⟨(q.1, if q.2 then n - 1 - j else j), hs, ?_⟩, rfl⟩
      have hc : (q.1, if q.2 then n - 1 - j else j).1 = q.1 ∧ (q.1, if q.2 then n - 1 - j else j).2 < n :=
        ⟨rfl, by split_ifs <;> omega⟩
      rw [ite_eq_left hc]
      cases q.2
      · simp
      · simp
        omega
  have hDnd := dedupFramedList_run_nodup NB ((readListAt n q S).map Prod.fst)
  have hperm := sortKey_perm (fun j => j) ((dedupFramedList NB).run ((readListAt n q S).map Prod.fst))
  have hLnd := hperm.nodup_iff.mpr hDnd
  have hFnd : ((List.range n).filter fun j => decide ((q.1, if q.2 then n - 1 - j else j) ∈ S)).Nodup :=
    List.nodup_range.filter _
  have hp := (List.perm_ext_iff_of_nodup hLnd hFnd).mpr fun j => by
    rw [hperm.mem_iff, mem_dedupFramedList_run, hmem, List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (sortKey_sorted (fun j => j) _) (List.pairwise_le_range.filter _) hp

/-! ## The context of the runs -/

/-- **The context of the runs**: the state, the starts read, the context of the starts, the replay of the starts with
its wrappers, the lengths of its words and the table of the wrappers. -/
abbrev RunsCtx := MacroState × (List StrandStart × (SCtx × (DecoProgram × (List ℕ × List (ℕ × ℕ)))))

/-- The bit encoding of the run contexts. -/
abbrev runsCtxB : BitEncoding RunsCtx :=
  prodBitEncoding macroStateBits (prodBitEncoding (listBitEncoding sSB) (prodBitEncoding sCtxB
    (prodBitEncoding decoProgramBits (prodBitEncoding LNB tableB))))

/-- The context of the runs of a state, read at the starts `S`. -/
def runsCtxOf (S : List StrandStart) (p : MacroState) : RunsCtx :=
  (p, (S, (sCtxOf p, (ribbonShadow p, (lensOf (ribbonShadow p), wrapperTableProgram.run p)))))

/-- The number of runs of a port, from the context: the length of the word of the wrapper of its ribbon. -/
def occCountT (c : RunsCtx) (q : ℕ × Bool) : ℕ := c.2.2.2.2.1.getD (tableAddr c.2.2.2.2.2 q.1) 0

/-- The read runs of a port, from the context, in increasing order. -/
def readRunsT (c : RunsCtx) (q : ℕ × Bool) : List ℕ :=
  sortKey (fun j => j) ((dedupFramedList NB).run ((readListAt (occCountT c q) q c.2.1).map Prod.fst))

/-- The occurrence at a position of the word of the wrapper of a ribbon, from the context. -/
def occRawT (c : RunsCtx) (e j : ℕ) : ℕ × Bool := ((c.2.2.2.1.occs (tableAddr c.2.2.2.2.2 e))[j]?).getD (0, false)

/-- The occurrence read at a port position, from the context: reflected and turned at a dual port. -/
def occT (c : RunsCtx) (q : ℕ × Bool) (j : ℕ) : ℕ × Bool :=
  if q.2 then ((occRawT c q.1 (occCountT c q - 1 - j)).1, !(occRawT c q.1 (occCountT c q - 1 - j)).2)
  else occRawT c q.1 j

/-- The exposed end at a position of a port of a node, from the context: at an owner the end of its target there, found
by one pass over the words of the target, else the end of the node. -/
def vertexEndT (c : RunsCtx) (v k j : ℕ) : CEnd :=
  match (vertexAt c.1 v).1 with
  | .inr r =>
      match (((tgtBlocks r).map fun wb => (wb, wordLenT c.2.2.1 wb.1)).foldl walkStep
          (portOffT c.2.2.1 (vertexAt c.1 v).2 k + j, none)).2 with
      | some x => .own x.1 x.2
      | none => .term v k j
  | .inl _ => .term v k j

/-- The exposed end at a port position, from the context, at the node reading the port. -/
def endT (c : RunsCtx) (q : ℕ × Bool) (j : ℕ) : CEnd :=
  match portVertex c.1 q with
  | some vk => vertexEndT c vk.1 vk.2 j
  | none => .term 0 0 0

/-- **The runs of a port, from the context.** -/
def portRunsT (c : RunsCtx) (q : ℕ × Bool) : TrackRuns :=
  (occCountT c q, (readRunsT c q).map fun j =>
    (j, (!(occT c q j).2, (((occT c q j).1, 0, (occT c q j).2), endT c q j))))

section Ctx

variable (S : List StrandStart) (p : MacroState)

/-- The occurrence count of the context of a replay is the number of ribbon occurrences. -/
theorem occCountT_ctx (q : ℕ × Bool) : occCountT (runsCtxOf S p) q = (ribOccs p q.1).length := by
  unfold occCountT runsCtxOf ribOccs
  simp only
  rw [lensOf_getD, ← wrapperAddr_program, length_occs]
  rfl

/-- The read runs of the context of a replay at a port are the indices whose ribbon position,
    mirrored for a flipped port, lies in `S`. -/
theorem readRunsT_ctx (q : ℕ × Bool) :
    readRunsT (runsCtxOf S p) q = (List.range (ribOccs p q.1).length).filter fun j =>
      decide ((q.1, if q.2 then (ribOccs p q.1).length - 1 - j else j) ∈ S) := by
  unfold readRunsT
  rw [sortKey_dedup_readListAt, occCountT_ctx]
  rfl

/-- The occurrence of the context of a replay is the port occurrence. -/
theorem occT_ctx (q : ℕ × Bool) (j : ℕ) : occT (runsCtxOf S p) q j = portOcc p q j := by
  unfold occT occRawT portOcc
  rw [occCountT_ctx]
  have ha : tableAddr (runsCtxOf S p).2.2.2.2.2 q.1 = wrapperAddr p q.1 := (wrapperAddr_program p ▸ rfl)
  have hps : (runsCtxOf S p).2.2.2.1 = ribbonShadow p := rfl
  rw [ha, hps]
  simp only [List.getD_eq_getElem?_getD, ribOccs]

/-- The vertex end of the context of a replay is the exposed end. -/
theorem vertexEndT_ctx (v k j : ℕ) : vertexEndT (runsCtxOf S p) v k j = exposedEnd p v k j := by
  unfold vertexEndT exposedEnd
  have hc : (runsCtxOf S p).1 = p := rfl
  have hs : (runsCtxOf S p).2.2.1 = sCtxOf p := rfl
  rw [hc, hs]
  cases (vertexAt p v).1 with
  | inl l => rfl
  | inr r =>
    have hoff : portOffT (sCtxOf p) (vertexAt p v).2 k = portOffset p v k := by
      unfold portOffT portOffset
      rw [portLenT_sCtxOf]
    have hw := foldl_walkStep (wordLenT (sCtxOf p)) (tgtBlocks r) (portOffset p v k + j)
    have hl : wordLenT (sCtxOf p) = fun w => (p.1.1.word w).length := funext (wordLenT_sCtxOf p)
    rw [hl, tgtEndWalk_eq] at hw
    simp only
    rw [hoff, hl, hw]
    cases (Expr.tgtEnds p.1.1 r)[portOffset p v k + j]? <;> rfl

/-- The end of the context of a replay is the run end. -/
theorem endT_ctx (q : ℕ × Bool) (j : ℕ) : endT (runsCtxOf S p) q j = runEndW p q j := by
  unfold endT runEndW
  have hc : (runsCtxOf S p).1 = p := rfl
  rw [hc]
  cases portVertex p q with
  | none => rfl
  | some vk => exact vertexEndT_ctx S p vk.1 vk.2 j

/-- **The runs of a port from the context of a state are its runs from the replay of the starts.** -/
theorem portRunsT_ctx (q : ℕ × Bool) : portRunsT (runsCtxOf S p) q = portRunsW p S q := by
  unfold portRunsT portRunsW
  rw [occCountT_ctx, readRunsT_ctx]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [occT_ctx, endT_ctx]

/-- The ribbons of the ports of the nodes of a state, in order. -/
theorem trackRibs_eq : trackRibs p = portList p.1.2.2 := by
  unfold trackRibs
  rw [← flags_map_fst, flatMap_eq_range p.1.2.2 (.inl 0, []) Prod.snd]
  rfl

end Ctx

/-! ## The context as a program -/

section Fields

variable {I : Type} {eI : BitEncoding I} (c : Program I RunsCtx eI runsCtxB)

/-- The state of the context. -/
def rcSt : Program I MacroState eI macroStateBits := (projectFirst _ _).comp c

/-- The starts of the context. -/
def rcSts : Program I (List StrandStart) eI (listBitEncoding sSB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp c)

/-- The context of the starts of the context. -/
def rcSc : Program I SCtx eI sCtxB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c))

/-- The replay of the starts with its wrappers of the context. -/
def rcPs : Program I DecoProgram eI decoProgramBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c)))

/-- The lengths of the words of the replay and the table of the wrappers of the context. -/
def rcLt : Program I (List ℕ × List (ℕ × ℕ)) eI (prodBitEncoding LNB tableB) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c)))

/-- The table of the wrappers of the context. -/
def rcWtab : Program I (List (ℕ × ℕ)) eI tableB := (projectSecond _ _).comp (rcLt c)

/-- Running the program `rcSt c` on `i` returns `(c.run i).1`. -/
@[simp] theorem rcSt_run (i : I) : (rcSt c).run i = (c.run i).1 := rfl
/-- Running the program `rcSts c` on `i` returns `(c.run i).2.1`. -/
@[simp] theorem rcSts_run (i : I) : (rcSts c).run i = (c.run i).2.1 := rfl
/-- Running the program `rcSc c` on `i` returns `(c.run i).2.2.1`. -/
@[simp] theorem rcSc_run (i : I) : (rcSc c).run i = (c.run i).2.2.1 := rfl
/-- Running the program `rcPs c` on `i` returns `(c.run i).2.2.2.1`. -/
@[simp] theorem rcPs_run (i : I) : (rcPs c).run i = (c.run i).2.2.2.1 := rfl
/-- Running the program `rcLt c` on `i` returns `(c.run i).2.2.2.2`. -/
@[simp] theorem rcLt_run (i : I) : (rcLt c).run i = (c.run i).2.2.2.2 := rfl
/-- Running the program `rcWtab c` on `i` returns `(c.run i).2.2.2.2.2`. -/
@[simp] theorem rcWtab_run (i : I) : (rcWtab c).run i = (c.run i).2.2.2.2.2 := rfl

/-- **The context of the runs** as a program, from a program of the state and a program of the starts. -/
def runsCtxProgram (stP : Program I MacroState eI macroStateBits)
    (stsP : Program I (List StrandStart) eI (listBitEncoding sSB)) : Program I RunsCtx eI runsCtxB :=
  let sh := ribbonShadowProgram.comp stP
  stP.fanout (stsP.fanout ((sCtxProgram.comp stP).fanout (sh.fanout ((lensProgram.comp sh).fanout
    (wrapperTableProgram.comp stP)))))

/-- Running the program `runsCtxProgram stP stsP` on `i` returns `runsCtxOf (stsP.run i) (stP.run i)`. -/
@[simp] theorem runsCtxProgram_run (stP : Program I MacroState eI macroStateBits)
    (stsP : Program I (List StrandStart) eI (listBitEncoding sSB)) (i : I) :
    (runsCtxProgram stP stsP).run i = runsCtxOf (stsP.run i) (stP.run i) := by
  simp only [runsCtxProgram, Program.fanout_run, Program.comp_run, sCtxProgram_run, ribbonShadowProgram_run, lensProgram_run]
  rfl

end Fields

/-! ## The runs of a port as a program -/

/-- The encoding of a port with the context. -/
abbrev runsQB : BitEncoding ((ℕ × Bool) × RunsCtx) := prodBitEncoding PB runsCtxB

/-- The encoding of a position with a port and the context. -/
abbrev runsJQB : BitEncoding (ℕ × ((ℕ × Bool) × RunsCtx)) := prodBitEncoding NB runsQB

/-- **The number of runs of a port**, input `(q, ctx)`. -/
def occCountProgram : Program ((ℕ × Bool) × RunsCtx) ℕ runsQB NB :=
  portLenProgram.comp ((projectFirst PB runsCtxB).fanout (rcLt (projectSecond PB runsCtxB)))

/-- Running the program `occCountProgram` on `(q, c)` returns `occCountT c q`. -/
theorem occCountProgram_run (q : ℕ × Bool) (c : RunsCtx) : occCountProgram.run (q, c) = occCountT c q := by
  obtain ⟨st, S, sc, ps, lens, tbl⟩ := c
  simp only [occCountProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, rcLt_run,
    portLenProgram_run]
  rfl

/-- **The read runs of a port in increasing order**, input `(q, ctx)`. -/
def readRunsProgram : Program ((ℕ × Bool) × RunsCtx) (List ℕ) runsQB (listBitEncoding NB) :=
  let rl : Program _ (List (ℕ × ℕ)) runsQB (listBitEncoding (prodBitEncoding NB NB)) :=
    readListAtProgram.comp (((projectFirst PB runsCtxB).fanout occCountProgram).fanout (rcSts (projectSecond PB runsCtxB)))
  let js : Program _ (List ℕ) runsQB (listBitEncoding NB) :=
    (dedupFramedList NB).comp ((mapFramedList (projectFirst NB NB)).comp rl)
  (sortKeyProgram (projectFirst NB unitBitEncoding)).comp (js.fanout (constant runsQB unitBitEncoding ()))

/-- Running the program `readRunsProgram` on `(q, c)` returns `readRunsT c q`. -/
theorem readRunsProgram_run (q : ℕ × Bool) (c : RunsCtx) : readRunsProgram.run (q, c) = readRunsT c q := by
  simp only [readRunsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, rcSts_run,
    occCountProgram_run, readListAtProgram_run, constant_run, sortKeyProgram_run, mapFramedList_run]
  rfl

/-- **The occurrence read at a port position**, input `(j, (q, ctx))`. -/
def portOccProgram : Program (ℕ × ((ℕ × Bool) × RunsCtx)) (ℕ × Bool) runsJQB occB :=
  let j : Program _ ℕ runsJQB NB := entProgram NB
  let q : Program _ (ℕ × Bool) runsJQB PB := inProgram (projectFirst PB runsCtxB)
  let c : Program _ RunsCtx runsJQB runsCtxB := inProgram (projectSecond PB runsCtxB)
  let b : Program _ Bool runsJQB BB := (projectSecond NB BB).comp q
  let n : Program _ ℕ runsJQB NB := inProgram occCountProgram
  let jr : Program _ ℕ runsJQB NB := ifProgram b (subP (subP n (natProgram 1)) j) j
  let a : Program _ ℕ runsJQB NB := tableAddrProgram.comp (((projectFirst NB BB).comp q).fanout (rcWtab c))
  let occ : Program _ (ℕ × Bool) runsJQB occB :=
    (optionGetD occB (0, false)).comp (occAtProgram.comp ((rcPs c).fanout (a.fanout jr)))
  ifProgram b (((projectFirst NB BB).comp occ).fanout (notP ((projectSecond NB BB).comp occ))) occ

/-- Running the program `portOccProgram` on `(j, (q, c))` returns `occT c q j`. -/
theorem portOccProgram_run (j : ℕ) (q : ℕ × Bool) (c : RunsCtx) : portOccProgram.run (j, (q, c)) = occT c q j := by
  simp only [portOccProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run,
    inProgram_run, subP_run, natProgram_run, occCountProgram_run, tableAddrProgram_run, rcWtab_run, rcPs_run, occAtProgram_run,
    optionGetD_run, notP_run]
  unfold occT occRawT
  cases q.2 <;> rfl

/-- The encoding of a node and a port index with a position, a port and the context. -/
abbrev runsVKB : BitEncoding ((ℕ × ℕ) × (ℕ × ((ℕ × Bool) × RunsCtx))) := prodBitEncoding (prodBitEncoding NB NB) runsJQB

/-- **The exposed end at a position of a port of a node**, input `((v, k), (j, (q, ctx)))`. -/
def vertexEndProgram : Program ((ℕ × ℕ) × (ℕ × ((ℕ × Bool) × RunsCtx))) CEnd runsVKB cEndBits :=
  let vk : Program _ (ℕ × ℕ) runsVKB (prodBitEncoding NB NB) := projectFirst _ _
  let v : Program _ ℕ runsVKB NB := (projectFirst NB NB).comp vk
  let k : Program _ ℕ runsVKB NB := (projectSecond NB NB).comp vk
  let j : Program _ ℕ runsVKB NB := (projectFirst NB runsQB).comp (projectSecond _ _)
  let c : Program _ RunsCtx runsVKB runsCtxB := (projectSecond PB runsCtxB).comp ((projectSecond NB runsQB).comp
    (projectSecond _ _))
  let vtx : Program _ MacroVertex runsVKB macroVertexBits :=
    (selectFramedListGetD macroVertexBits (.inl 0, [])).comp (v.fanout (verticesP.comp (rcSt c)))
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) runsVKB _ :=
    kindProgram.comp ((projectFirst _ RB).comp vtx)
  let J := prodBitEncoding exprBits runsVKB
  let r : Program (SymPlGH.Record.Direct.Expr × _) SymPlGH.Record.Direct.Expr J exprBits := projectFirst _ _
  let sc : Program (SymPlGH.Record.Direct.Expr × _) SCtx J sCtxB := inProgram (rcSc c)
  let lt : Program (SymPlGH.Record.Direct.Expr × _) (List ℕ × List (ℕ × ℕ)) J (prodBitEncoding LNB tableB) :=
    (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sc))
  let L : Program (SymPlGH.Record.Direct.Expr × _) ℕ J NB :=
    (projectSecond _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sc))
  let lens : Program (SymPlGH.Record.Direct.Expr × _) (List ℕ) J LNB := (projectFirst LNB tableB).comp lt
  let wl : Program (SymPlGH.Record.Direct.Expr × _) (List ((ℕ × Bool) × ℕ)) J (listBitEncoding wordLenB) :=
    mapWithProgram (tgtBlocksProgram.comp r) ((entProgram PB).fanout ((selectFramedListGetD NB 0).comp
      ((minNatural.comp (((projectFirst NB BB).comp (entProgram (eI := J) PB)).fanout (inProgram L))).fanout (inProgram lens))))
  let ports : Program (SymPlGH.Record.Direct.Expr × _) (List (ℕ × Bool)) J RB := (projectSecond _ RB).comp (inProgram vtx)
  let plens : Program (SymPlGH.Record.Direct.Expr × _) (List ℕ) J LNB :=
    mapWithProgram ports (portLenProgram.comp ((entProgram PB).fanout (inProgram lt)))
  let off : Program (SymPlGH.Record.Direct.Expr × _) ℕ J NB :=
    naturalListSum.comp ((takeFramedList NB).comp ((inProgram k).fanout plens))
  let res : Program (SymPlGH.Record.Direct.Expr × _) (Option ((ℕ × ℕ) × Bool)) J (optionBitEncoding EndB) :=
    (projectSecond NB _).comp (walkFoldProgram.comp (((addP off (inProgram j)).fanout (constant _ _ none)).fanout wl))
  let own : Program (SymPlGH.Record.Direct.Expr × _) CEnd J cEndBits :=
    optCase res ((0, 0), false)
      (ownEndProgram ((projectFirst _ BB).comp (entProgram (eI := J) EndB)) ((projectSecond _ BB).comp (entProgram (eI := J) EndB)))
      (termEndProgram (inProgram v) (inProgram k) (inProgram j))
  optCase ((projectSecond _ _).comp kinds) (.identity 0) own (termEndProgram v k j)

/-- Running the program `vertexEndProgram` on `((v, k), (j, (q, c)))` returns `vertexEndT c v k j`. -/
theorem vertexEndProgram_run (v k j : ℕ) (q : ℕ × Bool) (c : RunsCtx) :
    vertexEndProgram.run ((v, k), (j, (q, c))) = vertexEndT c v k j := by
  obtain ⟨st, S, ⟨ts, sts, ⟨lens, tbl⟩, L⟩, ps, lns, wt⟩ := c
  have hvtx : st.1.2.2[v]?.getD (.inl 0, []) = vertexAt st v := by
    unfold vertexAt
    rw [List.getD_eq_getElem?_getD]
  simp only [vertexEndProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, selectFramedListGetD_run,
    verticesP_run, rcSt_run, hvtx]
  unfold vertexEndT
  rcases hv : vertexAt st v with ⟨kind, row⟩
  cases kind with
  | inl l =>
    simp [kindProgram, twoWaySumProgram_run_inl, optionSome_run, constant_run]
  | inr r =>
    simp only [kindProgram, twoWaySumProgram_run_inr, Program.fanout_run, optionSome_run, constant_run]
    rw [optCase_run]
    have hpl : portLenT (ts, sts, (lens, tbl), L) = fun a => lens[tableAddr tbl a.1]?.getD 0 :=
      funext fun _ => List.getD_eq_getElem?_getD
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run, inProgram_run,
      entProgram_run, mapWithProgram_run, tgtBlocksProgram_run, selectFramedListGetD_run, minNatural_run, portLenProgram_run,
      takeFramedList_run, naturalListSum_run, addP_run, walkFoldProgram_run, rcSc_run, rcSt_run, verticesP_run, hvtx,
      hv, portOffT, hpl, wordLenT, List.map_take, List.getD_eq_getElem?_getD]
    split
    · rename_i x hx
      rw [hx]
      rfl
    · rename_i hx
      rw [hx]
      rfl

/-- **The exposed end at a port position**, input `(j, (q, ctx))`: at the node reading the port. -/
def portEndP : Program (ℕ × ((ℕ × Bool) × RunsCtx)) CEnd runsJQB cEndBits :=
  let q : Program _ (ℕ × Bool) runsJQB PB := inProgram (projectFirst PB runsCtxB)
  let c : Program _ RunsCtx runsJQB runsCtxB := inProgram (projectSecond PB runsCtxB)
  optCase (portVertexProgram (verticesP.comp (rcSt c)) q) (0, 0) vertexEndProgram (termEndProgram (natProgram 0) (natProgram 0) (natProgram 0))

/-- Running the program `portEndP` on `(j, (q, c))` returns `endT c q j`. -/
theorem portEndP_run (j : ℕ) (q : ℕ × Bool) (c : RunsCtx) : portEndP.run (j, (q, c)) = endT c q j := by
  simp only [portEndP]
  rw [optCase_run, portVertexProgram_run _ _ c.1 _ rfl]
  simp only [inProgram_run, projectFirst_run]
  unfold endT
  cases portVertex c.1 q with
  | none => simp [termEndProgram_run, natProgram_run]
  | some vk => exact vertexEndProgram_run vk.1 vk.2 j q c

/-- **The entry of a read run of a port**, input `(j, (q, ctx))`: the run, its entering flag, its letter and the
exposed end at its position. -/
def runEntryProgram : Program (ℕ × ((ℕ × Bool) × RunsCtx)) (ℕ × (Bool × ((ℕ × ℕ × Bool) × CEnd))) runsJQB
    (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding cellBits cEndBits))) :=
  (entProgram NB).fanout ((notP ((projectSecond NB BB).comp portOccProgram)).fanout
    ((((projectFirst NB BB).comp portOccProgram).fanout ((natProgram 0).fanout ((projectSecond NB BB).comp portOccProgram))).fanout
      portEndP))

/-- Running the program `runEntryProgram` on `(j, (q, c))` returns `(j, (!(occT c q j).2, (((occT c q
j).1, 0, (occT c q j).2), endT c q j)))`. -/
theorem runEntryProgram_run (j : ℕ) (q : ℕ × Bool) (c : RunsCtx) :
    runEntryProgram.run (j, (q, c)) = (j, (!(occT c q j).2, (((occT c q j).1, 0, (occT c q j).2), endT c q j))) := by
  simp only [runEntryProgram, Program.fanout_run, Program.comp_run, entProgram_run, notP_run, projectFirst_run,
    projectSecond_run, natProgram_run, portOccProgram_run, portEndP_run]

/-- **The runs of a port**, input `(q, ctx)`. -/
def portRunsProgram : Program ((ℕ × Bool) × RunsCtx) TrackRuns runsQB trackRunsBits :=
  occCountProgram.fanout (mapWithProgram readRunsProgram runEntryProgram)

/-- Running the program `portRunsProgram` on `(q, c)` returns `portRunsT c q`. -/
theorem portRunsProgram_run (q : ℕ × Bool) (c : RunsCtx) : portRunsProgram.run (q, c) = portRunsT c q := by
  simp only [portRunsProgram, Program.fanout_run, mapWithProgram_run, occCountProgram_run, readRunsProgram_run, runEntryProgram_run]
  rfl

/-! ## The tables as a program -/

/-- The fields of the tables of the tracking elimination. -/
abbrev TrackTuple := ℕ × List (ℕ × ℕ) × ℕ × List ((ℕ × Bool) × TrackRuns)

/-- **The tables of the tracking elimination from their fields**, as a program. -/
def ttOfTupleProgram {I : Type} {eI : BitEncoding I} (t : Program I TrackTuple eI trackTupleBits) :
    Program I TrackTables eI trackTablesBits :=
  Program.ofEncodedWord trackTablesBits ((encodeAsBits trackTupleBits).comp t)
    (fun i => ⟨(t.run i).1, (t.run i).2.1, (t.run i).2.2.1, (t.run i).2.2.2⟩) fun _ => rfl

/-- Running the program `ttOfTupleProgram t` on `i` returns `⟨(t.run i).1, (t.run i).2.1, (t.run i).2.2.1,
(t.run i).2.2.2⟩`. -/
@[simp] theorem ttOfTupleProgram_run {I : Type} {eI : BitEncoding I} (t : Program I TrackTuple eI trackTupleBits) (i : I) :
    (ttOfTupleProgram t).run i = ⟨(t.run i).1, (t.run i).2.1, (t.run i).2.2.1, (t.run i).2.2.2⟩ := rfl

/-- **The fields of the tables of the tracking elimination**, input `(ctx, e0)`: the address of the empty word, the
wrappers of the ribbons of the ports, the number of ribbons in unary, and the runs of the two ports of every ribbon of
a port. -/
def tracksTupleProgram : Program (RunsCtx × ℕ) TrackTuple (prodBitEncoding runsCtxB NB) trackTupleBits :=
  let I := prodBitEncoding runsCtxB NB
  let c : Program _ RunsCtx I runsCtxB := projectFirst _ _
  let ribs : Program _ (List ℕ) I (listBitEncoding NB) := portListProgram (verticesP.comp (rcSt c))
  let addr : Program _ (List (ℕ × ℕ)) I tableB :=
    mapWithProgram ribs ((entProgram NB).fanout (tableAddrProgram.comp ((entProgram NB).fanout (inProgram (rcWtab c)))))
  let steps : Program _ ℕ I unaryNatBitEncoding :=
    (framedListLengthUnary (prodBitEncoding NB NB)).comp (ribbonsP.comp (rcSt c))
  let ports : Program _ (List (ℕ × Bool)) I RB := flatMapWithProgram ribs (consP ((entProgram NB).fanout (constant _ BB false))
    (consP ((entProgram NB).fanout (constant _ BB true)) (constant _ RB [])))
  let runs : Program _ (List ((ℕ × Bool) × TrackRuns)) I (listBitEncoding (prodBitEncoding PB trackRunsBits)) :=
    mapWithProgram ports ((entProgram PB).fanout (portRunsProgram.comp ((entProgram PB).fanout (inProgram c))))
  (projectSecond runsCtxB NB).fanout (addr.fanout (steps.fanout runs))

/-- Running the tracking tuple program returns the tuple of the tracking tables. -/
theorem tracksTupleProgram_run (c : RunsCtx) (e0 : ℕ) :
    tracksTupleProgram.run (c, e0) = (e0, (portList c.1.1.2.2).map (fun e => (e, tableAddr c.2.2.2.2.2 e)),
      c.1.1.2.1.length, ((portList c.1.1.2.2).flatMap fun e => [(e, false), (e, true)]).map fun q =>
        (q, portRunsT c q)) := by
  simp only [tracksTupleProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, mapWithProgram_run,
    portListProgram_run, verticesP_run, rcSt_run, rcWtab_run, entProgram_run, inProgram_run, tableAddrProgram_run, ribbonsP_run,
    framedListLengthUnary_run, flatMapWithProgram_run, consP_run, constant_run, portRunsProgram_run]

section Tables

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I)

/-- **The tables of the tracking elimination as a program**, input `(B, p)`, the runs read at the starts computed by
`stsP`: the cuts of the circles inside the owners below twice the bound `B` give the length of the decorated replay. -/
def tracksProgram (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB)) :
    Program (List Unit × MacroState) TrackTables circleInB trackTablesBits :=
  let st : Program _ MacroState circleInB macroStateBits := projectSecond UB MSB
  ttOfTupleProgram (tracksTupleProgram.comp ((runsCtxProgram st stsP).fanout (derivedLenProgram.comp (st.fanout (circleCutsProgram O)))))

/-- **The program of the tables of the tracking elimination computes them**
(Lemmas 14.34 and 14.37): for a recipe datum whose
cuts are the cuts of the circles inside the owners, when the owners are typed for their circles, the rails are closed
under the dual and the state has at most as many cuts as the bound, the output is the tables of the tracking
elimination of its decorated replay, the runs read at the starts computed by `stsP`. -/
theorem tracksP_run (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))
    (hrail : ∀ a, rail (dualLetter a) = rail a) {B : List Unit} {p : MacroState}
    (hp : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc rail p).length ≤ B.length) (dd : MacroState → RecipeDatum)
    (hdd : (dd p).cuts = circleCuts listOne tsrc rail p) :
    (tracksProgram O stsP).run (B, p) = tracksW dd (stsP.run (B, p)) p := by
  have hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p := fun s hs => by
    rw [hdd] at hs
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hs
    obtain ⟨r, hr, ha⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hx
    exact recipeAddrs_of_owner hv hr ha
  have he0 : derivedLenProgram.run (p, (circleCutsProgram O).run (B, p)) = (derivedProg dd p).length := by
    rw [circleCutsProgram_run O hrail hp hB, ← hdd, derivedLenProgram_run dd p hcuts]
  simp only [tracksProgram, ttOfTupleProgram_run, Program.comp_run, Program.fanout_run, runsCtxProgram_run, projectSecond_run,
    tracksTupleProgram_run]
  rw [he0]
  unfold tracksW trackPorts
  have hc : (runsCtxOf (stsP.run (B, p)) p).1 = p := rfl
  have hw : (runsCtxOf (stsP.run (B, p)) p).2.2.2.2.2 = wrapperTableProgram.run p := rfl
  rw [hc, hw, trackRibs_eq, ← wrapperAddr_program]
  congr 1
  · simp [Macro.ribbonNames]
  · refine List.map_congr_left fun q _ => ?_
    rw [portRunsT_ctx]

end Tables

end SymPlGH.Record.Direct.CutGraph
