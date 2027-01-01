module

public import SymPlGH.Paper.Section14RecordProgramClearBareRun
public import SymPlGH.Paper.Section14RecordProgramShadedParts
public import SymPlGH.Paper.Section14RecordProgramOpsRerootRun

/-!
# The tree of the vertex to clear, by machines (proof of Theorem 14.10, `Clearing`; proof of Lemma 14.11)

On a record of the shape of the run: the vertex record holding a dart is found by the orbit of the rotation
(`hubIndexP`); the sector of a white corner is found among the odd powers of `L⁻¹`, read off one table of `L⁻¹`
after its first step (`sectorOfP`); the tree of the vertex is re-rooted at the black corner (`clearRerootP`) and made
bare by the machine of the clearing (`clearDataP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  notP notP_run)

/-! ## Darts -/

theorem DartCode.sameVertex_eq (c : DartCode) (h : c.count ≤ c.left.length + 1) (i j : ℕ) :
    c.sameVertex i j = decide (j ∈ c.orbit c.L i) := by
  have hm : min (c.count + 1) (c.left.length + 2) = c.count + 1 := by omega
  simp only [DartCode.sameVertex, DartCode.orbit, hm]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, List.mem_map]
  simp only [beq_iff_eq]

theorem DartCode.lpre_lt (c : DartCode) (x : ℕ) (h : c.Lpre x ≠ x) : c.Lpre x < c.count := by
  unfold DartCode.Lpre at h ⊢
  rcases e : (List.range c.count).find? (fun j => decide (c.L j = x)) with _ | j
  · rw [e] at h; exact absurd rfl h
  · have := List.mem_of_find?_eq_some e
    simpa using this

theorem DartCode.lpre_iterate_lt (c : DartCode) {y : ℕ} (hy : y < c.count) : ∀ k, c.Lpre^[k] y < c.count
  | 0 => hy
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := c.lpre_iterate_lt hy k
    by_cases h : c.Lpre (c.Lpre^[k] y) = c.Lpre^[k] y
    · rw [h]; exact ih
    · exact c.lpre_lt _ h

theorem DartCode.lpre_iterate_fixed (c : DartCode) {x : ℕ} (h : c.Lpre x = x) : ∀ k, c.Lpre^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', c.lpre_iterate_fixed h k, h]

theorem find?_range_beq (f : ℕ → ℕ) (i : ℕ) : ∀ n : ℕ, (List.range n).find? (fun j => f j == i) =
    if i ∈ (List.range n).map f then some (((List.range n).map f).idxOf i) else none
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.find?_append, find?_range_beq f i n, List.map_append, List.map_singleton]
    by_cases h : i ∈ (List.range n).map f
    · rw [if_pos h, if_pos (List.mem_append_left _ h), List.idxOf_append_of_mem h]; rfl
    · rw [if_neg h, Option.none_or]
      have hl : ((List.range n).map f).length = n := by simp
      by_cases hn : f n = i
      · rw [if_pos (List.mem_append_right _ (by simp [hn])), List.idxOf_append_of_notMem h, hl]
        simp [hn]
      · have : ¬ i ∈ (List.range n).map f ++ [f n] := by
          simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h, fun e => hn e.symm⟩
        rw [if_neg this]
        simp [hn]

section Machines

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

/-- **The place of the vertex record holding a dart.** -/
def hubIndexP (x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (vertexTreesP r) (ifProgram (memP (inProgram x) (orbitLP (graphP (inProgram r))
    ((projectFirst NB rtreeBits).comp (entProgram vtreeBits)))) (natProgram 1) (natProgram 0)))

theorem hubIndexP_run (x : Program I ℕ eI NB) (i : I)
    (h : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1) :
    (hubIndexP r x).run i = (r.run i).hubIndex (x.run i) := by
  rw [Record.hubIndex, findIdx_eq_idxOf_ones]
  simp only [hubIndexP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, memP_run, inProgram_run, orbitLP_run, graphP_run,
    Program.comp_run, Function.comp_apply, entProgram_run, projectFirst_run, vertexTreesP_run,
    DartCode.sameVertex_eq _ h]

/-- The table of `L⁻¹` on the darts and as many more numbers as twice the sectors and two. -/
def linvTableP {A : Type} {eA : BitEncoding A} (secs : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List ℕ) eI LNB :=
  mapWithProgram (indicesP (appP (shapeDartsP r) (appP (indicesP secs) (appP (indicesP secs) (constant _ LNB [0, 0])))))
    (lpreP (inProgram r) (entProgram NB))

/-- **The odd powers of `L⁻¹` at a dart**, `L⁻¹ x, L⁻³ x, …`, one for each sector: after the first step, read off the
table of `L⁻¹`. -/
def linvOddP {A : Type} {eA : BitEncoding A} (x : Program I ℕ eI NB) (secs : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List ℕ) eI LNB :=
  mapWithProgram (indicesP secs) (ifProgram (eqP (inProgram (lpreP r x)) (inProgram x)) (inProgram x)
    (getDP (addP (entProgram NB) (entProgram NB)) (inProgram ((tableIteratesProgram rotStepProgram).comp
      ((lpreP r x).fanout ((linvTableP r secs).fanout (constant _ LNB []))))) 0))

theorem linvOddP_run {A : Type} {eA : BitEncoding A} (x : Program I ℕ eI NB)
    (secs : Program I (List A) eI (listBitEncoding eA)) (i : I)
    (h : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1) :
    (linvOddP r x secs).run i =
      (List.range (secs.run i).length).map fun j => (r.run i).graph.Linv^[2 * j + 1] (x.run i) := by
  have hm : min (r.run i).graph.count ((r.run i).graph.left.length + 1) = (r.run i).graph.count :=
    Nat.min_eq_left h
  have htab : (linvTableP r secs).run i =
      (List.range ((r.run i).graph.count + ((secs.run i).length + ((secs.run i).length + 2)))).map
        (r.run i).graph.Lpre := by
    simp only [linvTableP, mapWithProgram_run, indicesP_run, appP_run, shapeDartsP_run, constant_run, List.length_append,
      List.length_range, hm, List.length_cons, List.length_nil]
    apply List.map_congr_left; intro e _
    exact lpreP_run (inProgram r) (entProgram NB) (e, i) h
  simp only [linvOddP, mapWithProgram_run, indicesP_run, ifProgram_run, eqP_run, inProgram_run, lpreP_run r x i h, getDP_run,
    addP_run, entProgram_run, Program.comp_run, Function.comp_apply, Program.fanout_run, constant_run,
    tableIteratesProgram_run rotStepProgram rotStepP_size, htab]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [Function.iterate_succ_apply]
  change (if decide ((r.run i).graph.Lpre (x.run i) = x.run i) = true then _ else _) =
    (r.run i).graph.Lpre^[2 * j] ((r.run i).graph.Lpre (x.run i))
  by_cases hx : (r.run i).graph.Lpre (x.run i) = x.run i
  · simp only [hx, decide_true, if_true]; rw [(r.run i).graph.lpre_iterate_fixed hx]
  · simp only [hx, decide_false, Bool.false_eq_true, if_false]
    have hy := (r.run i).graph.lpre_lt _ hx
    set y := (r.run i).graph.Lpre (x.run i)
    set B := (r.run i).graph.count + ((secs.run i).length + ((secs.run i).length + 2))
    have hit : ∀ k, (fun e => rotStepProgram.run (e, ((List.range B).map (r.run i).graph.Lpre, ([] : List ℕ))))^[k] y =
        (r.run i).graph.Lpre^[k] y := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', rotStepProgram_run]
        have := (r.run i).graph.lpre_iterate_lt hy k
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, show j + j = 2 * j by omega,
      hit]

/-- **The sector of a white corner** (`DartCode.sectorOf`), from the odd powers of `L⁻¹`. -/
def sectorOfP {A : Type} {eA : BitEncoding A} (x : Program I ℕ eI NB) (secs : Program I (List A) eI (listBitEncoding eA))
    (d : Program I ℕ eI NB) : Program I (Option ℕ) eI optNB :=
  ifProgram (memP d (linvOddP r x secs)) ((optionSome NB).comp (idxOfProgram d (linvOddP r x secs))) (constant _ optNB none)

theorem sectorOfP_run {A : Type} {eA : BitEncoding A} (x : Program I ℕ eI NB)
    (secs : Program I (List A) eI (listBitEncoding eA)) (d : Program I ℕ eI NB) (i : I)
    (h : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1) :
    (sectorOfP r x secs d).run i = (r.run i).graph.sectorOf (x.run i) (secs.run i).length (d.run i) := by
  simp only [sectorOfP, ifProgram_run, memP_run, idxOfProgram_run, linvOddP_run r x secs i h, Program.comp_run,
    Function.comp_apply, optionSome_run, constant_run]
  rw [DartCode.sectorOf, find?_range_beq]
  simp only [decide_eq_true_eq]

/-- Both tests hold. -/
def cdAndP {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) : Program J Bool eJ BB :=
  ifProgram x y (constant _ BB false)

@[simp] theorem cdAndP_run {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) (j : J) :
    (cdAndP x y).run j = (x.run j && y.run j) := by
  simp only [cdAndP, ifProgram_run, constant_run]; cases x.run j <;> rfl

/-- The name of the corner at a dart. -/
def cnameP (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP x (cornerNamesListP r) 0

@[simp] theorem cnameP_run (x : Program I ℕ eI NB) (i : I) : (cnameP r x).run i = (r.run i).graph.cname (x.run i) := by
  simp [cnameP, DartCode.cname]

/-- **The tree of a vertex re-rooted at the black corner `x`** (`rerootAt`). -/
def clearRerootP (b x ρ : Program I ℕ eI NB) (t : Program I RTree eI rtreeBits) : Program I RTree eI rtreeBits :=
  ifProgram (cdAndP (notP (eqP ρ x)) (memP (cnameP r x) (cornerNamesP.comp t)))
    (rerootInP.comp ((t.fanout (b.fanout (cnameP r x))).fanout (cornerTreeP (cnameP r ρ)))) t

theorem clearRerootP_run (b x ρ : Program I ℕ eI NB) (t : Program I RTree eI rtreeBits) (i : I) :
    (clearRerootP r b x ρ t).run i = rerootAt (r.run i).graph (b.run i) (x.run i) (ρ.run i) (t.run i) := by
  simp only [clearRerootP, ifProgram_run, cdAndP_run, notP_run, eqP_run, memP_run, cnameP_run, Program.comp_run,
    Function.comp_apply, cornerNamesP_run, Program.fanout_run, cornerTreeP_run, rerootInP_run, rerootAt]
  by_cases h1 : ρ.run i = x.run i <;> by_cases h2 : (r.run i).graph.cname (x.run i) ∈ (t.run i).cornerNames <;>
    simp [h1, h2]

theorem Record.freshKey_eq_keyBound (x : Record) : x.freshKey = x.keyBound := rfl

/-- The place of the vertex record holding `x`, and whether there is one. -/
def hubOkP (x : Program I ℕ eI NB) : Program I Bool eI BB :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.ltP (hubIndexP r x) (lengthProgram (vertexTreesP r))

/-- The vertex record holding `x`. -/
def hubVP (x : Program I ℕ eI NB) : Program I (ℕ × RTree) eI vtreeBits :=
  getDP (hubIndexP r x) (vertexTreesP r) (0, .corner 0)

/-- **The clearing of the tree of the vertex of `x`**, by the machine of the clearing. -/
def clearBareP (x : Program I ℕ eI NB) :
    Program I (BareV × BareS) eI (prodBitEncoding bareVBits bareSBits) :=
  bareTreeP.comp ((clearRerootP r (keyBoundP r) x ((projectFirst NB rtreeBits).comp (hubVP r x))
      ((projectSecond NB rtreeBits).comp (hubVP r x))).fanout
    (bsMk (constant _ (listBitEncoding optNB) []) (programP r) (addP (keyBoundP r) (keyBoundP r))))

/-- The chains of the clearing. -/
def clearChainsP (x : Program I ℕ eI NB) : Program I (List RTree) eI (listBitEncoding rtreeBits) :=
  (projectFirst (listBitEncoding rtreeBits) (listBitEncoding optNB)).comp
    ((projectFirst bareVBits bareSBits).comp (clearBareP r x))

/-- The gaps of the clearing. -/
def clearGapsP (x : Program I ℕ eI NB) : Program I (List (Option ℕ)) eI (listBitEncoding optNB) :=
  (projectSecond (listBitEncoding rtreeBits) (listBitEncoding optNB)).comp
    ((projectFirst bareVBits bareSBits).comp (clearBareP r x))

/-- The program after the clearing. -/
def clearWsP (x : Program I ℕ eI NB) : Program I WordProgram eI programBits :=
  bsWs ((projectSecond bareVBits bareSBits).comp (clearBareP r x))

/-- **The machines give the data of the clearing** (`Record.clearData`) on a record of the shape of the run. -/
theorem clearData_eq (x : Program I ℕ eI NB) (i : I)
    (h : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1) :
    (r.run i).clearData (x.run i) = if (hubOkP r x).run i then
      some (((hubVP r x).run i).1, (clearChainsP r x).run i, (clearGapsP r x).run i, (clearWsP r x).run i)
    else none := by
  have hb : ∀ j, (clearBareP r x).run j = bareTreeP.run (((clearRerootP r (keyBoundP r) x
      ((projectFirst NB rtreeBits).comp (hubVP r x)) ((projectSecond NB rtreeBits).comp (hubVP r x))).run j),
      ([], (r.run j).program, (r.run j).keyBound + (r.run j).keyBound)) := fun j => by
    simp only [clearBareP, Program.comp_run, Function.comp_apply, Program.fanout_run, bsMk_run, constant_run,
      programP_run, addP_run, keyBoundP_run]
  simp only [Record.clearData, hubOkP, SymPlGH.Evaluation.Odd.Record.EvenProg.ltP_run, hubIndexP_run r x i h,
    lengthProgram_run, vertexTreesP_run, clearChainsP, clearGapsP, clearWsP, Program.comp_run, Function.comp_apply,
    bsWs_run, hb, bareTreeP_bare, clearRerootP_run, projectFirst_run, projectSecond_run, keyBoundP_run, hubVP,
    getDP_run, Record.freshKey_eq_keyBound]
  split_ifs with h1 h2 h2
  · rw [List.getD_eq_getElem _ _ h1]
  · exact absurd (decide_eq_true h1) h2
  · exact absurd (of_decide_eq_true h2) h1
  · rfl

end Machines

end SymPlGH.Paper.Section14Record
