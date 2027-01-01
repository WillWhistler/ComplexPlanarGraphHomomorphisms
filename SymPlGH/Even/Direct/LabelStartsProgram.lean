module

public import SymPlGH.Even.Direct.LabelStartsPass
public import SymPlGH.Even.Direct.Replay.ReplayFoldProgram
public import SymPlGH.Even.Direct.Compile.CompileProgramDrawing

/-!
# The representative starts as a program

See Section 14. The representative starts of a state (`labelStarts`) are computed by one program on the state
(`labelStartsProgram`, `labelStartsProgram_run`): the starts written letter by letter (`startsFoldProgram`), the replay
of the record (`replayTProgram`), the lengths of the drawing program (`lensProgram`) and, for every start of the state,
the pass of its label over the replayed program (`labsProgram`) and the search of the first ribbon of the drawing
carrying the label inside the drawing word (`labelStartProgram`). Every fold keeps its intermediate states polynomial in
its input (`startsFold_prefixBound`, `labs_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The encoding of a strand start. -/
abbrev sSB : BitEncoding StrandStart := prodBitEncoding NB NB

/-! ## The starts written letter by letter -/

/-- `(ps, s) ↦ push ps (.letter ((0, false), s))`. -/
def pushStartProgram : Program (DecoProgram × StrandStart) (DecoProgram × ℕ)
    (prodBitEncoding decoProgramBits sSB) pNB :=
  let I := prodBitEncoding decoProgramBits sSB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let y : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let z : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let codes : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    (singletonFramedList dCB).comp ((constant I NB 1).fanout ((constant I NB 0).fanout (y.fanout
      (z.fanout (constant I BB false)))))
  let node : Program _ DecoProgram I decoProgramBits :=
    Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
      (fun x => [DecoNode.letter (((0 : ℕ),false),x.2)]) fun x => by
        obtain ⟨q,⟨a,b⟩⟩ := x
        simp only [Program.comp_run, encodeAsBits_run]
        have : codes.run (q,(a,b)) = [DecoNode.letter (((0 : ℕ),false),(a,b))].map decoNodeCode := by
          simp [codes, constant_run, projectFirst_run, projectSecond_run, decoNodeCode, y, z]
        rw [this]
        exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _
  ((appendFramedList decoNodeBits).comp (ps.fanout node)).fanout ((lengthFramedList decoNodeBits).comp ps)

/-- Running the program `pushStartProgram` on `(ps,s)` returns `DecoProgram.push ps (.letter (((0 :
ℕ),false),s))`. -/
theorem pushStartProgram_run (ps : DecoProgram) (s : StrandStart) :
    pushStartProgram.run (ps,s) = DecoProgram.push ps (.letter (((0 : ℕ),false),s)) := by
  simp [pushStartProgram, DecoProgram.push, projectFirst_run, appendFramedList_run, lengthFramedList_run]

/-- **One start written onto a table state** (`startStep`), input `(ts, s)`. -/
def startStepProgram : Program (TableState × StrandStart) TableState (prodBitEncoding TSB sSB) TSB :=
  let I := prodBitEncoding TSB sSB
  let ts : Program _ TableState I TSB := projectFirst _ _
  let s : Program _ StrandStart I sSB := projectSecond _ _
  let e : Program _ ℕ I NB := (projectFirst NB NB).comp s
  let x : Program _ (DecoProgram × ℕ) I pNB := pushStartProgram.comp (((projectFirst _ _).comp ts).fanout s)
  let a : Program _ ℕ I NB := tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))
  let y : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp ((((projectFirst _ NB).comp x).fanout a).fanout ((projectSecond _ NB).comp x))
  ((projectFirst _ NB).comp y).fanout ((consFramedList (prodBitEncoding NB NB)).comp
    ((e.fanout ((projectSecond _ NB).comp y)).fanout ((projectSecond _ _).comp ts)))

/-- Running the program `startStepProgram` on `(ts,s)` returns `startStep ts s`. -/
theorem startStepProgram_run (ts : TableState) (s : StrandStart) : startStepProgram.run (ts,s) = startStep ts s := by
  simp only [startStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    pushStartProgram_run, tableAddrProgram_run, pushCopyProgram_run, consFramedList_run]
  rfl

/-- Folding the start step keeps the table state bounded. -/
theorem startsFold_props {m : ℕ} : ∀ (sts : List StrandStart) (ts : TableState), FOK m ts.1 → AddrTabOK m ts.2 →
    (∀ s ∈ sts, natBitEncoding.size s.1 ≤ m ∧ natBitEncoding.size s.2 ≤ m) → ts.1.length + 2 * sts.length ≤ m →
    (sts.foldl startStep ts).1.length = ts.1.length + 2 * sts.length ∧ FOK m (sts.foldl startStep ts).1 ∧
      AddrTabOK m (sts.foldl startStep ts).2 ∧ (sts.foldl startStep ts).2.length = ts.2.length + sts.length
  | [], ts, hF, hT, _, _ => ⟨by simp,hF,hT,by simp⟩
  | ⟨a,b⟩ :: sts, ts, hF, hT, hs, hm => by
      obtain ⟨s1,s2⟩ := hs (a,b) List.mem_cons_self
      simp only [List.length_cons] at hm
      have h0 : natBitEncoding.size 0 ≤ m := size_le_of_le (Nat.zero_le _)
      have e : (startStep ts (a,b)).1 =
          ts.1 ++ [.letter (((0 : ℕ),false),(a,b)),.cat (tableAddr' ts.2 a) ts.1.length] := by
        simp [startStep, DecoProgram.push]
      have hl : (startStep ts (a,b)).1.length = ts.1.length + 2 := by rw [e]; simp
      have hF1 : FOK m (startStep ts (a,b)).1 := by
        rw [e]
        refine hF.append fun x hx => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · simp only [decoNodeCode]; exact ⟨h0,s1,s2⟩
        · simp only [decoNodeCode]; exact ⟨tableAddr'_ok hT _,size_le_of_le (by omega),h0⟩
      have hT1 : AddrTabOK m (startStep ts (a,b)).2 := by
        intro v hv
        simp only [startStep, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨s1,size_le_of_le (by simp [DecoProgram.push]; omega)⟩
        · exact hT v hv
      obtain ⟨g1,g2,g3,g4⟩ := startsFold_props sts (startStep ts (a,b)) hF1 hT1
        (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) (by rw [hl]; omega)
      rw [List.foldl_cons]
      refine ⟨by rw [g1, hl]; simp only [List.length_cons]; omega,g2,g3,by rw [g4]; simp [startStep]; omega⟩

/-- The constant of the prefix bound of the starts. -/
def startsConstant : ℕ := 1000

/-- The intermediate states of the start fold are bounded by a monomial in the input size. -/
theorem startsFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound TSB sSB (fun x => startStep x.1 x.2)
      (monomialMajorant startsConstant 2) := by
  intro ts sts consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding TSB sSB).size (ts,sts) =
      2 * TSB.size ts + 1 + (listBitEncoding sSB).size sts := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding TSB sSB).size (ts,sts) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter
      (fun x => startStep x.1 x.2) ts consumed = consumed.foldl startStep ts := rfl
  rw [run]
  obtain ⟨l1,l2,F0,T0⟩ := tSB_of_size (ts := ts) (n := n) (by omega)
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize sSB sts
    have : consumed.length ≤ sts.length := by rw [hsplit]; simp
    omega
  have hs : ∀ s ∈ consumed, natBitEncoding.size s.1 ≤ n ∧ natBitEncoding.size s.2 ≤ n := by
    intro s hs'
    have h1 : sSB.size s ≤ (listBitEncoding sSB).size sts :=
      elementSize_le_listBitEncodingSize sSB (by rw [hsplit]; exact List.mem_append_left _ hs')
    have e : sSB.size s = 2 * natBitEncoding.size s.1 + 1 + natBitEncoding.size s.2 := prodBitEncoding_size _ _ _
    omega
  obtain ⟨g1,g2,g3,g4⟩ := startsFold_props (m := 3 * n + 3) consumed ts (fOK_mono F0 (by omega))
    (addrTabOK_mono T0 (by omega)) (fun s h => ⟨(hs s h).1.trans (by omega),(hs s h).2.trans (by omega)⟩) (by omega)
  set fin := consumed.foldl startStep ts with hfin
  have s1 := tSB_size_le g2 g3
  have q1 : fin.1.length * (6 * (3 * n + 3) + 13) ≤ (3 * n + 3) * (6 * (3 * n + 3) + 13) :=
    Nat.mul_le_mul (by omega) (le_refl _)
  have q2 : fin.2.length * (3 * (3 * n + 3) + 2) ≤ (3 * n + 3) * (3 * (3 * n + 3) + 2) :=
    Nat.mul_le_mul (by omega) (le_refl _)
  have q3 : 4 * ((3 * n + 3) * (6 * (3 * n + 3) + 13) + 1) + 1 + 2 * ((3 * n + 3) * (3 * (3 * n + 3) + 2) + 1) ≤
      1000 * (n + 1) ^ 2 := by nlinarith
  calc TSB.size fin ≤ 1000 * (n + 1) ^ 2 := by omega
    _ = (monomialMajorant startsConstant 2).eval n := by rw [monomialMajorant_eval, startsConstant]

/-- The client of the starts with the step of `startStep`. -/
def startStepClient : Program (TableState × StrandStart) TableState (prodBitEncoding TSB sSB) TSB :=
  startStepProgram.transport (fun x => startStep x.1 x.2) fun x => startStepProgram_run x.1 x.2

/-- **The starts written letter by letter** (`startsFold`). -/
def startsFoldProgram : Program (List StrandStart) TableState (listBitEncoding sSB) TSB :=
  (threadedListFold TSB sSB startStepClient startsConstant 2 startsFold_prefixBound).comp
    ((constant _ TSB ([.empty],[])).fanout (Program.identity _))

/-- Running the program `startsFoldProgram` on `sts` returns `startsFold sts`. -/
theorem startsFoldProgram_run (sts : List StrandStart) : startsFoldProgram.run sts = startsFold sts := by
  simp only [startsFoldProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rfl

/-! ## The pass of labels -/

/-- The encoding of the summaries of the nodes. -/
abbrev labsB : BitEncoding (List (ℕ × ℕ × ℕ)) := listBitEncoding CodeB

/-- The encoding of the state of the pass of labels: the label and the summaries so far. -/
abbrev labStB : BitEncoding (StrandStart × List (ℕ × ℕ × ℕ)) := prodBitEncoding sSB labsB

/-- **One step of the pass of labels** (`labStep`), input `((l, acc), node)`. -/
def labStepProgram : Program ((StrandStart × List (ℕ × ℕ × ℕ)) × DecoNode) (StrandStart × List (ℕ × ℕ × ℕ))
    (prodBitEncoding labStB decoNodeBits) labStB :=
  let I := prodBitEncoding labStB decoNodeBits
  let l : Program _ StrandStart I sSB := (projectFirst _ _).comp (projectFirst _ _)
  let acc : Program _ (List (ℕ × ℕ × ℕ)) I labsB := (projectSecond _ _).comp (projectFirst _ _)
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let a3 : Program _ ℕ I NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code)))
  let g (j : Program _ ℕ I NB) : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    (selectFramedListGetD CodeB (0,0,0)).comp (j.fanout acc)
  let len (t : Program _ (ℕ × ℕ × ℕ) I CodeB) : Program _ ℕ I NB := (projectFirst NB _).comp t
  let fst (t : Program _ (ℕ × ℕ × ℕ) I CodeB) : Program _ ℕ I NB :=
    (projectFirst NB NB).comp ((projectSecond NB _).comp t)
  let lst (t : Program _ (ℕ × ℕ × ℕ) I CodeB) : Program _ ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp t)
  let triple (x y z : Program _ ℕ I NB) : Program _ (ℕ × ℕ × ℕ) I CodeB := x.fanout (y.fanout z)
  let isTag (t : ℕ) : Program _ Bool I BB := eqP tag (constant I NB t)
  let k (v : ℕ) : Program _ ℕ I NB := constant I NB v
  let hit : Program _ Bool I BB :=
    andP (eqP a2 ((projectFirst NB NB).comp l)) (eqP a3 ((projectSecond NB NB).comp l))
  let A := g a1
  let B := g a2
  let catV : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    triple (add.comp ((len A).fanout (len B))) (ifProgram (ltP (fst A) (len A)) (fst A) (add.comp ((len A).fanout (fst B))))
      (ifProgram (ltP (lst B) (len B)) (lst B) (add.comp ((len B).fanout (lst A))))
  let v : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    ifProgram (isTag 1) (ifProgram hit (triple (k 1) (k 0) (k 0)) (triple (k 1) (k 1) (k 1)))
      (ifProgram (isTag 2) catV (ifProgram (isTag 3) (triple (len A) (lst A) (fst A)) (ifProgram (isTag 4) B (triple (k 0) (k 0) (k 0)))))
  l.fanout ((appendFramedList CodeB).comp (acc.fanout ((singletonFramedList CodeB).comp v)))

/-- The summary of a node from the summaries of its references, with the tests as the program makes them. -/
def labReadB (l : StrandStart) (g : ℕ → ℕ × ℕ × ℕ) : DecoNode → ℕ × ℕ × ℕ
  | .empty => (0,0,0)
  | .letter x => if (decide (x.2.1 = l.1) && decide (x.2.2 = l.2)) then (1,0,0) else (1,1,1)
  | .cat a b => ((g a).1 + (g b).1,if decide ((g a).2.1 < (g a).1) then (g a).2.1 else (g a).1 + (g b).2.1,
      if decide ((g b).2.2 < (g b).1) then (g b).2.2 else (g b).1 + (g a).2.2)
  | .dual j => ((g j).1,(g j).2.2,(g j).2.1)
  | .deco _ j => g j

/-- The bounded label read is the label read. -/
theorem labReadB_eq (l : StrandStart) (g : ℕ → ℕ × ℕ × ℕ) (n : DecoNode) : labReadB l g n = labRead l g n := by
  cases n with
  | letter x =>
      obtain ⟨xl,⟨y,z⟩⟩ := x
      obtain ⟨l1,l2⟩ := l
      simp only [labReadB, labRead, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  | cat a b => simp only [labReadB, labRead, decide_eq_true_eq]
  | empty => rfl
  | dual j => rfl
  | deco h j => rfl

/-- Running the program `labStepProgram` on `((l,acc),x)` returns `(l,labStep l acc x)`. -/
theorem labStepProgram_run (l : StrandStart) (acc : List (ℕ × ℕ × ℕ)) (x : DecoNode) :
    labStepProgram.run ((l,acc),x) = (l,labStep l acc x) := by
  have e : labStep l acc x = acc ++ [labReadB l (fun j => acc.getD j (0,0,0)) x] := by
    rw [labStep, labReadB_eq]
  rw [e]
  obtain ⟨l1,l2⟩ := l
  simp only [labStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, singletonFramedList_run, ifProgram_run, eqP_run, ltP_run, andP_run, constant_run,
    selectFramedListGetD_run, decoCodeProgram_run, add_run]
  rcases x with _ | ⟨⟨x,o⟩,⟨y,z⟩⟩ | ⟨a,b⟩ | j | ⟨h,j⟩ <;> rfl

/-- One label step at most doubles the bound on the summaries. -/
theorem labStep_bound {B : ℕ} (hB : 1 ≤ B) {l : StrandStart} {acc : List (ℕ × ℕ × ℕ)}
    (h : ∀ v ∈ acc, v.1 < B ∧ v.2.1 < B ∧ v.2.2 < B) (x : DecoNode) :
    ∀ v ∈ labStep l acc x, v.1 < 2 * B ∧ v.2.1 < 2 * B ∧ v.2.2 < 2 * B := by
  have hg : ∀ j, (acc.getD j (0,0,0)).1 < B ∧ (acc.getD j (0,0,0)).2.1 < B ∧ (acc.getD j (0,0,0)).2.2 < B := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases hj : acc[j]? with
    | none => simp; omega
    | some v => exact h v (List.mem_of_getElem? hj)
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨a,b,c⟩ := h v hv
    omega
  · rw [List.mem_singleton.mp hv]
    rcases x with _ | p | ⟨a,b⟩ | j | ⟨g,j⟩
    · simp only [labRead]; omega
    · simp only [labRead]; split_ifs <;> dsimp only <;> omega
    · obtain ⟨a1,a2,a3⟩ := hg a
      obtain ⟨b1,b2,b3⟩ := hg b
      simp only [labRead]
      refine ⟨by omega,by split_ifs <;> omega,by split_ifs <;> omega⟩
    · obtain ⟨a1,a2,a3⟩ := hg j
      simp only [labRead]
      omega
    · obtain ⟨a1,a2,a3⟩ := hg j
      simp only [labRead]
      omega

/-- Folding the label step over `n` nodes multiplies the bound by `2 ^ n`. -/
theorem labsFold_bound (l : StrandStart) : ∀ (xs : List DecoNode) (acc : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ v ∈ acc, v.1 < 2 ^ m ∧ v.2.1 < 2 ^ m ∧ v.2.2 < 2 ^ m) →
    (∀ v ∈ xs.foldl (labStep l) acc, v.1 < 2 ^ (m + xs.length) ∧ v.2.1 < 2 ^ (m + xs.length) ∧
      v.2.2 < 2 ^ (m + xs.length)) ∧ (xs.foldl (labStep l) acc).length = acc.length + xs.length
  | [], acc, m, h => ⟨by simpa using h,by simp⟩
  | x :: xs, acc, m, h => by
    have h' := labStep_bound (B := 2 ^ m) (Nat.one_le_two_pow) (l := l) h x
    have h'' : ∀ v ∈ labStep l acc x, v.1 < 2 ^ (m + 1) ∧ v.2.1 < 2 ^ (m + 1) ∧ v.2.2 < 2 ^ (m + 1) := by
      intro v hv
      rw [pow_succ]
      obtain ⟨a,b,c⟩ := h' v hv
      omega
    obtain ⟨g1,g2⟩ := labsFold_bound l xs (labStep l acc x) (m + 1) h''
    refine ⟨?_,?_⟩
    · intro v hv
      rw [List.foldl_cons] at hv
      have := g1 v hv
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · rw [List.foldl_cons, g2]
      simp [labStep]
      omega

/-- Folding the label step with its context is folding the label step. -/
theorem labFold_pair (l : StrandStart) : ∀ (ps : DecoProgram) (acc : List (ℕ × ℕ × ℕ)),
    ps.foldl (fun st x => (st.1,labStep st.1 st.2 x)) (l,acc) = (l,ps.foldl (labStep l) acc)
  | [], _ => rfl
  | x :: ps, acc => by
    rw [List.foldl_cons, List.foldl_cons]
    exact labFold_pair l ps _

/-- The constant of the prefix bound of the pass of labels. -/
def labsConstant : ℕ := 100

/-- The intermediate states of the label fold are bounded by a monomial in the input size. -/
theorem labs_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound labStB decoNodeBits (fun x => (x.1.1,labStep x.1.1 x.1.2 x.2))
      (monomialMajorant labsConstant 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding labStB decoNodeBits).size (st,entries) =
      2 * labStB.size st + 1 + (listBitEncoding decoNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding labStB decoNodeBits).size (st,entries) = n at hin ⊢
  obtain ⟨l,acc⟩ := st
  have run : TM2ThreadedListFold.stateAfter (fun x => (x.1.1,labStep x.1.1 x.1.2 x.2)) (l,acc) consumed =
      (l,consumed.foldl (labStep l) acc) := labFold_pair l consumed acc
  rw [run]
  have hst : labStB.size (l,acc) = 2 * sSB.size l + 1 + labsB.size acc := prodBitEncoding_size _ _ _
  have hacc : ∀ v ∈ acc, v.1 < 2 ^ n ∧ v.2.1 < 2 ^ n ∧ v.2.2 < 2 ^ n := by
    intro v hv
    have h1 : CodeB.size v ≤ labsB.size acc := elementSize_le_listBitEncodingSize CodeB hv
    have e3 : CodeB.size v = 2 * natBitEncoding.size v.1 + 1 + (2 * natBitEncoding.size v.2.1 + 1 +
        natBitEncoding.size v.2.2) := by simp only [prodBitEncoding_size]
    exact ⟨lt_two_pow_of_size (by omega),lt_two_pow_of_size (by omega),lt_two_pow_of_size (by omega)⟩
  obtain ⟨g1,g2⟩ := labsFold_bound l consumed acc n hacc
  have hl : acc.length + consumed.length ≤ n := by
    have : acc.length ≤ labsB.size acc := length_le_listBitEncodingSize CodeB acc
    have : entries.length ≤ (listBitEncoding decoNodeBits).size entries := length_le_listBitEncodingSize _ entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hsz : labsB.size (consumed.foldl (labStep l) acc) ≤
      2 * ((consumed.foldl (labStep l) acc).length * (10 * n + 2 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => by
      obtain ⟨a,b,c⟩ := g1 v hv
      have e3 : CodeB.size v = 2 * natBitEncoding.size v.1 + 1 + (2 * natBitEncoding.size v.2.1 + 1 +
          natBitEncoding.size v.2.2) := by simp only [prodBitEncoding_size]
      have hp : 2 ^ (n + consumed.length) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a' := size_le_of_lt_two_pow (lt_of_lt_of_le a hp)
      have b' := size_le_of_lt_two_pow (lt_of_lt_of_le b hp)
      have c' := size_le_of_lt_two_pow (lt_of_lt_of_le c hp)
      omega
  rw [g2] at hsz
  have hfin : labStB.size (l,consumed.foldl (labStep l) acc) =
      2 * sSB.size l + 1 + labsB.size (consumed.foldl (labStep l) acc) := prodBitEncoding_size _ _ _
  have k1 : (acc.length + consumed.length) * (10 * n + 2 + 1) ≤ n * (10 * n + 3) := Nat.mul_le_mul hl (le_refl _)
  have k2 : 2 * n + 1 + 2 * (n * (10 * n + 3) + 1) ≤ 100 * (n + 1) ^ 2 := by nlinarith
  calc labStB.size (l,consumed.foldl (labStep l) acc) ≤ 100 * (n + 1) ^ 2 := by omega
    _ = (monomialMajorant labsConstant 2).eval n := by rw [monomialMajorant_eval, labsConstant]

/-- The client of the pass of labels. -/
def labStepClient : Program ((StrandStart × List (ℕ × ℕ × ℕ)) × DecoNode) (StrandStart × List (ℕ × ℕ × ℕ))
    (prodBitEncoding labStB decoNodeBits) labStB :=
  labStepProgram.transport (fun x => (x.1.1,labStep x.1.1 x.1.2 x.2)) fun x => labStepProgram_run x.1.1 x.1.2 x.2

/-- **The pass of labels** (`labsOf`), input `(l, ps)`. -/
def labsProgram : Program (StrandStart × DecoProgram) (List (ℕ × ℕ × ℕ)) (prodBitEncoding sSB decoProgramBits) labsB :=
  let I := prodBitEncoding sSB decoProgramBits
  (projectSecond sSB labsB).comp ((threadedListFold labStB decoNodeBits labStepClient labsConstant 2
    labs_prefixBound).comp (((projectFirst _ _).fanout (constant I labsB [])).fanout (projectSecond _ _)))

/-- Running the program `labsProgram` on `(l,ps)` returns `labsOf l ps`. -/
theorem labsProgram_run (l : StrandStart) (ps : DecoProgram) : labsProgram.run (l,ps) = labsOf l ps := by
  simp only [labsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  have h := labFold_pair l ps []
  exact congrArg Prod.snd h

/-! ## The search of the ribbons -/

/-- The context of the search of a label: the summaries of the replayed program, its address table, the lengths of the
drawing program and its address table. -/
abbrev HitCtx := List (ℕ × ℕ × ℕ) × (List (ℕ × ℕ) × (List ℕ × List (ℕ × ℕ)))

/-- The bit encoding of the hit context. -/
abbrev hitCtxB : BitEncoding HitCtx := prodBitEncoding labsB (prodBitEncoding tableB (prodBitEncoding LNB tableB))

/-- **The test of a ribbon** (`ribbonHit`), input `(e, ctx)`. -/
def ribbonHitProgram : Program (ℕ × HitCtx) Bool (prodBitEncoding NB hitCtxB) BB :=
  let I := prodBitEncoding NB hitCtxB
  let e : Program _ ℕ I NB := projectFirst _ _
  let labs : Program _ (List (ℕ × ℕ × ℕ)) I labsB := (projectFirst _ _).comp (projectSecond _ _)
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let dl : Program _ (List ℕ) I LNB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let dtab : Program _ (List (ℕ × ℕ)) I tableB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let t : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    (selectFramedListGetD CodeB (0,0,0)).comp ((tableAddrProgram.comp (e.fanout tbl)).fanout labs)
  let N : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp ((tableAddrProgram.comp (e.fanout dtab)).fanout dl)
  let f : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp t)
  andP (ltP f ((projectFirst NB _).comp t)) (ltP f N)

/-- Running the program `ribbonHitProgram` on `(e,c)` returns `ribbonHit c.1 c.2.1 c.2.2.1 c.2.2.2
e`. -/
theorem ribbonHitProgram_run (e : ℕ) (c : HitCtx) :
    ribbonHitProgram.run (e,c) = ribbonHit c.1 c.2.1 c.2.2.1 c.2.2.2 e := by
  obtain ⟨labs,tbl,dl,dtab⟩ := c
  simp only [ribbonHitProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, tableAddrProgram_run, andP_run, ltP_run]
  unfold ribbonHit
  simp only [List.getD_eq_getElem?_getD, Bool.decide_and]

/-- **The start of a label on a ribbon** (`ribbonStart`), input `(e, ctx)`. -/
def ribbonStartProgram : Program (ℕ × HitCtx) StrandStart (prodBitEncoding NB hitCtxB) sSB :=
  let I := prodBitEncoding NB hitCtxB
  let e : Program _ ℕ I NB := projectFirst _ _
  let labs : Program _ (List (ℕ × ℕ × ℕ)) I labsB := (projectFirst _ _).comp (projectSecond _ _)
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let t : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    (selectFramedListGetD CodeB (0,0,0)).comp ((tableAddrProgram.comp (e.fanout tbl)).fanout labs)
  e.fanout ((projectFirst NB NB).comp ((projectSecond NB _).comp t))

/-- Running the program `ribbonStartProgram` on `(e,c)` returns `ribbonStart c.1 c.2.1 e`. -/
theorem ribbonStartProgram_run (e : ℕ) (c : HitCtx) : ribbonStartProgram.run (e,c) = ribbonStart c.1 c.2.1 e := by
  obtain ⟨labs,tbl,dl,dtab⟩ := c
  simp only [ribbonStartProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, tableAddrProgram_run]
  unfold ribbonStart
  simp only [List.getD_eq_getElem?_getD]

/-- The search of a label over the ribbons, input `(ribbons, ctx)`. -/
def ribbonSearchProgram : Program (List ℕ × HitCtx) (Option StrandStart) (prodBitEncoding LNB hitCtxB)
    (optionBitEncoding sSB) :=
  let I := prodBitEncoding LNB hitCtxB
  optCase (findProgram ribbonHitProgram) 0
    ((optionSome sSB).comp (ribbonStartProgram.comp ((projectFirst NB I).fanout
      ((projectSecond LNB hitCtxB).comp (projectSecond NB I)))))
    (constant I (optionBitEncoding sSB) none)

/-- Running the ribbon search program returns the start of the first hit ribbon. -/
theorem ribbonSearchProgram_run (ribbons : List ℕ) (c : HitCtx) :
    ribbonSearchProgram.run (ribbons,c) = (ribbons.find? (ribbonHit c.1 c.2.1 c.2.2.1 c.2.2.2)).map
        (ribbonStart c.1 c.2.1) := by
  rw [ribbonSearchProgram, optCase_run, findProgram_run]
  simp only [ribbonHitProgram_run]
  cases ribbons.find? (ribbonHit c.1 c.2.1 c.2.2.1 c.2.2.2) with
  | none => simp [constant_run]
  | some e => simp [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ribbonStartProgram_run]

/-! ## The representative starts -/

/-- The context of the representative starts: the replayed table state, the lengths of the drawing program, its
address table and the ribbons of the drawing. -/
abbrev StartsCtx := TableState × (List ℕ × (List (ℕ × ℕ) × List ℕ))

/-- The bit encoding of the starts context. -/
abbrev startsCtxB : BitEncoding StartsCtx := prodBitEncoding TSB (prodBitEncoding LNB (prodBitEncoding tableB LNB))

/-- **The representative start of a label**, input `(l, ctx)`. -/
def labelStartProgram : Program (StrandStart × StartsCtx) (Option StrandStart) (prodBitEncoding sSB startsCtxB)
    (optionBitEncoding sSB) :=
  let I := prodBitEncoding sSB startsCtxB
  let l : Program _ StrandStart I sSB := projectFirst _ _
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp (projectSecond _ _)
  let dl : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let dtab : Program _ (List (ℕ × ℕ)) I tableB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let ribbons : Program _ (List ℕ) I LNB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let labs : Program _ (List (ℕ × ℕ × ℕ)) I labsB := labsProgram.comp (l.fanout ((projectFirst _ _).comp ts))
  let ctx : Program _ HitCtx I hitCtxB := labs.fanout (((projectSecond _ _).comp ts).fanout (dl.fanout dtab))
  ribbonSearchProgram.comp (ribbons.fanout ctx)

/-- Running the label start program returns the start of the first hit ribbon of the label. -/
theorem labelStartProgram_run (l : StrandStart) (c : StartsCtx) :
    labelStartProgram.run (l,c) = (c.2.2.2.find? (ribbonHit (labsOf l c.1.1) c.1.2 c.2.1 c.2.2.1)).map
      (ribbonStart (labsOf l c.1.1) c.1.2) := by
  simp only [labelStartProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    labsProgram_run, ribbonSearchProgram_run]

/-- **The representative starts of a state** (`labelStarts`, Lemma 14.34). -/
def labelStartsProgram : Program MacroState (List StrandStart) macroStateBits (listBitEncoding sSB) :=
  let I := macroStateBits
  let strands : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond macroBits _))
  let wiring : Program _ (List WiringEvent) I (listBitEncoding wiringEventBits) :=
    (projectFirst _ _).comp (projectSecond macroBits _)
  let ts : Program _ TableState I TSB := replayTProgram.comp ((startsFoldProgram.comp strands).fanout wiring)
  let dl : Program _ (List ℕ) I LNB := lensProgram.comp drawingProgProgram
  let ribbons : Program _ (List ℕ) I LNB :=
    (mapFramedList (projectFirst NB NB)).comp ((projectFirst tableB _).comp ((projectSecond _ _).comp
        (projectFirst _ _)))
  let ctx : Program _ StartsCtx I startsCtxB := ts.fanout (dl.fanout (drawingAddrProgram.fanout ribbons))
  (compactOptionFramedList sSB (0,0)).comp ((mapFramedList labelStartProgram).comp
    ((attachRetainedToFramedList sSB startsCtxB).comp (strands.fanout ctx)))

/-- **The program of the representative starts computes them.** -/
theorem labelStartsProgram_run (p : MacroState) : labelStartsProgram.run p = labelStarts p := by
  rw [labelStarts_eq]
  simp only [labelStartsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    compactOptionFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, startsFoldProgram_run,
    replayTProgram_run, lensProgram_run, drawingProgProgram_run, drawingAddrProgram_run, List.map_map,
    Function.comp_def, labelStartProgram_run]
  have hr : List.map (projectFirst NB NB).run p.1.2.1 = p.1.2.1.map Prod.fst := rfl
  rw [hr, List.filterMap_map]
  rfl

end SymPlGH.Record.Direct.CompileProg
