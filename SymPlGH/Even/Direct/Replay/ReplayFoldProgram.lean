module

public import SymPlGH.Even.Direct.Replay.ReplayStepProgram
public import SymPlGH.Even.Direct.Replay.ReplayProps

/-!
# The table replay of a record as a program

See Lemma 14.34. The outputs of a subdivision (`piecesFoldProgram`), one event
(`stepTProgram`) and the replay of a record (`replayTProgram`) as programs. The intermediate table states have size
polynomial in the input (`piecesFold_prefixBound`, `replay_prefixBound`) by the bounds of the steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-! ## Sizes of table states -/

/-- A decorated node with bounded fields has bounded size. -/
theorem decoNode_size_le {m : ℕ} {x : DecoNode} (h : natBitEncoding.size (decoNodeCode x).2.1 ≤ m ∧
    natBitEncoding.size (decoNodeCode x).2.2.1 ≤ m ∧ natBitEncoding.size (decoNodeCode x).2.2.2.1 ≤ m) :
    decoNodeBits.size x ≤ 6 * m + 12 := by
  obtain ⟨a,b,c⟩ := h
  have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
  have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
      (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
        (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
    simp only [prodBitEncoding_size]
  have t4 : natBitEncoding.size (decoNodeCode x).1 ≤ 3 :=
    (natBitEncoding_size_mono (decoTag_le x)).trans (size_le_of_lt_two_pow (by norm_num))
  have hb : boolBitEncoding.size (decoNodeCode x).2.2.2.2 = 1 := rfl
  omega

/-- **The size of a table state** from its numbers of nodes and entries and the bits of its numbers. -/
theorem tSB_size_le {ts : TableState} {m : ℕ} (hF : FOK m ts.1) (hT : AddrTabOK m ts.2) :
    TSB.size ts ≤ 4 * (ts.1.length * (6 * m + 13) + 1) + 1 + 2 * (ts.2.length * (3 * m + 2) + 1) := by
  have e : TSB.size ts = 2 * decoProgramBits.size ts.1 + 1 + tableB.size ts.2 := prodBitEncoding_size _ _ _
  have p1 : decoProgramBits.size ts.1 ≤ 2 * (ts.1.length * (6 * m + 12 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun x hx => decoNode_size_le (hF x hx)
  have p2 : tableB.size ts.2 ≤ 2 * (ts.2.length * (3 * m + 1 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => by
      obtain ⟨a,b⟩ := hT v hv
      have e4 : (prodBitEncoding natBitEncoding natBitEncoding).size v =
          2 * natBitEncoding.size v.1 + 1 + natBitEncoding.size v.2 := prodBitEncoding_size _ _ _
      omega
  rw [show 6 * m + 12 + 1 = 6 * m + 13 by ring] at p1
  rw [show 3 * m + 1 + 1 = 3 * m + 2 by ring] at p2
  omega

/-- **A table state of size at most `n`** has at most `n` nodes and entries, with numbers of at most `n` bits. -/
theorem tSB_of_size {ts : TableState} {n : ℕ} (h : TSB.size ts ≤ n) :
    ts.1.length ≤ n ∧ ts.2.length ≤ n ∧ FOK n ts.1 ∧ AddrTabOK n ts.2 := by
  have e : TSB.size ts = 2 * decoProgramBits.size ts.1 + 1 + tableB.size ts.2 := prodBitEncoding_size _ _ _
  have l1 : ts.1.length ≤ decoProgramBits.size ts.1 := length_le_listBitEncodingSize decoNodeBits ts.1
  have l2 : ts.2.length ≤ tableB.size ts.2 := length_le_listBitEncodingSize _ ts.2
  refine ⟨by omega,by omega,fun x hx => ?_,fun v hv => ?_⟩
  · have h1 : decoNodeBits.size x ≤ decoProgramBits.size ts.1 := elementSize_le_listBitEncodingSize decoNodeBits hx
    have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
    have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
        (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
      simp only [prodBitEncoding_size]
    omega
  · have h1 : (prodBitEncoding NB NB).size v ≤ tableB.size ts.2 := elementSize_le_listBitEncodingSize _ hv
    have e4 : (prodBitEncoding NB NB).size v = 2 * natBitEncoding.size v.1 + 1 + natBitEncoding.size v.2 :=
      prodBitEncoding_size _ _ _
    omega

/-- An interval of a list of size at most `n` has numbers of at most `n + 1` bits. -/
theorem ivOK_of_mem {ivs : List WiringInterval} {iv : WiringInterval} (hiv : iv ∈ ivs) {n : ℕ}
    (h : (listBitEncoding CodeB).size ivs ≤ n) : IvOK (n + 1) iv := by
  have h1 : CodeB.size iv ≤ (listBitEncoding CodeB).size ivs := elementSize_le_listBitEncodingSize CodeB hiv
  have e3 : CodeB.size iv = 2 * natBitEncoding.size iv.1 + 1 + (2 * natBitEncoding.size iv.2.1 + 1 +
      natBitEncoding.size iv.2.2) := by simp only [prodBitEncoding_size]
  refine ⟨by omega,by omega,by omega,?_⟩
  have a := lt_two_pow_of_size (le_refl (natBitEncoding.size iv.2.1))
  have b := lt_two_pow_of_size (le_refl (natBitEncoding.size iv.2.2))
  apply size_le_of_lt_two_pow
  have c : 2 ^ natBitEncoding.size iv.2.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have d : 2 ^ natBitEncoding.size iv.2.2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

/-! ## The outputs of a subdivision -/

/-- The constant of the prefix bound of the outputs of a subdivision. -/
def piecesConstant : ℕ := 1000000

/-- The intermediate states of the piece fold are bounded by a monomial in the input size. -/
theorem piecesFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound PSB CodeB (fun x => piecesStep x.1 x.2)
      (monomialMajorant piecesConstant 4) := by
  intro st outs consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding PSB CodeB).size (st,outs) =
      2 * PSB.size st + 1 + (listBitEncoding CodeB).size outs := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding PSB CodeB).size (st,outs) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => piecesStep x.1 x.2) st consumed =
      consumed.foldl piecesStep st := rfl
  rw [run]
  have hst : PSB.size st = 2 * TSB.size st.1 + 1 + natBitEncoding.size st.2 := prodBitEncoding_size _ _ _
  obtain ⟨l1,l2,F0,T0⟩ := tSB_of_size (ts := st.1) (n := n) (by omega)
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize CodeB outs
    have : consumed.length ≤ outs.length := by rw [hsplit]; simp
    omega
  have hiv : ∀ o ∈ consumed, IvOK (n + 1) o := fun o ho =>
    ivOK_of_mem (ivs := outs) (by rw [hsplit]; exact List.mem_append_left _ ho) (by omega)
  set m := 30 * n ^ 2 + 60 * n + 60 with hm
  have hnm : 3 * n + 1 ≤ m := by nlinarith
  have hbig : st.1.1.length + consumed.length * (4 * (st.1.1.length + 6 * consumed.length) + 18) +
      4 * (st.1.1.length + 6 * consumed.length) + 30 ≤ m := by
    have : consumed.length * (4 * (st.1.1.length + 6 * consumed.length) + 18) ≤ n * (28 * n + 18) :=
      Nat.mul_le_mul hc (by omega)
    nlinarith
  obtain ⟨-,g2,g3,g4,⟨x,ex,lx⟩,g6⟩ := piecesFold_props (m := m) consumed st st.1.1.length (depthLE_length _)
    (fOK_mono F0 (by omega)) (addrTabOK_mono T0 (by omega)) (by omega) (fun o ho => ivOK_mono (hiv o ho)
        (by omega)) hbig
  set fin := consumed.foldl piecesStep st with hfin
  have hL : fin.1.1.length ≤ m := by
    rw [ex, List.length_append]
    have : consumed.length * (4 * (st.1.1.length + 6 * consumed.length) + 18) ≤ n * (28 * n + 18) :=
      Nat.mul_le_mul hc (by omega)
    nlinarith
  have hT : fin.1.2.length ≤ m := by rw [g6]; omega
  have s1 := tSB_size_le g2 g3
  have q1 : fin.1.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hL (le_refl _)
  have q2 : fin.1.2.length * (3 * m + 2) ≤ m * (3 * m + 2) := Nat.mul_le_mul hT (le_refl _)
  have hfs : PSB.size fin = 2 * TSB.size fin.1 + 1 + natBitEncoding.size fin.2 := prodBitEncoding_size _ _ _
  have q3 : 2 * (4 * (m * (6 * m + 13) + 1) + 1 + 2 * (m * (3 * m + 2) + 1)) + 1 + m ≤ 200 * (m + 1) ^ 2 := by
    nlinarith
  have q4 : m + 1 ≤ 61 * (n + 1) ^ 2 := by rw [hm]; nlinarith
  have q5 : 200 * (m + 1) ^ 2 ≤ 1000000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (61 * (n + 1) ^ 2) ^ 2 = 3721 * (n + 1) ^ 4 := by ring
    omega
  calc PSB.size fin ≤ 200 * (m + 1) ^ 2 := by omega
    _ ≤ 1000000 * (n + 1) ^ 4 := q5
    _ = (monomialMajorant piecesConstant 4).eval n := by rw [monomialMajorant_eval, piecesConstant]

/-- The client of the fold of the outputs of a subdivision. -/
def piecesStepClient : Program ((TableState × ℕ) × WiringInterval) (TableState × ℕ) (prodBitEncoding PSB CodeB) PSB :=
  piecesStepProgram.transport (fun x => piecesStep x.1 x.2) fun ⟨st,o⟩ => piecesStepProgram_run st o

/-- **The outputs of a subdivision**, input `((ts, r), outs)`. -/
def piecesFoldProgram : Program ((TableState × ℕ) × List WiringInterval) (TableState × ℕ)
    (prodBitEncoding PSB (listBitEncoding CodeB)) PSB :=
  threadedListFold PSB CodeB piecesStepClient piecesConstant 4 piecesFold_prefixBound

/-- Running the program `piecesFoldProgram` on `(st,outs)` returns `outs.foldl piecesStep st`. -/
theorem piecesFoldProgram_run (st : TableState × ℕ) (outs : List WiringInterval) :
    piecesFoldProgram.run (st,outs) = outs.foldl piecesStep st := by
  rfl

/-- **The subdivision event** (`subT`), input `((ts, a), outs)`. -/
def subTProgram : Program ((TableState × WiringInterval) × List WiringInterval) TableState
    (prodBitEncoding (prodBitEncoding TSB CodeB) (listBitEncoding CodeB)) TSB :=
  let I := prodBitEncoding (prodBitEncoding TSB CodeB) (listBitEncoding CodeB)
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp (projectFirst _ _)
  let a : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ _).comp (projectFirst _ _)
  let outs : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CodeB) := projectSecond _ _
  let sa : Program _ (DecoProgram × ℕ) I pNB := sliceTProgram.comp (ts.fanout a)
  let st : Program _ (TableState × ℕ) I PSB :=
    (((projectFirst _ NB).comp sa).fanout ((projectSecond _ _).comp ts)).fanout ((projectSecond _ NB).comp sa)
  (projectFirst TSB NB).comp (piecesFoldProgram.comp (st.fanout outs))

/-- Running the program `subTProgram` on `((ts,a),outs)` returns `subT ts a outs`. -/
theorem subTProgram_run (ts : TableState) (a : WiringInterval) (outs : List WiringInterval) :
    subTProgram.run ((ts,a),outs) = subT ts a outs := by
  simp only [subTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceTProgram_run, piecesFoldProgram_run]
  unfold subT
  rw [writePiecesT_fold]

/-! ## One event and the replay of a record -/

/-- **One event on a table state** (`stepT` by `stepFlat`), input `(ts, ev)`. -/
def stepTProgram : Program (TableState × WiringEvent) TableState (prodBitEncoding TSB wiringEventBits) TSB :=
  let I := prodBitEncoding TSB wiringEventBits
  let ts : Program _ TableState I TSB := projectFirst _ _
  let kind : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let ivs : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CodeB) := (projectSecond _ _).comp (projectSecond _ _)
  let len : Program _ ℕ I NB := (lengthFramedList CodeB).comp ivs
  let iv (k : ℕ) : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    (selectFramedListGetD CodeB (0,0,0)).comp ((constant I NB k).fanout ivs)
  let isK (k : ℕ) : Program _ Bool I BB := eqP kind (constant I NB k)
  let isL (k : ℕ) : Program _ Bool I BB := eqP len (constant I NB k)
  let cut : Program _ TableState I TSB := cutTProgram.comp (ts.fanout ((iv 0).fanout ((iv 1).fanout (iv 2))))
  let join : Program _ TableState I TSB := joinTProgram.comp (ts.fanout ((iv 0).fanout ((iv 1).fanout (iv 2))))
  let turn : Program _ TableState I TSB := turnTProgram.comp (ts.fanout ((iv 0).fanout (iv 1)))
  let sub : Program _ TableState I TSB := subTProgram.comp ((ts.fanout (iv 0)).fanout
      ((dropFirstFramedList CodeB).comp ivs))
  let cont : Program _ TableState I TSB := contTProgram.comp (ts.fanout ((iv 0).fanout (iv 1)))
  ifProgram (andP (isK WiringEvent.cut) (isL 3)) cut
    (ifProgram (andP (isK WiringEvent.join) (isL 3)) join
      (ifProgram (andP (isK WiringEvent.turn) (isL 2)) turn
        (ifProgram (andP (isK WiringEvent.subdivide) (leP (constant I NB 1) len)) sub
          (ifProgram (andP (isK WiringEvent.continuation) (isL 2)) cont ts))))

/-- Running the program `stepTProgram` on `(ts,ev)` returns `stepT ts ev`. -/
theorem stepTProgram_run (ts : TableState) (ev : WiringEvent) : stepTProgram.run (ts,ev) = stepT ts ev := by
  rw [← stepFlat_eq]
  simp only [stepTProgram, ifProgram_run, andP_run, eqP_run, leP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, lengthFramedList_run, selectFramedListGetD_run,
    dropFirstFramedList_run, cutTProgram_run, joinTProgram_run, turnTProgram_run, subTProgram_run, contTProgram_run]
  rfl

/-- The size of a record is at most the length of its encoding. -/
theorem recordSize_le_size : ∀ evs : List WiringEvent,
    recordSize evs ≤ (listBitEncoding wiringEventBits).size evs
  | [] => Nat.zero_le _
  | ev :: evs => by
    have ih := recordSize_le_size evs
    rw [listBitEncoding_size] at ih ⊢
    have e : wiringEventBits.size ev = 2 * natBitEncoding.size ev.1 + 1 + (listBitEncoding CodeB).size ev.2 :=
      prodBitEncoding_size _ _ _
    have hl := length_le_listBitEncodingSize CodeB ev.2
    simp only [recordSize, List.map_cons, List.sum_cons, listEncodingTokenCount] at ih ⊢
    omega

/-- The record size of a concatenation is the sum of the record sizes. -/
theorem recordSize_append (a b : List WiringEvent) : recordSize (a ++ b) = recordSize a + recordSize b := by
  simp [recordSize, List.map_append, List.sum_append]

/-- The constant of the prefix bound of the replay. -/
def replayConstant : ℕ := 4000000

/-- The intermediate states of the replay fold are bounded by a monomial in the input size. -/
theorem replay_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound TSB wiringEventBits (fun x => stepT x.1 x.2)
      (monomialMajorant replayConstant 6) := by
  intro ts evs consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding TSB wiringEventBits).size (ts,evs) =
      2 * TSB.size ts + 1 + (listBitEncoding wiringEventBits).size evs := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding TSB wiringEventBits).size (ts,evs) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => stepT x.1 x.2) ts consumed = consumed.foldl stepT ts := rfl
  rw [run]
  obtain ⟨l1,l2,F0,T0⟩ := tSB_of_size (ts := ts) (n := n) (by omega)
  have hK : recordSize consumed ≤ n := by
    have h1 := recordSize_le_size evs
    have h2 : recordSize consumed ≤ recordSize evs := by rw [hsplit, recordSize_append]; omega
    omega
  have hiv : ∀ ev ∈ consumed, ∀ iv ∈ ev.2, IvOK (n + 1) iv := by
    intro ev hev iv hiv
    have hev' : ev ∈ evs := by rw [hsplit]; exact List.mem_append_left _ hev
    have h1 : wiringEventBits.size ev ≤ (listBitEncoding wiringEventBits).size evs :=
      elementSize_le_listBitEncodingSize _ hev'
    have e : wiringEventBits.size ev = 2 * natBitEncoding.size ev.1 + 1 + (listBitEncoding CodeB).size ev.2 :=
      prodBitEncoding_size _ _ _
    exact ivOK_of_mem hiv (by omega)
  set K := recordSize consumed with hKdef
  set m := 300 * (n + 1) ^ 3 with hm
  have hp : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
  have hnm : 3 * n + 1 ≤ m := by omega
  have b1 : evBound (ts.1.length + 18 * K) K ≤ evBound (19 * n) n := evBound_mono (by omega) hK
  have b2 : evNeed (ts.1.length + 18 * K) K ≤ evNeed (19 * n) n := evNeed_mono (by omega) hK
  have b3 : K * evBound (ts.1.length + 18 * K) K ≤ n * evBound (19 * n) n := Nat.mul_le_mul hK b1
  have eB : evBound (19 * n) n = (n + 1) * (8 * (19 * n + 6 * n) + 60) := rfl
  have eN : evNeed (19 * n) n = 2 * (19 * n) + 5 + n * (4 * (19 * n + 2 + 6 * n) + 18) + 4 * (19 * n + 2 + 6 * n) +
      10 * (19 * n) + 80 := rfl
  have hbig : ts.1.length + K * evBound (ts.1.length + 18 * K) K + evNeed (ts.1.length + 18 * K) K ≤ m := by
    rw [eB] at b3
    rw [eN] at b2
    nlinarith
  obtain ⟨-,g2,g3,g4,g5⟩ := replayFold_props (m := m) K consumed ts ts.1.length le_rfl
    (by rw [← hKdef, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact depthLE_length ts.1) (fOK_mono F0 (by omega))
    (addrTabOK_mono T0 (by omega)) (fun ev hev iv hiv' => ivOK_mono (hiv ev hev iv hiv') (by omega))
    (by rw [← hKdef]; exact hbig)
  rw [← hKdef] at g4 g5
  set fin := consumed.foldl stepT ts with hfin
  have hL : fin.1.length ≤ m := by omega
  have hT : fin.2.length ≤ m := by omega
  have s1 := tSB_size_le g2 g3
  have q1 : fin.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hL (le_refl _)
  have q2 : fin.2.length * (3 * m + 2) ≤ m * (3 * m + 2) := Nat.mul_le_mul hT (le_refl _)
  have q3 : 4 * (m * (6 * m + 13) + 1) + 1 + 2 * (m * (3 * m + 2) + 1) ≤ 40 * (m + 1) ^ 2 := by nlinarith
  have q4 : m + 1 ≤ 301 * (n + 1) ^ 3 := by rw [hm]; nlinarith
  have q5 : 40 * (m + 1) ^ 2 ≤ 4000000 * (n + 1) ^ 6 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (301 * (n + 1) ^ 3) ^ 2 = 90601 * (n + 1) ^ 6 := by ring
    omega
  calc TSB.size fin ≤ 40 * (m + 1) ^ 2 := by omega
    _ ≤ 4000000 * (n + 1) ^ 6 := q5
    _ = (monomialMajorant replayConstant 6).eval n := by rw [monomialMajorant_eval, replayConstant]

/-- The client of the replay with the step of `stepT`. -/
def stepTClient : Program (TableState × WiringEvent) TableState (prodBitEncoding TSB wiringEventBits) TSB :=
  stepTProgram.transport (fun x => stepT x.1 x.2) fun ⟨ts,ev⟩ => stepTProgram_run ts ev

/-- **The table replay of a record** (`replayT`), input `(ts, record)`. -/
def replayTProgram : Program (TableState × List WiringEvent) TableState
    (prodBitEncoding TSB (listBitEncoding wiringEventBits)) TSB :=
  threadedListFold TSB wiringEventBits stepTClient replayConstant 6 replay_prefixBound

/-- Running the program `replayTProgram` on `(ts,record)` returns `replayT ts record`. -/
theorem replayTProgram_run (ts : TableState) (record : List WiringEvent) :
    replayTProgram.run (ts,record) = replayT ts record := by
  rfl

end SymPlGH.Record.Direct.CompileProg
