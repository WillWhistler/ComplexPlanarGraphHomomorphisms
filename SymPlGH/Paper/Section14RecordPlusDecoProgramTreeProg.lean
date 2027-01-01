module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeSpec
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts

/-!
# The events of a detached tree as a program (Section 14.10)

The tokens of a tree are read into records (`parseStep`), the records into events (`machStep`), the end of a subtree
by one pass over the frames (`cascadeStep`); each pass grows its state by at most the size of its entry, so it is a
program on every input (`linFold`). `treeEvsP` computes the events of a tree from its encoding (`treeEvsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  dropP dropP_run lengthProgram lengthProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run ltP ltP_run leP leP_run isNatProgram isNatProgram_run notP notP_run)

/-! ## Encodings -/

/-- The fields of an event. -/
def Ev.fields : Ev → ℕ × List CToken × ℕ × ℕ × ℕ
  | .lit ts => (0, ts, 0, 0, 0)
  | .dup => (1, [], 0, 0, 0)
  | .rd k p d => (2, [], k, p, d)
  | .xpre p inv => (3, [], p, inv.toNat, 0)
  | .xpost p inv => (4, [], p, inv.toNat, 0)
  | .empty => (5, [], 0, 0, 0)
  | .corner => (6, [], 0, 0, 0)
  | .swap => (7, [], 0, 0, 0)

theorem Bool.toNat_injective' : Function.Injective Bool.toNat := by
  intro a b h; cases a <;> cases b <;> simp_all

theorem Ev.fields_injective : Function.Injective Ev.fields := by
  intro a b h
  cases a <;> cases b <;> simp only [Ev.fields, Prod.mk.injEq] at h <;> simp_all <;>
    first
    | exact Bool.toNat_injective' h.2
    | exact ⟨h.1, Bool.toNat_injective' h.2⟩
    | skip

/-- The encoding of the fields of an event. -/
abbrev evFieldsBits : BitEncoding (ℕ × List CToken × ℕ × ℕ × ℕ) :=
  prodBitEncoding NB (prodBitEncoding TB (prodBitEncoding NB (prodBitEncoding NB NB)))

/-- **An event**: its fields. -/
def evBits : BitEncoding Ev := injBits evFieldsBits Ev.fields Ev.fields_injective

/-- Lists of events. -/
abbrev evsB : BitEncoding (List Ev) := listBitEncoding evBits

/-- A frame. -/
abbrev FrameB : BitEncoding Frame := prodBitEncoding NB evsB

/-- A stack of frames. -/
abbrev StkB : BitEncoding (List Frame) := listBitEncoding FrameB

/-- The state of the reading of the records. -/
abbrev MStB : BitEncoding (List Frame × List Ev) := prodBitEncoding StkB evsB

theorem sz_EvsB (l : List Ev) : evsB.size l = (listBitEncoding evBits).size l := rfl
theorem sz_StkB (l : List Frame) : StkB.size l = (listBitEncoding FrameB).size l := rfl
theorem sz_FrameB (f : Frame) : FrameB.size f = (prodBitEncoding natBitEncoding (listBitEncoding evBits)).size f := rfl
theorem sz_NB (n : ℕ) : NB.size n = natBitEncoding.size n := rfl
theorem sz_LNB (l : List ℕ) : LNB.size l = (listBitEncoding natBitEncoding).size l := rfl
theorem sz_LLNB (l : List (List ℕ)) : (listBitEncoding LNB).size l = (listBitEncoding (listBitEncoding natBitEncoding)).size l := rfl

/-! ## The end of a subtree -/

/-- The state of the pass over the frames: whether it has stopped, the frames kept, and the events. -/
abbrev CSt := Bool × List Frame × List Ev

/-- **One step of the end of a subtree**: a frame whose legs are all read is closed with its events; at the first
other frame the pass stops, with an equality tensor of three legs before every further leg but the last. -/
def cascadeStep (c : CSt) (f : Frame) : CSt :=
  if c.1 then (true, c.2.1 ++ [f], c.2.2)
  else if f.1 ≤ 1 then (false, c.2.1, c.2.2 ++ f.2)
  else if 2 ≤ f.1 - 1 then (true, c.2.1 ++ [(f.1 - 1, f.2 ++ [.swap])], c.2.2 ++ [.dup])
  else (true, c.2.1 ++ [(f.1 - 1, f.2)], c.2.2)

theorem foldl_cascadeStep_stopped : ∀ (st kept : List Frame) (evs : List Ev),
    st.foldl cascadeStep (true, kept, evs) = (true, kept ++ st, evs)
  | [], kept, evs => by simp
  | f :: st, kept, evs => by
      rw [List.foldl_cons, cascadeStep, if_pos rfl, foldl_cascadeStep_stopped st]
      simp

/-- **The pass over the frames is the end of a subtree.** -/
theorem foldl_cascadeStep : ∀ (st kept : List Frame) (evs : List Ev),
    (st.foldl cascadeStep (false, kept, evs)).2 = (kept ++ (cascade st evs).1, (cascade st evs).2)
  | [], kept, evs => by simp [cascade]
  | (rem, post) :: st, kept, evs => by
      rw [List.foldl_cons, cascadeStep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold cascade
      by_cases h1 : rem ≤ 1
      · simp only [h1, ↓reduceIte]
        exact foldl_cascadeStep st kept (evs ++ post)
      · by_cases h2 : 2 ≤ rem - 1
        · simp only [h1, h2, ↓reduceIte, foldl_cascadeStep_stopped]
          simp
        · simp only [h1, h2, ↓reduceIte, foldl_cascadeStep_stopped]
          simp

/-- The state of the pass over the frames. -/
abbrev cStB : BitEncoding CSt := prodBitEncoding BB (prodBitEncoding StkB evsB)

/-- The size of the fixed events. -/
abbrev tcS : ℕ := evBits.size (.swap)
abbrev dupS : ℕ := evBits.size .dup

theorem bool_size (b : Bool) : BB.size b = 1 := by cases b <;> rfl

theorem sz_tc : tcS = evBits.size (.swap) := rfl
theorem sz_dup : dupS = evBits.size .dup := rfl

theorem cascadeStep_size (c : CSt) (f : Frame) :
    cStB.size (cascadeStep c f) ≤ cStB.size c + 4 * FrameB.size f + (8 * tcS + 2 * dupS + 20) := by
  obtain ⟨b, kept, evs⟩ := c
  obtain ⟨rem, post⟩ := f
  have hm : natBitEncoding.size (rem - 1) ≤ natBitEncoding.size rem := natBitEncoding_size_mono (by (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega)
  have hp := lsize_append_le evBits evs post
  unfold cascadeStep
  split_ifs <;>
    simp only [prodBitEncoding_size, bool_size, lsize_snoc] at * <;> (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega

/-- **One step of the end of a subtree**, as a program. -/
def cascadeStepP : Program (CSt × Frame) CSt (prodBitEncoding cStB FrameB) cStB :=
  let I := prodBitEncoding cStB FrameB
  let stopped : Program (CSt × Frame) Bool I BB := (projectFirst BB _).comp (projectFirst cStB FrameB)
  let kept : Program (CSt × Frame) (List Frame) I StkB :=
    (projectFirst StkB evsB).comp ((projectSecond BB _).comp (projectFirst cStB FrameB))
  let evs : Program (CSt × Frame) (List Ev) I evsB :=
    (projectSecond StkB evsB).comp ((projectSecond BB _).comp (projectFirst cStB FrameB))
  let fr : Program (CSt × Frame) Frame I FrameB := projectSecond cStB FrameB
  let rem : Program (CSt × Frame) ℕ I NB := (projectFirst NB evsB).comp fr
  let post : Program (CSt × Frame) (List Ev) I evsB := (projectSecond NB evsB).comp fr
  ifProgram stopped ((constant I BB true).fanout ((appP kept (singleProgram fr)).fanout evs))
    (ifProgram (leP rem (natProgram 1)) ((constant I BB false).fanout (kept.fanout (appP evs post)))
      (ifProgram (leP (natProgram 2) (subP rem (natProgram 1)))
        ((constant I BB true).fanout ((appP kept (singleProgram ((subP rem (natProgram 1)).fanout
          (appP post (constant I evsB [.swap]))))).fanout (appP evs (constant I evsB [.dup]))))
        ((constant I BB true).fanout ((appP kept (singleProgram ((subP rem (natProgram 1)).fanout post))).fanout evs))))

@[simp] theorem cascadeStepP_run (c : CSt) (f : Frame) : cascadeStepP.run (c, f) = cascadeStep c f := by
  obtain ⟨b, kept, evs⟩ := c
  obtain ⟨rem, post⟩ := f
  unfold cascadeStep
  by_cases hb : b = true
  · subst hb; simp [cascadeStepP, ifProgram_run, constant_run]
  · have hb' : b = false := by simpa using hb
    subst hb'
    by_cases h1 : rem ≤ 1
    · simp [cascadeStepP, ifProgram_run, constant_run, natProgram_run, h1]
    · by_cases h2 : 2 ≤ rem - 1
      · simp [cascadeStepP, ifProgram_run, constant_run, natProgram_run, h1, h2]
      · simp [cascadeStepP, ifProgram_run, constant_run, natProgram_run, h1, h2]

/-- **The end of a subtree**, as a program. -/
def cascadeP : Program (List Frame × List Ev) (List Frame × List Ev) MStB MStB :=
  let fold := linFold cStB FrameB cascadeStepP 4 (8 * tcS + 2 * dupS + 20)
    (fun c f => by rw [cascadeStepP_run]; exact cascadeStep_size c f)
  ((projectFirst StkB evsB).comp ((projectSecond BB _).comp fold) |>.fanout
    ((projectSecond StkB evsB).comp ((projectSecond BB _).comp fold))).comp
    (((constant MStB BB false).fanout ((constant MStB StkB []).fanout (projectSecond StkB evsB))).fanout
      (projectFirst StkB evsB))

@[simp] theorem cascadeP_run (st : List Frame) (evs : List Ev) : cascadeP.run (st, evs) = cascade st evs := by
  have h := foldl_cascadeStep st [] evs
  simp only [List.nil_append] at h
  have hrun : (fun s x => cascadeStepP.run (s, x)) = cascadeStep := by funext s x; simp
  simp only [cascadeP, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run,
    linFold_run, hrun]
  try rw [h]

/-! ## The reading of the records -/

theorem cascade_size : ∀ (st : List Frame) (evs : List Ev),
    MStB.size (cascade st evs) ≤ MStB.size (st, evs) + (8 * tcS + 2 * dupS + 20)
  | [], evs => by simp [cascade]
  | (rem, post) :: st, evs => by
      have hm : natBitEncoding.size (rem - 1) ≤ natBitEncoding.size rem := natBitEncoding_size_mono (by (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega)
      have hp := lsize_append_le evBits evs post
      unfold cascade
      by_cases h1 : rem ≤ 1
      · simp only [h1, ↓reduceIte]
        have ih := cascade_size st (evs ++ post)
        simp only [prodBitEncoding_size, listBitEncoding_size_cons'] at ih ⊢
        (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
      · by_cases h2 : 2 ≤ rem - 1
        · simp only [h1, h2, ↓reduceIte, prodBitEncoding_size, listBitEncoding_size_cons', lsize_snoc]
          (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
        · simp only [h1, h2, ↓reduceIte, prodBitEncoding_size, listBitEncoding_size_cons']
          (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega

/-- The size of an event is that of its fields. -/
theorem evBits_size (e : Ev) : evBits.size e = evFieldsBits.size e.fields := rfl

/-- The constant part of the growth of a step of the reading of the records. -/
abbrev machC : ℕ :=
  8 * tcS + 2 * dupS + 20 + 2 * evBits.size .empty + 2 * evBits.size .corner + 4 * tcS + 4 * dupS +
    20 * natBitEncoding.size 4 + 20 * natBitEncoding.size 3 + 20 * natBitEncoding.size 2 + 20 * natBitEncoding.size 1 +
    20 * natBitEncoding.size 0 + 200

theorem machStep_size (st : List Frame × List Ev) (r : List ℕ) :
    MStB.size (machStep st r) ≤ MStB.size st + 40 * LNB.size r + machC := by
  obtain ⟨stk, evs⟩ := st
  simp only [machC]
  have g1 := lsize_getD_le r 1
  have g2 := lsize_getD_le r 2
  have g3 := lsize_getD_le r 3
  have g4 := lsize_getD_le r 4
  have hb : ∀ b : Bool, natBitEncoding.size b.toNat ≤ natBitEncoding.size 1 := fun b =>
    natBitEncoding_size_mono (by cases b <;> simp)
  unfold machStep
  split_ifs with h1 h2 h3 h4 h5
  · have := cascade_size stk (evs ++ [.empty])
    simp only [prodBitEncoding_size, lsize_snoc] at this ⊢
    (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
  · simp only [prodBitEncoding_size, listBitEncoding_size_cons', lsize_nil]
    (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
  · simp only [prodBitEncoding_size, listBitEncoding_size_cons', lsize_snoc, lsize_singleton, lsize_nil]
    (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
  · have hb1 := hb (r.getD 3 0 == 1)
    simp only [prodBitEncoding_size, listBitEncoding_size_cons', lsize_snoc, lsize_singleton, evBits_size,
      Ev.fields, lsize_nil]
    (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
  · have := cascade_size stk (evs ++ [.rd (r.getD 2 0) (r.getD 3 0) (r.getD 4 0)])
    simp only [prodBitEncoding_size, lsize_snoc, evBits_size, Ev.fields, lsize_nil] at this ⊢
    (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega
  · have := cascade_size stk (evs ++ [.corner])
    simp only [prodBitEncoding_size, lsize_snoc] at this ⊢
    (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega

section Mach

variable {X : Type} {eX : BitEncoding X}

/-- An event from a program of its fields. -/
def evOfP (f : Program X (ℕ × List CToken × ℕ × ℕ × ℕ) eX evFieldsBits) (e : X → Ev)
    (h : ∀ x, f.run x = (e x).fields) : Program X Ev eX evBits :=
  castP evBits f e fun x => by rw [h]; rfl

@[simp] theorem evOfP_run (f : Program X (ℕ × List CToken × ℕ × ℕ × ℕ) eX evFieldsBits) (e : X → Ev)
    (h : ∀ x, f.run x = (e x).fields) (x : X) : (evOfP f e h).run x = e x := rfl

/-- The fields of an event with the tag `t` and three numbers. -/
abbrev evF (t : ℕ) (a b c : Program X ℕ eX NB) : Program X (ℕ × List CToken × ℕ × ℕ × ℕ) eX evFieldsBits :=
  (constant eX NB t).fanout ((constant eX TB []).fanout (a.fanout (b.fanout c)))

end Mach

/-- The input of a step of the reading of the records. -/
abbrev MInB : BitEncoding ((List Frame × List Ev) × List ℕ) := prodBitEncoding MStB LNB

/-- The frames, the events and the record of the input of a step. -/
abbrev mStk : Program ((List Frame × List Ev) × List ℕ) (List Frame) MInB StkB :=
  (projectFirst StkB evsB).comp (projectFirst MStB LNB)
abbrev mEvs : Program ((List Frame × List Ev) × List ℕ) (List Ev) MInB evsB :=
  (projectSecond StkB evsB).comp (projectFirst MStB LNB)
abbrev mR : Program ((List Frame × List Ev) × List ℕ) (List ℕ) MInB LNB := projectSecond MStB LNB
abbrev mFld (k : ℕ) : Program ((List Frame × List Ev) × List ℕ) ℕ MInB NB := getDP (natProgram k) mR 0
abbrev mFlag : Program ((List Frame × List Ev) × List ℕ) ℕ MInB NB := ifProgram (isNatProgram (mFld 3) 1) (natProgram 1) (natProgram 0)

theorem beq_one_toNat (n : ℕ) : (n == 1).toNat = if n = 1 then 1 else 0 := by
  by_cases h : n = 1 <;> simp [h]

theorem mFlag_run (x : (List Frame × List Ev) × List ℕ) : mFlag.run x = (x.2.getD 3 0 == 1).toNat := by
  rw [beq_one_toNat]
  simp only [mFlag, ifProgram_run, isNatProgram_run, getDP_run, natProgram_run, mFld, mR, projectSecond_run, decide_eq_true_eq]

/-- The end of a subtree with the event appended. -/
def mClose (ev : Program ((List Frame × List Ev) × List ℕ) Ev MInB evBits) :
    Program ((List Frame × List Ev) × List ℕ) (List Frame × List Ev) MInB MStB :=
  cascadeP.comp (mStk.fanout (appP mEvs (singleProgram ev)))

@[simp] theorem mClose_run (ev : Program ((List Frame × List Ev) × List ℕ) Ev MInB evBits)
    (x : (List Frame × List Ev) × List ℕ) : (mClose ev).run x = cascade x.1.1 (x.1.2 ++ [ev.run x]) := by
  simp [mClose]

/-- The events of a crossing read from a record. -/
def mXpost : Program ((List Frame × List Ev) × List ℕ) Ev MInB evBits :=
  evOfP (evF 4 (mFld 2) mFlag (natProgram 0)) (fun x => .xpost (x.2.getD 2 0) (x.2.getD 3 0 == 1))
    (fun x => by simp [mFlag_run, natProgram_run, Ev.fields, constant_run, beq_one_toNat])
def mXpre : Program ((List Frame × List Ev) × List ℕ) Ev MInB evBits :=
  evOfP (evF 3 (mFld 2) mFlag (natProgram 0)) (fun x => .xpre (x.2.getD 2 0) (x.2.getD 3 0 == 1))
    (fun x => by simp [mFlag_run, natProgram_run, Ev.fields, constant_run, beq_one_toNat])
def mRd : Program ((List Frame × List Ev) × List ℕ) Ev MInB evBits :=
  evOfP (evF 2 (mFld 2) (mFld 3) (mFld 4)) (fun x => .rd (x.2.getD 2 0) (x.2.getD 3 0) (x.2.getD 4 0))
    (fun x => by simp [natProgram_run, Ev.fields, constant_run, List.getD_eq_getElem?_getD])

/-- **One step of the reading of the records**, as a program. -/
def machStepP : Program ((List Frame × List Ev) × List ℕ) (List Frame × List Ev) MInB MStB :=
  ifProgram (andP (isNatProgram (lengthProgram mR) 2) (isNatProgram (mFld 0) 0))
    (ifProgram (isNatProgram (mFld 1) 0) (mClose (constant _ evBits .empty))
      (ifProgram (isNatProgram (mFld 1) 1) ((consP (constant _ FrameB (1, [])) mStk).fanout mEvs)
        ((consP ((mFld 1).fanout (constant _ evsB [.swap])) mStk).fanout
          (appP mEvs (constant _ evsB [.dup])))))
    (ifProgram (andP (isNatProgram (lengthProgram mR) 4) (isNatProgram (mFld 0) 1))
      ((consP ((natProgram 1).fanout (singleProgram mXpost)) mStk).fanout (appP mEvs (singleProgram mXpre)))
      (ifProgram (andP (isNatProgram (lengthProgram mR) 5) (isNatProgram (mFld 0) 2)) (mClose mRd) (mClose (constant _ evBits .corner))))

theorem headD_eq_getD (r : List ℕ) : r.headD 0 = r.getD 0 0 := by cases r <;> rfl

@[simp] theorem machStepP_run (st : List Frame × List Ev) (r : List ℕ) : machStepP.run (st, r) = machStep st r := by
  obtain ⟨stk, evs⟩ := st
  simp only [machStepP, ifProgram_run, andP_run, isNatProgram_run, lengthProgram_run, getDP_run, natProgram_run, mR, mStk, mEvs, mFld,
    Program.comp_run, projectFirst_run, projectSecond_run, Program.fanout_run, consP_run, appP_run, singleProgram_run,
    constant_run, mClose_run, Bool.and_eq_true, decide_eq_true_eq, mXpost, mXpre, mRd, evOfP_run]
  unfold machStep
  simp only [headD_eq_getD]

/-- **The reading of the records into events**, as a program. -/
def machFoldP : Program ((List Frame × List Ev) × List (List ℕ)) (List Frame × List Ev)
    (prodBitEncoding MStB (listBitEncoding LNB)) MStB :=
  linFold MStB LNB machStepP 40 machC (fun st r => by rw [machStepP_run]; exact machStep_size st r)

@[simp] theorem machFoldP_run (st : List Frame × List Ev) (rs : List (List ℕ)) :
    machFoldP.run (st, rs) = rs.foldl machStep st := by
  have hrun : (fun s x => machStepP.run (s, x)) = machStep := by funext s x; simp
  simp [machFoldP, hrun]

/-! ## The reading of the tokens into records -/

/-- The state of the reading of the tokens. -/
abbrev PStB : BitEncoding (List ℕ × List (List ℕ)) := prodBitEncoding LNB (listBitEncoding LNB)

/-- The number of fields of a record, as a program. -/
def recArityP {X : Type} {eX : BitEncoding X} (t : Program X ℕ eX NB) : Program X ℕ eX NB :=
  ifProgram (isNatProgram t 0) (natProgram 1) (ifProgram (isNatProgram t 1) (natProgram 3) (ifProgram (isNatProgram t 2) (natProgram 4) (ifProgram (isNatProgram t 3) (natProgram 1)
    (natProgram 0))))

@[simp] theorem recArityP_run {X : Type} {eX : BitEncoding X} (t : Program X ℕ eX NB) (x : X) :
    (recArityP t).run x = recArity (t.run x) := by
  unfold recArityP recArity
  by_cases h0 : t.run x = 0
  · simp [ifProgram_run, h0, natProgram_run]
  · by_cases h1 : t.run x = 1
    · simp [ifProgram_run, h1, natProgram_run]
    · by_cases h2 : t.run x = 2
      · simp [ifProgram_run, h2, natProgram_run]
      · by_cases h3 : t.run x = 3
        · simp [ifProgram_run, h3, natProgram_run]
        · simp only [ifProgram_run, isNatProgram_run, h0, h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte, natProgram_run]
          try (split <;> simp_all)

/-- **One step of the reading of the tokens**, as a program. -/
def parseStepP : Program ((List ℕ × List (List ℕ)) × ℕ) (List ℕ × List (List ℕ)) (prodBitEncoding PStB NB) PStB :=
  let buf := (projectFirst LNB (listBitEncoding LNB)).comp (projectFirst PStB NB)
  let recs := (projectSecond LNB (listBitEncoding LNB)).comp (projectFirst PStB NB)
  let b := appP buf (singleProgram (projectSecond PStB NB))
  ifProgram (equal.comp ((lengthProgram b).fanout (addP (recArityP (getDP (natProgram 0) b 0)) (natProgram 1))))
    ((constant _ LNB []).fanout (appP recs (singleProgram b))) (b.fanout recs)

@[simp] theorem parseStepP_run (st : List ℕ × List (List ℕ)) (x : ℕ) : parseStepP.run (st, x) = parseStep st x := by
  obtain ⟨buf, recs⟩ := st
  simp only [parseStepP, ifProgram_run, Program.comp_run, equal_run, lengthProgram_run, appP_run, singleProgram_run, addP_run,
    recArityP_run, getDP_run, natProgram_run, projectFirst_run, projectSecond_run, Program.fanout_run, constant_run]
  try (unfold parseStep; try simp only [headD_eq_getD]
       split_ifs <;> first | rfl | (exfalso; simp_all [-List.getD_eq_getElem?_getD]))

theorem parseStep_size (st : List ℕ × List (List ℕ)) (x : ℕ) :
    PStB.size (parseStep st x) ≤ PStB.size st + 4 * NB.size x + 12 := by
  obtain ⟨buf, recs⟩ := st
  unfold parseStep
  split_ifs <;> simp only [prodBitEncoding_size, lsize_snoc, lsize_nil] <;> (try simp only [sz_EvsB, sz_StkB, sz_NB, sz_LNB, sz_LLNB, sz_FrameB, sz_tc, sz_dup] at *) <;> omega

/-- **The reading of the tokens into records**, as a program. -/
def parseFoldP : Program ((List ℕ × List (List ℕ)) × List ℕ) (List ℕ × List (List ℕ))
    (prodBitEncoding PStB LNB) PStB :=
  linFold PStB NB parseStepP 4 12 (fun st x => by rw [parseStepP_run]; exact parseStep_size st x)

@[simp] theorem parseFoldP_run (st : List ℕ × List (List ℕ)) (xs : List ℕ) :
    parseFoldP.run (st, xs) = xs.foldl parseStep st := by
  have hrun : (fun s x => parseStepP.run (s, x)) = parseStep := by funext s x; simp
  simp [parseFoldP, hrun]

/-- **The events of a tree**, as a program on its encoding. -/
def treeEvsP {X : Type} {eX : BitEncoding X} (t : Program X RTree eX rtreeBits) : Program X (List Ev) eX evsB :=
  (projectSecond StkB evsB).comp (machFoldP.comp ((constant eX MStB ([], [])).fanout
    ((projectSecond LNB (listBitEncoding LNB)).comp (parseFoldP.comp
      ((constant eX PStB ([], [])).fanout (rtreeCodeP t))))))

@[simp] theorem treeEvsP_run {X : Type} {eX : BitEncoding X} (t : Program X RTree eX rtreeBits) (x : X) :
    (treeEvsP t).run x = treeEvs (t.run x) := by
  rw [← treeEvs_of_code]
  simp [treeEvsP, constant_run]

end SymPlGH.Paper.Section14Record
