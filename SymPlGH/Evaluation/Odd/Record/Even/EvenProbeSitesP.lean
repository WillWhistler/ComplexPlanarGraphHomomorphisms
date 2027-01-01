module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeSites
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# The visit frames of the probe walk on an island core, as programs

Lemma 14.37 (the column `u_c` at an outer column `c` is computed with one ledger), Lemma 14.36 (the readings of
the local maps and of the leaves at their twists and output selected words, the labels of the directions computed at a
complete assignment by the fixed banks), Lemma 14.37 (polynomially many entries of polynomial bit length).

The pass of the visit frames (`pSitesStepG`) runs on an environment, at a state of the frames: one step reads the tag,
the first tokens, the number of variables and of word nodes of the first arm and the length of its output word off the
environment, the states of the arms by programs at the token, cuts the term at the context, and pushes the frames of
the arms (`pSitesStepPG`, `pSitesStepPG_run`). The pass over the tokens up to the root of the core is a capped fold
(`pSitesFoldPG`) whose states are frames after as many steps (`PSOKG`), so they stay within a polynomial of the input
of the fold (`psOK_stepG`, `psOK_size_leG`); at its cap it gives the visit frames of the core (`probeSitesPG_run`).
At the twists, on the environment of the walk, the programs are `pSitesStepP` and `probeSitesP`, with the cap
`psites_state_le_cap` (`probeSitesP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr DecoProgram eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Frames as programs -/

section Frames

variable {G St : Type} (eG : BitEncoding G) (eSt : BitEncoding St)

/-- The encoding of a state of the pass of the visit frames at a state of the frames. -/
abbrev psBitsG : BitEncoding (PSiteSt G St) :=
  prodBitEncoding (listBitEncoding (wgFrBits eG eSt))
    (prodBitEncoding NB (listBitEncoding (optionBitEncoding (wgFrBits eG eSt))))

variable {I : Type} {eI : BitEncoding I} {eG eSt}

/-- A frame from programs of its fields. -/
def pfMkG (t : ℕ) (p yv off : Program I ℕ eI NB) (h : Program I G eI eG) (σ : Program I St eI eSt) :
    Program I (WFrame G St) eI (wgFrBits eG eSt) :=
  (constant eI NB t).fanout (p.fanout (yv.fanout (off.fanout (h.fanout σ))))

/-- The frame-building program runs to the frame of the values of its component programs. -/
@[simp] theorem pfMkG_run (t : ℕ) (p yv off : Program I ℕ eI NB) (h : Program I G eI eG) (σ : Program I St eI eSt)
    (i : I) : (pfMkG t p yv off h σ).run i = (t, p.run i, yv.run i, off.run i, h.run i, σ.run i) := by
  simp [pfMkG]

/-- The variable offset of a frame. -/
def frYvPG (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x))

/-- The offset of a frame in the oracle. -/
def frOffPG (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x)))

/-- The state of a frame. -/
def frHPG (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) : Program I G eI eG :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp x))))

/-- The term of a frame. -/
def frSigPG (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) : Program I St eI eSt :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp x))))

/-- The program reading the variable offset of a frame returns the third component of the frame. -/
@[simp] theorem frYvPG_run (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) (i : I) :
    (frYvPG x).run i = (x.run i).2.2.1 := by
  simp [frYvPG]

/-- The program reading the oracle offset of a frame returns its fourth component. -/
@[simp] theorem frOffPG_run (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) (i : I) :
    (frOffPG x).run i = (x.run i).2.2.2.1 := by
  simp [frOffPG]

/-- The program reading the state of a frame returns its fifth component. -/
@[simp] theorem frHPG_run (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) (i : I) :
    (frHPG x).run i = (x.run i).2.2.2.2.1 := by
  simp [frHPG]

/-- The program reading the selected word of a frame returns its last component. -/
@[simp] theorem frSigPG_run (x : Program I (WFrame G St) eI (wgFrBits eG eSt)) (i : I) :
    (frSigPG x).run i = (x.run i).2.2.2.2.2 := by
  simp [frSigPG]

end Frames

/-! ## One step of the pass on an environment, at a state of the frames -/

section StepG

variable {E G St : Type} (eE : BitEncoding E) (eG : BitEncoding G) (eSt : BitEncoding St)
  (tagP startP nVP nWP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (blkProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (tenSP crSP : Program (E × (ℕ × G)) G (prodBitEncoding eE (prodBitEncoding NB eG)) eG)
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt) (dfr : WFrame G St)

local notation "XS" => (E × PSiteSt G St) × ℕ
local notation "XE" => prodBitEncoding (prodBitEncoding eE (psBitsG eG eSt)) NB

/-- The environment of a step. -/
def sEnvPG : Program XS E XE eE := (projectFirst _ _).comp (projectFirst _ _)
/-- The stacked frames of a step. -/
def sStkPG : Program XS (List (WFrame G St)) XE (listBitEncoding (wgFrBits eG eSt)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
/-- The skip mark of a step. -/
def sMarkPG : Program XS ℕ XE NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
  (projectFirst _ _)))
/-- The frames given before a step. -/
def sOutPG : Program XS (List (Option (WFrame G St))) XE (listBitEncoding (optionBitEncoding (wgFrBits eG eSt))) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
/-- The token of a step. -/
def sTokPG : Program XS ℕ XE NB := projectSecond _ _

/-- A program of the environment at a position, in a step. -/
def sAtPG {O : Type} {eO : BitEncoding O} (f : Program (E × ℕ) O (prodBitEncoding eE NB) eO)
    (p : Program XS ℕ XE NB) : Program XS O XE eO :=
  f.comp ((sEnvPG eE eG eSt).fanout p)

/-- The program reading the environment of a step input returns it. -/
@[simp] theorem sEnvPG_run (x : XS) : (sEnvPG eE eG eSt).run x = x.1.1 := rfl
/-- The program reading the stack of a step input returns it. -/
@[simp] theorem sStkPG_run (x : XS) : (sStkPG eE eG eSt).run x = x.1.2.1 := rfl
/-- The program reading the skip mark of a step input returns it. -/
@[simp] theorem sMarkPG_run (x : XS) : (sMarkPG eE eG eSt).run x = x.1.2.2.1 := rfl
/-- The program reading the frames given so far of a step input returns them. -/
@[simp] theorem sOutPG_run (x : XS) : (sOutPG eE eG eSt).run x = x.1.2.2.2 := rfl
/-- The program reading the token of a step input returns it. -/
@[simp] theorem sTokPG_run (x : XS) : (sTokPG eE eG eSt).run x = x.2 := rfl

/-- A program at the environment and a computed position runs as the client at the environment and the value of the
position program. -/
@[simp] theorem sAtPG_run {O : Type} {eO : BitEncoding O} (f : Program (E × ℕ) O (prodBitEncoding eE NB) eO)
    (p : Program XS ℕ XE NB) (x : XS) : (sAtPG eE eG eSt f p).run x = f.run (x.1.1, p.run x) := rfl

/-- **One step of the pass of the visit frames as a program, at a state of the frames** (`pSitesStepG`), on the
environment, the state of the pass and the token. -/
def pSitesStepPG : Program XS (E × PSiteSt G St) XE (prodBitEncoding eE (psBitsG eG eSt)) :=
  let env := sEnvPG eE eG eSt
  let K := sStkPG eE eG eSt
  let b := sMarkPG eE eG eSt
  let out := sOutPG eE eG eSt
  let t := sTokPG eE eG eSt
  let hd : Program XS (Option (WFrame G St)) XE (optionBitEncoding (wgFrBits eG eSt)) :=
    (selectOptionalFramedList (wgFrBits eG eSt)).comp ((constant _ NB 0).fanout K)
  let fr : Program XS (WFrame G St) XE (wgFrBits eG eSt) := getDP (constant _ NB 0) K dfr
  let tl : Program XS (List (WFrame G St)) XE (listBitEncoding (wgFrBits eG eSt)) :=
    (dropVariableFramedList (wgFrBits eG eSt)).comp ((constant _ NB 1).fanout K)
  let v := frYvPG fr
  let off := frOffPG fr
  let h := frHPG fr
  let σ := frSigPG fr
  let tag := sAtPG eE eG eSt tagP t
  let t1 := subP t (constant _ NB 1)
  let pf := subP (sAtPG eE eG eSt startP t1) (constant _ NB 1)
  let nVf := sAtPG eE eG eSt nVP pf
  let nWf := sAtPG eE eG eSt nWP pf
  let iLf := sAtPG eE eG eSt iLP pf
  let isC := andBP (isNatProgram tag 8) (notP (sAtPG eE eG eSt blkProgram t))
  let isT := isNatProgram tag 9
  let cutT := tkP.comp (env.fanout (σ.fanout iLf))
  let cutD := drP.comp (env.fanout (σ.fanout iLf))
  let skip := orBP (leP b t) (notP ((optionIsSome (wgFrBits eG eSt)).comp hd))
  let hC := crSP.comp (env.fanout (t.fanout h))
  let hT := tenSP.comp (env.fanout (t.fanout h))
  let stC := consP (pfMkG 0 t1 (addP v nVf) (addP off nWf) hC σ) (consP (pfMkG 0 pf v off h σ) tl)
  let stT := consP (pfMkG 0 t1 (addP v nVf) (addP off nWf) h cutD) (consP (pfMkG 0 pf v off hT cutT) tl)
  let st := sAtPG eE eG eSt startP t
  let K' := ifProgram skip K (ifProgram isC stC (ifProgram isT stT tl))
  let b' := ifProgram skip b (ifProgram (orBP isC isT) b (ifProgram (leP st t) st t))
  let o := ifProgram skip (constant _ (optionBitEncoding (wgFrBits eG eSt)) none)
    ((optionSome (wgFrBits eG eSt)).comp (pfMkG 0 t v off h σ))
  env.fanout (K'.fanout (b'.fanout (consP o out)))

variable {eE eG eSt} in
/-- **The pass of the visit frames on an environment, at a state of the frames**: the data at the tokens and the
states of the arms read by the programs at the environment, the terms cut by the programs. -/
abbrev pSitesStepEG (env : E) : ℕ → PSiteSt G St → PSiteSt G St :=
  pSitesStepG (fun p => tagP.run (env, p)) (fun p => startP.run (env, p)) (fun p => nVP.run (env, p))
    (fun p => nWP.run (env, p)) (fun p => iLP.run (env, p)) (fun p h => tenSP.run (env, (p, h)))
    (fun p h => crSP.run (env, (p, h))) (fun p => blkProgram.run (env, p)) (fun σ n => tkP.run (env, (σ, n)))
    (fun σ n => drP.run (env, (σ, n)))

/-- **The program of one step is the step of the pass** at the data read off the environment. -/
theorem pSitesStepPG_run (env : E) (st : PSiteSt G St) (t : ℕ) :
    (pSitesStepPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr).run ((env, st), t) =
      (env, pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) := by
  obtain ⟨K, b, out⟩ := st
  simp only [pSitesStepPG, pSitesStepEG, Program.fanout_run, Program.comp_run, sEnvPG_run, sStkPG_run, sMarkPG_run,
    sOutPG_run, sTokPG_run, sAtPG_run, constant_run, ifProgram_run, orBP_run, andBP_run, leP_run, notP_run, isNatProgram_run,
    consP_run, getDP_run, selectOptionalFramedList_run, dropVariableFramedList_run, optionIsSome_run,
    optionSome_run, subP_run, addP_run, pfMkG_run, frYvPG_run, frOffPG_run, frHPG_run, frSigPG_run]
  rcases K with _ | ⟨⟨k, p, v, off, h, σ⟩, K⟩
  · by_cases hb : b ≤ t <;> simp [pSitesStepG, hb]
  · by_cases hb : b ≤ t
    · simp [pSitesStepG, hb]
    · by_cases h8 : tagP.run (env, t) = 8
      · by_cases hi : blkProgram.run (env, t) = false
        · simp [pSitesStepG, hb, h8, hi]
        · have hi' : blkProgram.run (env, t) = true := by simpa using hi
          simp [pSitesStepG, hb, h8, hi', min_def]; split_ifs <;> simp_all
      · by_cases h9 : tagP.run (env, t) = 9
        · simp [pSitesStepG, hb, h9]
        · simp [pSitesStepG, hb, h8, h9, min_def]; split_ifs <;> simp_all

/-- The capped fold of the steps of the pass. -/
def pSitesFoldPG (C e : ℕ) [Inhabited E] : Program ((E × PSiteSt G St) × List ℕ) (E × PSiteSt G St)
    (prodBitEncoding (prodBitEncoding eE (psBitsG eG eSt)) (listBitEncoding NB))
    (prodBitEncoding eE (psBitsG eG eSt)) :=
  boundedFold (prodBitEncoding eE (psBitsG eG eSt)) NB
    (pSitesStepPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr) ((default : E), ([], 0, [])) C e

/-- Folding the step program of the pass over a list of tokens keeps the environment and folds the evaluated step of
the pass over the tokens. -/
theorem foldl_pSitesStepPG (env : E) : ∀ (ts : List ℕ) (st : PSiteSt G St),
    ts.foldl (fun s x => (pSitesStepPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr).run (s, x))
        (env, st) =
      (env, ts.foldl (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) st)
  | [], _ => rfl
  | t :: ts, st => by
      rw [List.foldl_cons, pSitesStepPG_run, foldl_pSitesStepPG env ts, List.foldl_cons]

/-- **Where every state reached fits the cap, the capped fold is the pass** over its tokens. -/
theorem pSitesFoldPG_run (C e : ℕ) [Inhabited E] (env : E) (st : PSiteSt G St) (ts : List ℕ)
    (hbound : ∀ k, k ≤ ts.length → (prodBitEncoding eE (psBitsG eG eSt)).size
        (env, (ts.take k).foldl
          (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) st) ≤
      C * ((prodBitEncoding (prodBitEncoding eE (psBitsG eG eSt)) (listBitEncoding NB)).size ((env, st), ts) + 1) ^ e) :
    (pSitesFoldPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr C e).run ((env, st), ts) =
      (env, ts.foldl (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) st) := by
  unfold pSitesFoldPG
  rw [boundedFold_run _ _ _ _ _ _ _ _ ?_]
  · exact foldl_pSitesStepPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr env ts st
  · intro consumed remaining hsplit
    have hk : consumed.length ≤ ts.length := by rw [hsplit, List.length_append]; omega
    have e1 : stateAfter (pSitesStepPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr).run (env, st)
        consumed = (env, consumed.foldl
          (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) st) :=
      foldl_pSitesStepPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr env consumed st
    have e2 : ts.take consumed.length = consumed := by
      rw [hsplit]
      exact List.take_left' rfl
    rw [e1]
    have := hbound consumed.length hk
    rw [e2] at this
    exact this

end StepG

/-! ## One step of the pass on the environment of the walk, at the twists -/

section Step

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)

local notation "PI" => WEnv T Gl d × ℕ
local notation "PE" => prodBitEncoding (wenvBits T LB Gl d) NB

/-- **The twist of the left arm of a tensor product at the token of the tensor product**: the top label of the right
arm, at the token before, times the twist. -/
def topMulProgram : Program (WEnv T Gl d × (ℕ × R.Perms)) R.Perms
    (prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding NB permsBits)) permsBits :=
  permMulProgram.comp (((wTopProgram T LB Gl d).comp ((projectFirst _ _).fanout
    (subP ((projectFirst _ _).comp (projectSecond _ _)) (constant _ NB 1)))).fanout
    ((projectSecond _ _).comp (projectSecond _ _)))

/-- The program of the twist of the left arm returns the top label of the token before the given one multiplied by the
twist. -/
@[simp] theorem topMulProgram_run (env : WEnv T Gl d) (t : ℕ) (h : R.Perms) :
    (topMulProgram T LB Gl d).run (env, (t, h)) = (wTopProgram T LB Gl d).run (env, t - 1) * h := by
  simp [topMulProgram]

end Step

/-! ## The states of the pass are small -/

section CapG

/-- **A frame of the pass after `k` steps**: a kind of at most `4`, a token of at most `SP` bits, offsets of at most
`SY + k` and `SO + k` bits and a term with the invariant `TOK` after `k` steps. -/
def FrOKG {G St : Type} (TOK : ℕ → St → Prop) (SP SY SO k : ℕ) (fr : WFrame G St) : Prop :=
  fr.1 ≤ 4 ∧ Nat.size fr.2.1 ≤ SP ∧ Nat.size fr.2.2.1 ≤ SY + k ∧ Nat.size fr.2.2.2.1 ≤ SO + k ∧
    TOK k fr.2.2.2.2.2

/-- **A state of the pass after `k` steps**: its stacked frames and the frames it gave are frames after `k` steps,
with at most `k + 1` stacked frames, at most `k` frames given and a skip mark of at most `SM` bits. -/
def PSOKG {G St : Type} (TOK : ℕ → St → Prop) (SP SY SO SM k : ℕ) (st : PSiteSt G St) : Prop :=
  (∀ fr ∈ st.1, FrOKG TOK SP SY SO k fr) ∧ (∀ fr, some fr ∈ st.2.2 → FrOKG TOK SP SY SO k fr) ∧
    st.1.length ≤ k + 1 ∧ st.2.2.length ≤ k ∧ Nat.size st.2.1 ≤ SM

variable {G St : Type} {TOK : ℕ → St → Prop} {SP SY SO SM : ℕ}

/-- A frame satisfying the invariant after `k` steps satisfies it after `k + 1` steps when the term invariant is
monotone in the step count. -/
theorem FrOKG.succ (hsucc : ∀ k σ, TOK k σ → TOK (k + 1) σ) {k : ℕ} {fr : WFrame G St}
    (h : FrOKG TOK SP SY SO k fr) : FrOKG TOK SP SY SO (k + 1) fr := by
  obtain ⟨a, b, c, e, f⟩ := h
  exact ⟨a, b, by omega, by omega, hsucc k _ f⟩

/-- **One step of the pass keeps the invariant**, from `k` to `k + 1` steps, at a token of at most `SP` bits, when the
first tokens, the numbers of variables and of word nodes are small, the cuts keep the invariant of the terms and the
invariant passes from `k` to `k + 1` steps. -/
theorem psOK_stepG {tag start nV nW iL : ℕ → ℕ} {tenT crT : ℕ → G → G} {blk : ℕ → Bool} {tk dr : St → ℕ → St}
    (hstart : ∀ x, Nat.size (start x) ≤ SP) (hnV : ∀ x, Nat.size (nV x) ≤ SY) (hnW : ∀ x, Nat.size (nW x) ≤ SO)
    (htk : ∀ k σ n, TOK k σ → TOK (k + 1) (tk σ n)) (hdr : ∀ k σ n, TOK k σ → TOK (k + 1) (dr σ n))
    (hsucc : ∀ k σ, TOK k σ → TOK (k + 1) σ)
    (hSM : SP ≤ SM) {k t : ℕ} (ht : Nat.size t ≤ SP) {st : PSiteSt G St}
    (h : PSOKG TOK SP SY SO SM k st) :
    PSOKG TOK SP SY SO SM (k + 1) (pSitesStepG tag start nV nW iL tenT crT blk tk dr t st) := by
  obtain ⟨K, b, out⟩ := st
  obtain ⟨hK, hout, hl1, hl2, hb⟩ := h
  simp only at hK hout hl1 hl2 hb
  have frU : ∀ (t' p' yv' off' : ℕ) (h' : G) (σ' : St), t' ≤ 4 → Nat.size p' ≤ SP →
      Nat.size yv' ≤ SY + (k + 1) → Nat.size off' ≤ SO + (k + 1) → TOK (k + 1) σ' →
      FrOKG TOK SP SY SO (k + 1) (t', p', yv', off', h', σ') :=
    fun _ _ _ _ _ _ a b c d e => ⟨a, b, c, d, e⟩
  have mk : ∀ (K' : List (WFrame G St)) (b' : ℕ) (out' : List (Option (WFrame G St))),
      (∀ fr ∈ K', FrOKG TOK SP SY SO (k + 1) fr) →
      (∀ fr, some fr ∈ out' → FrOKG TOK SP SY SO (k + 1) fr) → K'.length ≤ k + 1 + 1 →
      out'.length ≤ k + 1 → Nat.size b' ≤ SM → PSOKG TOK SP SY SO SM (k + 1) (K', b', out') :=
    fun _ _ _ a b c d e => ⟨a, b, c, d, e⟩
  have hout' : ∀ fr, some fr ∈ out → FrOKG TOK SP SY SO (k + 1) fr := fun fr hf => (hout fr hf).succ hsucc
  have hnone : ∀ fr, some fr ∈ (none :: out) → FrOKG TOK SP SY SO (k + 1) fr := by
    intro fr hf
    rcases List.mem_cons.mp hf with hf | hf
    · cases hf
    · exact hout' fr hf
  by_cases hsk : b ≤ t
  · have e : pSitesStepG tag start nV nW iL tenT crT blk tk dr t (K, b, out) = (K, b, none :: out) := by
      simp only [pSitesStepG, hsk, ↓reduceIte]
    rw [e]
    exact mk _ _ _ (fun fr hf => (hK fr hf).succ hsucc) hnone (by omega) (by simp only [List.length_cons]; omega) hb
  · rcases K with _ | ⟨⟨k', p, v, off, hh, σ⟩, K⟩
    · have e : pSitesStepG tag start nV nW iL tenT crT blk tk dr t ([], b, out) = ([], b, none :: out) := by
        simp only [pSitesStepG, hsk, ↓reduceIte]
      rw [e]
      exact mk _ _ _ (fun _ hf => absurd hf List.not_mem_nil) hnone (by simp)
        (by simp only [List.length_cons]; omega) hb
    · obtain ⟨-, -, hv, hoff, hσ⟩ := hK _ List.mem_cons_self
      simp only at hv hoff hσ
      have hK' : ∀ fr ∈ K, FrOKG TOK SP SY SO (k + 1) fr :=
        fun fr hf => (hK fr (List.mem_cons_of_mem _ hf)).succ hsucc
      simp only [List.length_cons] at hl1
      have hroot : FrOKG TOK SP SY SO (k + 1) (0, t, v, off, hh, σ) :=
        frU _ _ _ _ _ _ (Nat.zero_le 4) ht (by omega) (by omega) (hsucc k σ hσ)
      have hsome : ∀ fr, some fr ∈ (some (0, t, v, off, hh, σ) :: out) →
          FrOKG TOK SP SY SO (k + 1) fr := by
        intro fr hf
        rcases List.mem_cons.mp hf with hf | hf
        · rw [Option.some.injEq] at hf
          rw [hf]
          exact hroot
        · exact hout' fr hf
      have hpf : Nat.size (start (t - 1) - 1) ≤ SP := (size_sub_one_le _).trans (hstart _)
      have hpg : Nat.size (t - 1) ≤ SP := (size_sub_one_le _).trans ht
      have hv' : Nat.size (v + nV (start (t - 1) - 1)) ≤ SY + (k + 1) := by
        have h1 := natSize_add_le_max v (nV (start (t - 1) - 1))
        have h2 := hnV (start (t - 1) - 1)
        omega
      have hoff' : Nat.size (off + nW (start (t - 1) - 1)) ≤ SO + (k + 1) := by
        have h1 := natSize_add_le_max off (nW (start (t - 1) - 1))
        have h2 := hnW (start (t - 1) - 1)
        omega
      by_cases hC : tag t = 8 ∧ blk t = false
      · have e : pSitesStepG tag start nV nW iL tenT crT blk tk dr t ((k', p, v, off, hh, σ) :: K, b, out) =
            ((0, t - 1, v + nV (start (t - 1) - 1), off + nW (start (t - 1) - 1), crT t hh, σ) ::
              (0, start (t - 1) - 1, v, off, hh, σ) :: K, b, some (0, t, v, off, hh, σ) :: out) := by
          simp only [pSitesStepG, hsk, hC, and_self, ↓reduceIte]
        rw [e]
        refine mk _ _ _ ?_ hsome (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hb
        intro fr hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · exact frU _ _ _ _ _ _ (Nat.zero_le 4) hpg hv' hoff' (hsucc k σ hσ)
        · exact frU _ _ _ _ _ _ (Nat.zero_le 4) hpf (by omega) (by omega) (hsucc k σ hσ)
        · exact hK' fr hf
      · by_cases hT : tag t = 9
        · have e : pSitesStepG tag start nV nW iL tenT crT blk tk dr t ((k', p, v, off, hh, σ) :: K, b, out) =
              ((0, t - 1, v + nV (start (t - 1) - 1), off + nW (start (t - 1) - 1), hh,
                  dr σ (iL (start (t - 1) - 1))) ::
                (0, start (t - 1) - 1, v, off, tenT t hh, tk σ (iL (start (t - 1) - 1))) :: K, b,
                some (0, t, v, off, hh, σ) :: out) := by
            simp only [pSitesStepG, hsk, hC, ↓reduceIte]
            simp only [hT, ↓reduceIte]
          rw [e]
          refine mk _ _ _ ?_ hsome (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            hb
          intro fr hf
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · exact frU _ _ _ _ _ _ (Nat.zero_le 4) hpg hv' hoff' (hdr k σ _ hσ)
          · exact frU _ _ _ _ _ _ (Nat.zero_le 4) hpf (by omega) (by omega) (htk k σ _ hσ)
          · exact hK' fr hf
        · have e : pSitesStepG tag start nV nW iL tenT crT blk tk dr t ((k', p, v, off, hh, σ) :: K, b, out) =
              (K, min (start t) t, some (0, t, v, off, hh, σ) :: out) := by
            simp only [pSitesStepG, hsk, hC, hT, ↓reduceIte]
          rw [e]
          exact mk _ _ _ hK' hsome (by omega) (by simp only [List.length_cons]; omega)
            ((Nat.size_le_size (min_le_left _ _)).trans ((hstart t).trans hSM))

/-- **A state of the pass after `k` steps, with its environment, is small**, when its frames are encoded in at most
`FB` bits. -/
theorem psOK_size_leG {E : Type} (eE : BitEncoding E) (eG : BitEncoding G) (eSt : BitEncoding St) (env : E)
    {k FB : ℕ} {st : PSiteSt G St}
    (hfr : ∀ fr, FrOKG TOK SP SY SO k fr → (wgFrBits eG eSt).size fr ≤ FB) (h : PSOKG TOK SP SY SO SM k st) :
    (prodBitEncoding eE (psBitsG eG eSt)).size (env, st) ≤
      2 * eE.size env + 1 + (2 * (2 * ((k + 1) * (FB + 1) + 1)) + 1 + (2 * SM + 1 + 2 * (k * (FB + 2) + 1))) := by
  obtain ⟨K, b, out⟩ := st
  obtain ⟨hK, hout, hl1, hl2, hb⟩ := h
  simp only at hK hout hl1 hl2 hb
  have hf := listBitEncoding_size_le (wgFrBits eG eSt) K FB fun fr hfr' => hfr fr (hK fr hfr')
  have ho := listBitEncoding_size_le (optionBitEncoding (wgFrBits eG eSt)) out (FB + 1) (by
      intro o hmem
      cases o with
      | none => simp
      | some fr =>
          rw [optionBitEncoding_size_some]
          have := hfr fr (hout fr hmem)
          omega)
  have hf' : K.length * (FB + 1) ≤ (k + 1) * (FB + 1) := Nat.mul_le_mul_right _ hl1
  have ho' : out.length * (FB + 1 + 1) ≤ k * (FB + 2) := Nat.mul_le_mul hl2 (by omega)
  simp only [psBitsG, prodBitEncoding_size, NB, natBitEncoding_size_eq_natSize]
  omega

end CapG

/-! ## The states of the pass at the twists are small -/

section Cap

variable {LW JB Kc B0 SP SY SO SM : ℕ}

end Cap

/-! ## The visit frames of a core as a program, at a state of the frames -/

section ProgramG

variable {E G St : Type} (eE : BitEncoding E) (eG : BitEncoding G) (eSt : BitEncoding St)
  (tagP startP nVP nWP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (blkProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (tenSP crSP : Program (E × (ℕ × G)) G (prodBitEncoding eE (prodBitEncoding NB eG)) eG)
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt) (dfr : WFrame G St)
  (toksP : Program E (List CToken) eE (listBitEncoding ctokenBits))

local notation "II" => E × (WFrame G St × St)
local notation "IX" => prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)

/-- The token of the frame of an island input. -/
def iPosPG : Program II ℕ IX NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))
/-- The variable offset of the frame of an island input. -/
def iYvPG : Program II ℕ IX NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _))))
/-- The offset of the frame of an island input. -/
def iOffPG : Program II ℕ IX NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectFirst _ _).comp (projectSecond _ _)))))
/-- The state of the frame of an island input. -/
def iStPG : Program II G IX eG :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))))))
/-- The output term of an island input. -/
def iSvPG : Program II St IX eSt := (projectSecond _ _).comp (projectSecond _ _)

/-- The program reading the root position of the pass input returns it. -/
@[simp] theorem iPosPG_run (x : II) : (iPosPG eE eG eSt).run x = x.2.1.2.1 := rfl
/-- The program reading the variable offset of the pass input returns it. -/
@[simp] theorem iYvPG_run (x : II) : (iYvPG eE eG eSt).run x = x.2.1.2.2.1 := rfl
/-- The program reading the oracle offset of the pass input returns it. -/
@[simp] theorem iOffPG_run (x : II) : (iOffPG eE eG eSt).run x = x.2.1.2.2.2.1 := rfl
/-- The program reading the state of the pass input returns it. -/
@[simp] theorem iStPG_run (x : II) : (iStPG eE eG eSt).run x = x.2.1.2.2.2.2.1 := rfl
/-- The program reading the output selected word of the pass input returns it. -/
@[simp] theorem iSvPG_run (x : II) : (iSvPG eE eG eSt).run x = x.2.2 := rfl

/-- **The initial state of the pass**: the frame of the root of the core on the stack, at its variable offset and
offset, at the state of the second arm of a composite at the state of the island input (`crSP`), and the output
selected word of the island input; the skip mark after the root; no frames given. -/
def pSitesInitPG : Program II (PSiteSt G St) IX (psBitsG eG eSt) :=
  (singleProgram (pfMkG 0 (iPosPG eE eG eSt) (iYvPG eE eG eSt) (iOffPG eE eG eSt)
      (crSP.comp ((projectFirst _ _).fanout ((iPosPG eE eG eSt).fanout (iStPG eE eG eSt)))) (iSvPG eE eG eSt))).fanout
    ((addP (iPosPG eE eG eSt) (constant _ NB 1)).fanout (constant _ _ []))

/-- The initial state of the pass: the root frame on the stack at the input offsets, the state of the second arm at
the input state and the input selected word, the skip mark after the root, and no frames given. -/
@[simp] theorem pSitesInitPG_run (x : II) :
    (pSitesInitPG eE eG eSt crSP).run x =
      ([(0, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, crSP.run (x.1, (x.2.1.2.1, x.2.1.2.2.2.2.1)), x.2.2)],
        x.2.1.2.1 + 1, []) := by
  simp [pSitesInitPG]

/-- **The tokens of the pass**: the tokens up to the root of the core, from the last down. -/
def pSitesToksPG : Program II (List ℕ) IX (listBitEncoding NB) :=
  (reverseFramedList NB).comp ((framedPrefixRange ctokenBits).comp
    ((addP (iPosPG eE eG eSt) (constant _ NB 1)).fanout (toksP.comp (projectFirst _ _))))

/-- The tokens of the pass are the positions up to the root of the core, capped by the number of tokens, from the last
down. -/
@[simp] theorem pSitesToksPG_run (x : II) :
    (pSitesToksPG eE eG eSt toksP).run x = (List.range (min (x.2.1.2.1 + 1) (toksP.run x.1).length)).reverse := by
  simp [pSitesToksPG, reverseFramedList_run]

/-- **The visit frames of a core as a program, at a state of the frames** (Lemmas 14.36 and 14.37): at an island
input, the pass of the visit frames from the frame of the root of the core, one entry per token up to the root of the
core, within the cap `C (n + 1)^e`. -/
def probeSitesPG [Inhabited E] (C e : ℕ) :
    Program II (List (Option (WFrame G St))) IX (listBitEncoding (optionBitEncoding (wgFrBits eG eSt))) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((pSitesFoldPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr C e).comp
      (((projectFirst _ _).fanout (pSitesInitPG eE eG eSt crSP)).fanout (pSitesToksPG eE eG eSt toksP)))))

variable {n : ℕ} {S : CouponSignature n} {Sel : Type} (tenSt : CExpr S → CExpr S → ℕ → G → G) (crSt : G → G)
  (take drop : ℕ → Sel → Sel) (ws : SymPlGH.Record.Direct.WordProgram) (isLocal isStripP : CExpr S → Bool)
  (c : CExpr S) {enc : Sel → St} {Inv : Sel → Prop}

/-- **The program of the visit frames gives the visit frames of the core, at a state of the frames**
(Lemmas 14.36 and 14.37): on an environment whose programs give the data of the pass at the subterms
of `c` (`SitesLayout`) and cut the
encoded terms, at the island input of a core (its frame with its root token, variable offset, offset and state, and its
output selected word `sv`), when the states of the fold fit the cap, nothing at the tokens before the core, then the
visit frames of the core read at the state `crSP` of the state of the input and `sv`, encoded. -/
theorem probeSitesPG_run [Inhabited E] (C e : ℕ) (env : E)
    (lay : SitesLayout (fun p => tagP.run (env, p)) (fun p => startP.run (env, p)) (fun p => nVP.run (env, p))
      (fun p => nWP.run (env, p)) (fun p => iLP.run (env, p)) (fun p h => tenSP.run (env, (p, h)))
      (fun p h => crSP.run (env, (p, h))) (fun p => blkProgram.run (env, p)) tenSt crSt ws isLocal isStripP c)
    (tk_enc : ∀ σ n, Inv σ → tkP.run (env, (enc σ, n)) = enc (take n σ))
    (dr_enc : ∀ σ n, Inv σ → drP.run (env, (enc σ, n)) = enc (drop n σ))
    (inv_take : ∀ n σ, Inv σ → Inv (take n σ)) (inv_drop : ∀ n σ, Inv σ → Inv (drop n σ))
    {J : CExpr S} {qJ vJ : ℕ} (hJ : SubAt c 0 0 J qJ vJ) (tg oJ : ℕ) (st₀ : G) (σ₀ : St) (sv : Sel) (hsv : Inv sv)
    (hlt : rootAt qJ J + 1 ≤ (toksP.run env).length)
    (hcap : ∀ k, k ≤ rootAt qJ J + 1 → (prodBitEncoding eE (psBitsG eG eSt)).size
      (env, (((List.range (rootAt qJ J + 1)).reverse).take k).foldl
        (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st)
        ([(0, rootAt qJ J, vJ, oJ, crSP.run (env, (rootAt qJ J, st₀)), enc sv)], rootAt qJ J + 1, [])) ≤
      C * ((prodBitEncoding (prodBitEncoding eE (psBitsG eG eSt)) (listBitEncoding NB)).size
        ((env, ([(0, rootAt qJ J, vJ, oJ, crSP.run (env, (rootAt qJ J, st₀)), enc sv)], rootAt qJ J + 1, [])),
          (List.range (rootAt qJ J + 1)).reverse) + 1) ^ e) :
    (probeSitesPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr toksP C e).run
        (env, ((tg, rootAt qJ J, vJ, oJ, st₀, σ₀), enc sv)) =
      List.replicate qJ none ++ (probeSitesOfG tenSt crSt take drop ws isLocal isStripP J qJ vJ oJ
        (crSP.run (env, (rootAt qJ J, st₀))) sv).map (Option.map (frEnc enc)) := by
  set init : PSiteSt G St :=
    ([(0, rootAt qJ J, vJ, oJ, crSP.run (env, (rootAt qJ J, st₀)), enc sv)], rootAt qJ J + 1, []) with hinit
  set ts : List ℕ := (List.range (rootAt qJ J + 1)).reverse with hts
  have hrun : (probeSitesPG eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP dfr toksP C e).run
      (env, ((tg, rootAt qJ J, vJ, oJ, st₀, σ₀), enc sv)) =
      (ts.foldl (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) init).2.2 := by
    unfold probeSitesPG
    rw [Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.fanout_run,
      Program.fanout_run, pSitesInitPG_run, pSitesToksPG_run]
    simp only [projectFirst_run, projectSecond_run]
    rw [Nat.min_eq_left hlt, ← hinit, ← hts, pSitesFoldPG_run eE eG eSt tagP startP nVP nWP iLP blkProgram tenSP crSP tkP
      drP dfr C e env init ts (by simpa [hts] using hcap)]
  rw [hrun, hts, List.foldl_reverse, List.range_eq_range']
  obtain ⟨b', hb'⟩ := foldr_pSitesStepG_core (fun p => tagP.run (env, p)) (fun p => startP.run (env, p))
    (fun p => nVP.run (env, p)) (fun p => nWP.run (env, p)) (fun p => iLP.run (env, p))
    (fun p h => tenSP.run (env, (p, h))) (fun p h => crSP.run (env, (p, h))) (fun p => blkProgram.run (env, p))
    (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) tenSt crSt take drop ws isLocal isStripP c
    lay tk_enc dr_enc inv_take inv_drop hJ 0 (rootAt qJ J) oJ (crSP.run (env, (rootAt qJ J, st₀))) sv hsv
  have e : (List.range' 0 (rootAt qJ J + 1)).foldr
      (fun t st => pSitesStepEG tagP startP nVP nWP iLP blkProgram tenSP crSP tkP drP env t st) init =
      ([], b', List.replicate qJ none ++ (probeSitesOfG tenSt crSt take drop ws isLocal isStripP J qJ vJ oJ
        (crSP.run (env, (rootAt qJ J, st₀))) sv).map (Option.map (frEnc enc))) := hb'
  rw [e]

end ProgramG

/-! ## The visit frames of a core as a program, at the twists -/

section Program

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)

local notation "II" => WEnv T Gl d × (WFr R × List (Tok R))
local notation "IX" => prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (wfrBits R) (termBits R))

/-- The tokens of the environment of an island input. -/
def iToksProgram : Program II (List CToken) IX (listBitEncoding ctokenBits) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))

/-- The program reading the tokens of the pass input at the twists returns them. -/
@[simp] theorem iToksProgram_run (x : II) : (iToksProgram T LB Gl d).run x = x.1.1.1.1 := rfl

end Program

/-! ## The program of the visit frames gives the visit frames -/

section Run

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {code : R.Perms ↪ Fin d}
  {y : List (Fin d)} {c : CExpr R.signature} {P : DecoProgram} {D : DecoReading R} {lens : List ℕ}
  {vals : List R.Perms} {Ks : ℕ} {env : WEnv T Gl d}
  {blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB}

end Run

end SymPlGH.Evaluation.Odd.Record.EvenProg
