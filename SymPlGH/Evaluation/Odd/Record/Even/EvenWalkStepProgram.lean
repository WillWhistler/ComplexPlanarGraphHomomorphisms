module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdPass
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One step of the walk as a program

See Section 14. The step of the walk over the postfix tokens (`wStep`) is a program on the
environment of the walk and its stack of frames and results (`walkStepP`): the kind of the top frame selects the
transition, the data at a token (tag, records, island and occurrence tests) and the blocks are read by programs on the
environment, and the terms are cut, moved and concatenated on their tokens. On every input it is the step of the walk
for the functions computed by these programs (`walkStepP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Encodings

variable (R) in
/-- A frame of the walk on tokens. -/
abbrev WFr := ℕ × ℕ × ℕ × ℕ × R.Perms × List (Tok R)

variable (R) in
/-- The encoding of a frame. -/
abbrev wfrBits : BitEncoding (WFr R) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding permsBits
    (termBits R)))))

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- A result of the walk on tokens. -/
abbrev WRs := (Fin M.blocks → T.Entry) × List (Tok R) × ℕ

/-- The encoding of a result. -/
abbrev wrsBits : BitEncoding (WRs (R := R) T) := prodBitEncoding (colBits T LB) (prodBitEncoding (termBits R) NB)

/-- The stacks of the walk. -/
abbrev WSt := List (WFr R) × List (WRs (R := R) T)

/-- The encoding of the stacks. -/
abbrev wstBits : BitEncoding (WSt (R := R) T) :=
  prodBitEncoding (listBitEncoding (wfrBits R)) (listBitEncoding (wrsBits (R := R) T LB))

end Encodings

section Step

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) {E : Type} (eE : BitEncoding E)

/-- The input of a transition: the top frame, the environment and the stacks. -/
abbrev WIn := WFr R × (E × WSt (R := R) T)

/-- The encoding of the input of a transition. -/
abbrev winBits : BitEncoding (WIn (R := R) T (E := E)) :=
  prodBitEncoding (wfrBits R) (prodBitEncoding eE (wstBits (R := R) T LB))

/-- The column of a composite: the composite step of a column with the column of the second arm. -/
def compColProgram : Program ((Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) (Fin M.blocks → T.Entry)
    (prodBitEncoding (colBits T LB) (colBits T LB)) (colBits T LB) :=
  colTableProgram T LB fun c => (compEP T LB).comp
    (((finitePiGet (fun _ => eBits T LB) c).comp (projectFirst (colBits T LB) (colBits T LB))).fanout
      (projectSecond (colBits T LB) (colBits T LB)))

/-- The program of the composed column returns `compCol`. -/
@[simp] theorem compColProgram_run (x y : Fin M.blocks → T.Entry) : (compColProgram T LB).run (x, y) = compCol T x y := by
  funext c
  simp [compColProgram, compCol]

variable (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (topP : Program (E × ℕ) R.Perms (prodBitEncoding eE NB) permsBits)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (leafRP leafOP : Program (E × WFr R) (WRs (R := R) T) (prodBitEncoding eE (wfrBits R)) (wrsBits (R := R) T LB))
  (islandColP : Program (E × (WFr R × List (Tok R))) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wfrBits R) (termBits R))) (colBits T LB))
  (tkP drP : Program (E × (List (Tok R) × ℕ)) (List (Tok R)) (prodBitEncoding eE (prodBitEncoding (termBits R) NB))
    (termBits R))

/-! ### The fields of a transition input -/

section Fields

local notation "X" => winBits (R := R) T LB eE

/-- The top frame. -/
def wFr : Program (WIn (R := R) T (E := E)) (WFr R) X (wfrBits R) := projectFirst _ _
/-- The kind of the top frame. -/
def wT : Program (WIn (R := R) T (E := E)) ℕ X NB := (projectFirst _ _).comp (wFr T LB eE)
/-- The token of the top frame. -/
def wP : Program (WIn (R := R) T (E := E)) ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (wFr T LB eE))
/-- The variable offset of the top frame. -/
def wYv : Program (WIn (R := R) T (E := E)) ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (wFr T LB eE)))
/-- The turn offset of the top frame. -/
def wOff : Program (WIn (R := R) T (E := E)) ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (wFr T LB eE))))
/-- The twist of the top frame. -/
def wH : Program (WIn (R := R) T (E := E)) R.Perms X permsBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (wFr T LB eE)))))
/-- The term of the top frame. -/
def wSig : Program (WIn (R := R) T (E := E)) (List (Tok R)) X (termBits R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (wFr T LB eE)))))
/-- The environment. -/
def wEnv : Program (WIn (R := R) T (E := E)) E X eE := (projectFirst _ _).comp (projectSecond _ _)
/-- The frames below the top frame. -/
def wK : Program (WIn (R := R) T (E := E)) (List (WFr R)) X (listBitEncoding (wfrBits R)) :=
  (dropFirstFramedList (wfrBits R)).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The results. -/
def wRs : Program (WIn (R := R) T (E := E)) (List (WRs (R := R) T)) X (listBitEncoding (wrsBits (R := R) T LB)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The program of the top frame returns it. -/
@[simp] theorem wFr_run (x : WIn (R := R) T (E := E)) : (wFr T LB eE).run x = x.1 := rfl
/-- The program of the kind of the top frame returns it. -/
@[simp] theorem wT_run (x : WIn (R := R) T (E := E)) : (wT T LB eE).run x = x.1.1 := rfl
/-- The program of the token of the top frame returns it. -/
@[simp] theorem wProgram_run (x : WIn (R := R) T (E := E)) : (wP T LB eE).run x = x.1.2.1 := rfl
/-- The program of the variable offset of the top frame returns it. -/
@[simp] theorem wYv_run (x : WIn (R := R) T (E := E)) : (wYv T LB eE).run x = x.1.2.2.1 := rfl
/-- The program of the oracle offset of the top frame returns it. -/
@[simp] theorem wOff_run (x : WIn (R := R) T (E := E)) : (wOff T LB eE).run x = x.1.2.2.2.1 := rfl
/-- The program of the twist of the top frame returns it. -/
@[simp] theorem wH_run (x : WIn (R := R) T (E := E)) : (wH T LB eE).run x = x.1.2.2.2.2.1 := rfl
/-- The program of the selected word of the top frame returns it. -/
@[simp] theorem wSig_run (x : WIn (R := R) T (E := E)) : (wSig T LB eE).run x = x.1.2.2.2.2.2 := rfl
/-- The program of the environment returns it. -/
@[simp] theorem wEnv_run (x : WIn (R := R) T (E := E)) : (wEnv T LB eE).run x = x.2.1 := rfl
/-- The program of the frames below the top returns the stack without its first frame. -/
@[simp] theorem wK_run (x : WIn (R := R) T (E := E)) : (wK T LB eE).run x = x.2.2.1.drop 1 := by
  simp [wK]
/-- The program of the results returns them. -/
@[simp] theorem wRs_run (x : WIn (R := R) T (E := E)) : (wRs T LB eE).run x = x.2.2.2 := rfl

end Fields

/-! ### The transitions -/

section Branches

local notation "X" => winBits (R := R) T LB eE
local notation "WI" => WIn (R := R) T (E := E)

/-- The output of a transition: the environment, the new frames and the new results. -/
def wOut (fs : Program WI (List (WFr R)) X (listBitEncoding (wfrBits R)))
    (rs : Program WI (List (WRs (R := R) T)) X (listBitEncoding (wrsBits (R := R) T LB))) :
    Program WI (E × WSt (R := R) T) X (prodBitEncoding eE (wstBits (R := R) T LB)) :=
  (wEnv T LB eE).fanout (fs.fanout rs)

/-- A program of the environment at a position. -/
def wAt {O : Type} {eO : BitEncoding O} (f : Program (E × ℕ) O (prodBitEncoding eE NB) eO)
    (q : Program WI ℕ X NB) : Program WI O X eO :=
  f.comp ((wEnv T LB eE).fanout q)

/-- A frame. -/
def wMk (t : ℕ) (p yv off : Program WI ℕ X NB) (h : Program WI R.Perms X permsBits)
    (σ : Program WI (List (Tok R)) X (termBits R)) : Program WI (WFr R) X (wfrBits R) :=
  (constant X NB t).fanout (p.fanout (yv.fanout (off.fanout (h.fanout σ))))

/-- The token before the root of the top frame (the root of its second arm). -/
def wPg : Program WI ℕ X NB := subP (wP T LB eE) (constant _ NB 1)

/-- The root of the first arm of the top frame. -/
def wPf : Program WI ℕ X NB := subP (wAt T LB eE startP (wPg T LB eE)) (constant _ NB 1)

/-- The result on top. -/
def wR0 : Program WI (WRs (R := R) T) X (wrsBits (R := R) T LB) :=
  getDP (constant _ NB 0) (wRs T LB eE) (noneCol T, [], 0)

/-- The result below the top. -/
def wR1 : Program WI (WRs (R := R) T) X (wrsBits (R := R) T LB) :=
  getDP (constant _ NB 1) (wRs T LB eE) (noneCol T, [], 0)

/-- The number of results. -/
def wLen : Program WI ℕ X NB := (lengthFramedList _).comp (wRs T LB eE)

/-- The results below the top. -/
def wRs1 : Program WI (List (WRs (R := R) T)) X (listBitEncoding (wrsBits (R := R) T LB)) :=
  (dropFirstFramedList _).comp (wRs T LB eE)

/-- The results below the two on top. -/
def wRs2 : Program WI (List (WRs (R := R) T)) X (listBitEncoding (wrsBits (R := R) T LB)) :=
  (dropPrefixFramedList _ 2).comp (wRs T LB eE)

/-- The column of a result. -/
def wCol (r : Program WI (WRs (R := R) T) X (wrsBits (R := R) T LB)) :
    Program WI (Fin M.blocks → T.Entry) X (colBits T LB) := (projectFirst _ _).comp r

/-- The output of a result. -/
def wOutT (r : Program WI (WRs (R := R) T) X (wrsBits (R := R) T LB)) : Program WI (List (Tok R)) X (termBits R) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp r)

/-- The number of word nodes of a result. -/
def wTurns (r : Program WI (WRs (R := R) T) X (wrsBits (R := R) T LB)) : Program WI ℕ X NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp r)

/-- A moved term. -/
def wMv (h : Program WI R.Perms X permsBits) (σ : Program WI (List (Tok R)) X (termBits R)) :
    Program WI (List (Tok R)) X (termBits R) :=
  (termMoveProgram (R := R)).comp (h.fanout σ)

/-- A prefix of a term. -/
def wTk (σ : Program WI (List (Tok R)) X (termBits R)) (n : Program WI ℕ X NB) :
    Program WI (List (Tok R)) X (termBits R) :=
  tkP.comp ((wEnv T LB eE).fanout (σ.fanout n))

/-- A suffix of a term. -/
def wDr (σ : Program WI (List (Tok R)) X (termBits R)) (n : Program WI ℕ X NB) :
    Program WI (List (Tok R)) X (termBits R) :=
  drP.comp ((wEnv T LB eE).fanout (σ.fanout n))

/-- The concatenation of two terms. -/
def wCt (a b : Program WI (List (Tok R)) X (termBits R)) : Program WI (List (Tok R)) X (termBits R) :=
  appP (appP a b) (singleProgram (constant _ _ catTok))

/-- **The transitions by kind of frame.** -/
def wDispatch : Program WI (E × WSt (R := R) T) X (prodBitEncoding eE (wstBits (R := R) T LB)) :=
  let P := wP T LB eE
  let Yv := wYv T LB eE
  let Off := wOff T LB eE
  let H := wH T LB eE
  let Sig := wSig T LB eE
  let K := wK T LB eE
  let Rs := wRs T LB eE
  let Pg := wPg T LB eE
  let Pf := wPf T LB eE startP
  let tag := wAt T LB eE tagP P
  let one : Program WI R.Perms X permsBits := constant _ _ 1
  let r0 := wR0 T LB eE
  let r1 := wR1 T LB eE
  let len := wLen T LB eE
  let nVf := wAt T LB eE nVP Pf
  let iLf := wAt T LB eE iLP Pf
  let topg := wAt T LB eE topP Pg
  let has (k : ℕ) : Program WI Bool X BB := leP (constant _ NB k) len
  let visit :=
    let A := wOut T LB eE (consP (wMk T LB eE 5 P Yv Off one (wMv T LB eE H Sig))
      (consP (wMk T LB eE 10 P Yv Off H Sig) K)) Rs
    let B := wOut T LB eE (consP (wMk T LB eE 0 Pf Yv Off H Sig) (consP (wMk T LB eE 1 P Yv Off H Sig) K)) Rs
    let C := wOut T LB eE (consP (wMk T LB eE 0 Pf Yv Off (permMulProgram.comp (topg.fanout H))
      (wTk T LB eE tkP Sig iLf)) (consP (wMk T LB eE 3 P Yv Off H Sig) K)) Rs
    let D := wOut T LB eE K (consP (leafRP.comp ((wEnv T LB eE).fanout (wMk T LB eE 0 P Yv Off H Sig))) Rs)
    ifProgram (isNatProgram tag 8) (ifProgram (wAt T LB eE islP P) A (ifProgram (wAt T LB eE occP P) D B)) (ifProgram (isNatProgram tag 9) C D)
  let compMid := ifProgram (has 1)
    (wOut T LB eE (consP (wMk T LB eE 0 Pg (addP Yv nVf) (addP Off (wTurns T LB eE r0)) one (wOutT T LB eE r0))
      (consP (wMk T LB eE 2 P Yv Off H Sig) K)) Rs) (wOut T LB eE K Rs)
  let compEnd := ifProgram (has 2)
    (wOut T LB eE K (consP ((compColProgram T LB).comp ((wCol T LB eE r1).fanout (wCol T LB eE r0)) |>.fanout
      ((wOutT T LB eE r0).fanout (addP (wTurns T LB eE r1) (wTurns T LB eE r0)))) (wRs2 T LB eE)))
    (wOut T LB eE K Rs)
  let tensMid := ifProgram (has 1)
    (wOut T LB eE (consP (wMk T LB eE 0 Pg (addP Yv nVf) (addP Off (wTurns T LB eE r0)) H
      (wDr T LB eE drP Sig iLf)) (consP (wMk T LB eE 4 P Yv Off H Sig) K)) Rs) (wOut T LB eE K Rs)
  let tensEnd := ifProgram (has 2)
    (wOut T LB eE K (consP ((tensColProgram T LB).comp ((wCol T LB eE r1).fanout (wCol T LB eE r0)) |>.fanout
      ((wCt T LB eE (wOutT T LB eE r1) (wOutT T LB eE r0)).fanout
        (addP (wTurns T LB eE r1) (wTurns T LB eE r0)))) (wRs2 T LB eE)))
    (wOut T LB eE K Rs)
  let visitO := ifProgram (isNatProgram tag 8)
    (wOut T LB eE (consP (wMk T LB eE 5 Pf Yv Off H Sig) (consP (wMk T LB eE 6 P Yv Off H Sig) K)) Rs)
    (ifProgram (isNatProgram tag 9)
      (wOut T LB eE (consP (wMk T LB eE 5 Pf Yv Off H (wMv T LB eE topg (wTk T LB eE tkP Sig iLf)))
        (consP (wMk T LB eE 8 P Yv Off H Sig) K)) Rs)
      (wOut T LB eE K (consP (leafOP.comp ((wEnv T LB eE).fanout (wMk T LB eE 5 P Yv Off one Sig))) Rs)))
  let compMidO := ifProgram (has 1)
    (wOut T LB eE (consP (wMk T LB eE 5 Pg (addP Yv nVf) (addP Off (wTurns T LB eE r0)) H (wOutT T LB eE r0))
      (consP (wMk T LB eE 7 P Yv Off H Sig) K)) Rs) (wOut T LB eE K Rs)
  let compEndO := ifProgram (has 2)
    (wOut T LB eE K (consP ((constant _ (colBits T LB) (noneCol T)).fanout
      ((wOutT T LB eE r0).fanout (addP (wTurns T LB eE r1) (wTurns T LB eE r0)))) (wRs2 T LB eE)))
    (wOut T LB eE K Rs)
  let tensMidO := ifProgram (has 1)
    (wOut T LB eE (consP (wMk T LB eE 5 Pg (addP Yv nVf) (addP Off (wTurns T LB eE r0)) H
      (wDr T LB eE drP Sig iLf)) (consP (wMk T LB eE 9 P Yv Off H Sig) K)) Rs) (wOut T LB eE K Rs)
  let tensEndO := ifProgram (has 2)
    (wOut T LB eE K (consP ((constant _ (colBits T LB) (noneCol T)).fanout
      ((wCt T LB eE (wOutT T LB eE r1) (wOutT T LB eE r0)).fanout
        (addP (wTurns T LB eE r1) (wTurns T LB eE r0)))) (wRs2 T LB eE)))
    (wOut T LB eE K Rs)
  let islandEnd := ifProgram (has 1)
    (wOut T LB eE K (consP ((islandColP.comp ((wEnv T LB eE).fanout ((wMk T LB eE 10 P Yv Off H Sig).fanout
      (wOutT T LB eE r0)))).fanout ((wOutT T LB eE r0).fanout (wTurns T LB eE r0))) (wRs1 T LB eE)))
    (wOut T LB eE K Rs)
  let t := wT T LB eE
  ifProgram (isNatProgram t 0) visit (ifProgram (isNatProgram t 1) compMid (ifProgram (isNatProgram t 2) compEnd (ifProgram (isNatProgram t 3) tensMid
    (ifProgram (isNatProgram t 4) tensEnd (ifProgram (isNatProgram t 5) visitO (ifProgram (isNatProgram t 6) compMidO (ifProgram (isNatProgram t 7) compEndO
      (ifProgram (isNatProgram t 8) tensMidO (ifProgram (isNatProgram t 9) tensEndO islandEnd)))))))))

/-- **One step of the walk as a program**: the transition of the top frame, nothing on an empty stack. -/
def walkStepP : Program (E × WSt (R := R) T) (E × WSt (R := R) T) (prodBitEncoding eE (wstBits (R := R) T LB))
    (prodBitEncoding eE (wstBits (R := R) T LB)) :=
  optCaseE ((selectOptionalFramedList (wfrBits R)).comp ((constant _ NB 0).fanout
      ((projectFirst _ _).comp (projectSecond eE (wstBits (R := R) T LB)))))
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP)
    (Program.identity _)

end Branches

/-! ### The transitions are the steps of the walk -/

section Run

/-- **The step of the walk for the functions computed by the programs** at an environment. -/
def wStepE (env : E) : WSt (R := R) T → WSt (R := R) T :=
  wStep (fun p => tagP.run (env, p)) (fun p => startP.run (env, p))
    (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => topP.run (env, p)) (fun p => islP.run (env, p))
    (fun p => occP.run (env, p)) (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
    (fun p yv off σ => leafOP.run (env, (5, p, yv, off, 1, σ)))
    (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
    (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun h σ => σ.map (moveTok h))
    (fun a b => a ++ b ++ [catTok]) (compCol T) (tensCol T) (noneCol T)

/-- At a visit frame (kind `0`), the dispatch program runs one step of the walk. -/
theorem wDispatch_visit (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((0, p, yv, off, h, σ), (env, ((0, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((0, p, yv, off, h, σ) :: K, Rs)) := by
  simp only [wStepE, wDispatch, ifProgram_run, isNatProgram_run, wT_run, decide_true, ↓reduceIte, wOut, wAt, wMk, wPg, wPf, wMv,
    wTk, Program.fanout_run, Program.comp_run, constant_run, consP_run, wProgram_run, wYv_run, wOff_run, wH_run, wSig_run,
    wEnv_run, wK_run, wRs_run, subP_run, permMulProgram_run, termMoveProgram_run, List.drop_one, List.tail_cons, wStep, wStepG]
  by_cases h8 : tagP.run (env, p) = 8
  · by_cases hi : islP.run (env, p) = true
    · simp [h8, hi]
    · by_cases ho : occP.run (env, p) = true
      · simp [h8, hi, ho]
      · simp [h8, hi, ho]
  · by_cases h9 : tagP.run (env, p) = 9
    · simp [h9]
    · simp [h8, h9]

/-- At a frame of kind `1` (between the arms of a composite), the dispatch program runs one step of the walk. -/
theorem wDispatch_compMid (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((1, p, yv, off, h, σ), (env, ((1, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((1, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `2` (after both arms of a composite), the dispatch program runs one step of the walk. -/
theorem wDispatch_compEnd (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((2, p, yv, off, h, σ), (env, ((2, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((2, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `3` (between the arms of a tensor product), the dispatch program runs one step of the walk. -/
theorem wDispatch_tensMid (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((3, p, yv, off, h, σ), (env, ((3, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((3, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `4` (after both arms of a tensor product), the dispatch program runs one step of the walk. -/
theorem wDispatch_tensEnd (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((4, p, yv, off, h, σ), (env, ((4, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((4, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `6` (between the arms of a composite in an island), the dispatch program runs one step of the
walk. -/
theorem wDispatch_compMidO (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((6, p, yv, off, h, σ), (env, ((6, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((6, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `7` (after both arms of a composite in an island), the dispatch program runs one step of the
walk. -/
theorem wDispatch_compEndO (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((7, p, yv, off, h, σ), (env, ((7, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((7, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `8` (between the arms of a tensor product in an island), the dispatch program runs one step of
the walk. -/
theorem wDispatch_tensMidO (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((8, p, yv, off, h, σ), (env, ((8, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((8, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a frame of kind `9` (after both arms of a tensor product in an island), the dispatch program runs one step of
the walk. -/
theorem wDispatch_tensEndO (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((9, p, yv, off, h, σ), (env, ((9, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((9, p, yv, off, h, σ) :: K, Rs)) := by
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG]

/-- At a visit frame of kind `5` (in an island), the dispatch program runs one step of the walk. -/
theorem wDispatch_visitO (env : E) (p yv off : ℕ) (h : R.Perms) (σ : List (Tok R)) (K : List (WFr R))
    (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((5, p, yv, off, h, σ), (env, ((5, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((5, p, yv, off, h, σ) :: K, Rs)) := by
  by_cases h8 : tagP.run (env, p) = 8
  · simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG, h8]
  · by_cases h9 : tagP.run (env, p) = 9
    · simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG, h9]
    · simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG, h8, h9]

/-- At a frame of kind at least `10` (the end of an island), the dispatch program runs one step of the walk. -/
theorem wDispatch_islandEnd (env : E) (t p yv off : ℕ) (ht : 10 ≤ t) (h : R.Perms) (σ : List (Tok R))
    (K : List (WFr R)) (Rs : List (WRs (R := R) T)) :
    (wDispatch T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run
        ((t, p, yv, off, h, σ), (env, ((t, p, yv, off, h, σ) :: K, Rs))) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env
        ((t, p, yv, off, h, σ) :: K, Rs)) := by
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h2 : t ≠ 2 := by omega
  have h3 : t ≠ 3 := by omega
  have h4 : t ≠ 4 := by omega
  have h5 : t ≠ 5 := by omega
  have h6 : t ≠ 6 := by omega
  have h7 : t ≠ 7 := by omega
  have h8 : t ≠ 8 := by omega
  have h9 : t ≠ 9 := by omega
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, Rs'⟩ <;>
    simp [wStepE, wDispatch, wOut, wAt, wMk, wPg, wPf, wR0, wR1, wLen, wRs1, wRs2, wCol, wOutT, wTurns, wMv, wTk, wDr,
        wCt, wStep, wStepG, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- **The step program is the step of the walk** for the functions computed by its programs, on every input. -/
theorem walkStepP_run (env : E) (st : WSt (R := R) T) :
    (walkStepP T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run (env, st) =
      (env, wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env st) := by
  obtain ⟨frames, Rs⟩ := st
  rcases frames with _ | ⟨⟨t, p, yv, off, h, σ⟩, K⟩
  · rw [walkStepP, optCaseE_run]
    simp [wStepE, wStep, wStepG]
  · rw [walkStepP, optCaseE_run]
    simp only [Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run,
      selectOptionalFramedList_run, List.getElem?_cons_zero]
    obtain ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht :
        t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t := by omega
    · subst ht; exact wDispatch_visit T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_compMid T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_compEnd T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_tensMid T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_tensEnd T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_visitO T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_compMidO T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_compEndO T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_tensMidO T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · subst ht; exact wDispatch_tensEndO T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env p yv off h σ K Rs
    · exact wDispatch_islandEnd T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP
        env t p yv off ht h σ K Rs

end Run

end Step

end SymPlGH.Evaluation.Odd.Record.EvenProg
