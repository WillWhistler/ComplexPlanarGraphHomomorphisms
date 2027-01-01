module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftOps

/-!
# One step of the walk at a state of the frames as a program

See Section 14. The step of the walk at a state of the frames (`wStepG`) is a program on the
environment of the walk and its stack of frames and results (`walkStepPG`), as `walkStepP` is for the walk at the
twists: the kind of the top frame selects the transition; the data at a token (tag, records, island and occurrence
tests) and the blocks are read by programs on the environment; the states of the arms and the moves of their inputs
are programs on the environment, the token and the state; the terms are cut and concatenated by programs; the columns
are of any kind, with programs of their composite and tensor steps and an empty column. On every input it is the step
of the walk for the functions computed by these programs (`walkStepPG_run`). At the lifts of the letters the operations
are the programs of `EvenWalkLiftOps`, and with the columns of entries the program is the step of the walk at the lifts
(`walkStepPL`, `walkStepPL_run`).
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

variable {G St : Type} (eG : BitEncoding G) (eSt : BitEncoding St)

/-- The encoding of a frame at a state. -/
abbrev wgFrBits : BitEncoding (WFrame G St) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding eG eSt))))

variable {Col : Type} (eC : BitEncoding Col)

/-- The encoding of a result with columns of any kind. -/
abbrev wgRsBitsC : BitEncoding (WRes Col St) := prodBitEncoding eC (prodBitEncoding eSt NB)

variable (G St Col) in
/-- The stacks of the walk at a state of the frames, with columns of any kind. -/
abbrev WgStC := List (WFrame G St) × List (WRes Col St)

/-- The encoding of the stacks with columns of any kind. -/
abbrev wgStBitsC : BitEncoding (WgStC G St Col) :=
  prodBitEncoding (listBitEncoding (wgFrBits eG eSt)) (listBitEncoding (wgRsBitsC eSt eC))

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The encoding of a result. -/
abbrev wgRsBits : BitEncoding (WRes (Fin M.blocks → T.Entry) St) :=
  prodBitEncoding (colBits T LB) (prodBitEncoding eSt NB)

variable (G St) in
/-- The stacks of the walk at a state of the frames. -/
abbrev WgSt := List (WFrame G St) × List (WRes (Fin M.blocks → T.Entry) St)

/-- The encoding of the stacks. -/
abbrev wgStBits : BitEncoding (WgSt G St T) :=
  prodBitEncoding (listBitEncoding (wgFrBits eG eSt)) (listBitEncoding (wgRsBits eSt T LB))

end Encodings

section Step

variable {G St : Type} (eG : BitEncoding G) (eSt : BitEncoding St) {Col : Type} (eC : BitEncoding Col)
  {E : Type} (eE : BitEncoding E)

variable (G St Col) in
/-- The input of a transition: the top frame, the environment and the stacks. -/
abbrev WgIn := WFrame G St × (E × WgStC G St Col)

/-- The encoding of the input of a transition. -/
abbrev wgInBits : BitEncoding (WgIn G St Col (E := E)) :=
  prodBitEncoding (wgFrBits eG eSt) (prodBitEncoding eE (wgStBitsC eG eSt eC))

variable (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (tenLP compRP tenOP : Program (E × (ℕ × G)) G (prodBitEncoding eE (prodBitEncoding NB eG)) eG)
  (mvIP mvOP : Program (E × (ℕ × (G × St))) St (prodBitEncoding eE (prodBitEncoding NB (prodBitEncoding eG eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame G St) (WRes Col St)
    (prodBitEncoding eE (wgFrBits eG eSt)) (wgRsBitsC eSt eC))
  (islandColP : Program (E × (WFrame G St × St)) Col
    (prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)) eC)
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt)
  (compCP tensCP : Program (Col × Col) Col (prodBitEncoding eC eC) eC) (noneC : Col)

/-! ### The fields of a transition input -/

section Fields

local notation "X" => wgInBits eG eSt eC eE
local notation "WI" => WgIn G St Col (E := E)

/-- The top frame. -/
def wgFr : Program WI (WFrame G St) X (wgFrBits eG eSt) := projectFirst _ _
/-- The kind of the top frame. -/
def wgT : Program WI ℕ X NB := (projectFirst _ _).comp (wgFr eG eSt eC eE)
/-- The token of the top frame. -/
def wgProgram : Program WI ℕ X NB := (projectFirst _ _).comp ((projectSecond _ _).comp (wgFr eG eSt eC eE))
/-- The variable offset of the top frame. -/
def wgYv : Program WI ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (wgFr eG eSt eC eE)))
/-- The turn offset of the top frame. -/
def wgOff : Program WI ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (wgFr eG eSt eC eE))))
/-- The state of the top frame. -/
def wgH : Program WI G X eG :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (wgFr eG eSt eC eE)))))
/-- The term of the top frame. -/
def wgSig : Program WI St X eSt :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (wgFr eG eSt eC eE)))))
/-- The environment. -/
def wgEnv : Program WI E X eE := (projectFirst _ _).comp (projectSecond _ _)
/-- The frames below the top frame. -/
def wgK : Program WI (List (WFrame G St)) X (listBitEncoding (wgFrBits eG eSt)) :=
  (dropFirstFramedList (wgFrBits eG eSt)).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The results. -/
def wgRs : Program WI (List (WRes (Col) St)) X (listBitEncoding (wgRsBitsC eSt eC)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The program of the top frame returns it. -/
@[simp] theorem wgFr_run (x : WI) : (wgFr eG eSt eC eE).run x = x.1 := rfl
/-- The program of the kind of the top frame returns it. -/
@[simp] theorem wgT_run (x : WI) : (wgT eG eSt eC eE).run x = x.1.1 := rfl
/-- The program of the token of the top frame returns it. -/
@[simp] theorem wgProgram_run (x : WI) : (wgProgram eG eSt eC eE).run x = x.1.2.1 := rfl
/-- The program of the variable offset of the top frame returns it. -/
@[simp] theorem wgYv_run (x : WI) : (wgYv eG eSt eC eE).run x = x.1.2.2.1 := rfl
/-- The program of the oracle offset of the top frame returns it. -/
@[simp] theorem wgOff_run (x : WI) : (wgOff eG eSt eC eE).run x = x.1.2.2.2.1 := rfl
/-- The program of the state of the top frame returns it. -/
@[simp] theorem wgH_run (x : WI) : (wgH eG eSt eC eE).run x = x.1.2.2.2.2.1 := rfl
/-- The program of the selected word of the top frame returns it. -/
@[simp] theorem wgSig_run (x : WI) : (wgSig eG eSt eC eE).run x = x.1.2.2.2.2.2 := rfl
/-- The program of the environment returns it. -/
@[simp] theorem wgEnv_run (x : WI) : (wgEnv eG eSt eC eE).run x = x.2.1 := rfl
/-- The program of the frames below the top returns the stack without its first frame. -/
@[simp] theorem wgK_run (x : WI) : (wgK eG eSt eC eE).run x = x.2.2.1.drop 1 := by
  simp [wgK]
/-- The program of the results returns them. -/
@[simp] theorem wgRs_run (x : WI) : (wgRs eG eSt eC eE).run x = x.2.2.2 := rfl

end Fields

/-! ### The transitions -/

section Branches

variable [Inhabited St]

local notation "X" => wgInBits eG eSt eC eE
local notation "WI" => WgIn G St Col (E := E)

/-- The output of a transition: the environment, the new frames and the new results. -/
def wgOut (fs : Program WI (List (WFrame G St)) X (listBitEncoding (wgFrBits eG eSt)))
    (rs : Program WI (List (WRes (Col) St)) X (listBitEncoding (wgRsBitsC eSt eC))) :
    Program WI (E × WgStC G St Col) X (prodBitEncoding eE (wgStBitsC eG eSt eC)) :=
  (wgEnv eG eSt eC eE).fanout (fs.fanout rs)

/-- A program of the environment at a position. -/
def wgAt {O : Type} {eO : BitEncoding O} (f : Program (E × ℕ) O (prodBitEncoding eE NB) eO)
    (q : Program WI ℕ X NB) : Program WI O X eO :=
  f.comp ((wgEnv eG eSt eC eE).fanout q)

/-- An operation on the state at a position. -/
def wgOp (f : Program (E × (ℕ × G)) G (prodBitEncoding eE (prodBitEncoding NB eG)) eG) (q : Program WI ℕ X NB)
    (h : Program WI G X eG) : Program WI G X eG :=
  f.comp ((wgEnv eG eSt eC eE).fanout (q.fanout h))

/-- A move of a term at a position and a state. -/
def wgMv (f : Program (E × (ℕ × (G × St))) St (prodBitEncoding eE (prodBitEncoding NB (prodBitEncoding eG eSt))) eSt)
    (q : Program WI ℕ X NB) (h : Program WI G X eG) (σ : Program WI St X eSt) : Program WI St X eSt :=
  f.comp ((wgEnv eG eSt eC eE).fanout (q.fanout (h.fanout σ)))

/-- A frame. -/
def wgMk (t : ℕ) (p yv off : Program WI ℕ X NB) (h : Program WI G X eG) (σ : Program WI St X eSt) :
    Program WI (WFrame G St) X (wgFrBits eG eSt) :=
  (constant X NB t).fanout (p.fanout (yv.fanout (off.fanout (h.fanout σ))))

/-- The token before the root of the top frame (the root of its second arm). -/
def wgPg : Program WI ℕ X NB := subP (wgProgram eG eSt eC eE) (constant _ NB 1)

/-- The root of the first arm of the top frame. -/
def wgPf : Program WI ℕ X NB := subP (wgAt eG eSt eC eE startP (wgPg eG eSt eC eE)) (constant _ NB 1)

/-- The result on top. -/
def wgR0 : Program WI (WRes (Col) St) X (wgRsBitsC eSt eC) :=
  getDP (constant _ NB 0) (wgRs eG eSt eC eE) (noneC, default, 0)

/-- The result below the top. -/
def wgR1 : Program WI (WRes (Col) St) X (wgRsBitsC eSt eC) :=
  getDP (constant _ NB 1) (wgRs eG eSt eC eE) (noneC, default, 0)

/-- The number of results. -/
def wgLen : Program WI ℕ X NB := (lengthFramedList _).comp (wgRs eG eSt eC eE)

/-- The results below the top. -/
def wgRs1 : Program WI (List (WRes (Col) St)) X (listBitEncoding (wgRsBitsC eSt eC)) :=
  (dropFirstFramedList _).comp (wgRs eG eSt eC eE)

/-- The results below the two on top. -/
def wgRs2 : Program WI (List (WRes (Col) St)) X (listBitEncoding (wgRsBitsC eSt eC)) :=
  (dropPrefixFramedList _ 2).comp (wgRs eG eSt eC eE)

/-- The column of a result. -/
def wgCol (r : Program WI (WRes (Col) St) X (wgRsBitsC eSt eC)) :
    Program WI (Col) X (eC) := (projectFirst _ _).comp r

/-- The output of a result. -/
def wgOutT (r : Program WI (WRes (Col) St) X (wgRsBitsC eSt eC)) : Program WI St X eSt :=
  (projectFirst _ _).comp ((projectSecond _ _).comp r)

/-- The number of word nodes of a result. -/
def wgTurns (r : Program WI (WRes (Col) St) X (wgRsBitsC eSt eC)) : Program WI ℕ X NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp r)

/-- A prefix of a term. -/
def wgTk (σ : Program WI St X eSt) (n : Program WI ℕ X NB) : Program WI St X eSt :=
  tkP.comp ((wgEnv eG eSt eC eE).fanout (σ.fanout n))

/-- A suffix of a term. -/
def wgDr (σ : Program WI St X eSt) (n : Program WI ℕ X NB) : Program WI St X eSt :=
  drP.comp ((wgEnv eG eSt eC eE).fanout (σ.fanout n))

/-- The concatenation of two terms. -/
def wgCt (a b : Program WI St X eSt) : Program WI St X eSt := ctProgram.comp (a.fanout b)

/-- **The transitions by kind of frame.** -/
def wgDispatch : Program WI (E × WgStC G St Col) X (prodBitEncoding eE (wgStBitsC eG eSt eC)) :=
  let P := wgProgram eG eSt eC eE
  let Yv := wgYv eG eSt eC eE
  let Off := wgOff eG eSt eC eE
  let H := wgH eG eSt eC eE
  let Sig := wgSig eG eSt eC eE
  let K := wgK eG eSt eC eE
  let Rs := wgRs eG eSt eC eE
  let Pg := wgPg eG eSt eC eE
  let Pf := wgPf eG eSt eC eE startP
  let tag := wgAt eG eSt eC eE tagP P
  let r0 := wgR0 eG eSt eC eE noneC
  let r1 := wgR1 eG eSt eC eE noneC
  let len := wgLen eG eSt eC eE
  let nVf := wgAt eG eSt eC eE nVP Pf
  let iLf := wgAt eG eSt eC eE iLP Pf
  let has (k : ℕ) : Program WI Bool X BB := leP (constant _ NB k) len
  let visit :=
    let A := wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 5 P Yv Off (wgOp eG eSt eC eE compRP P H)
        (wgMv eG eSt eC eE mvIP P H Sig))
      (consP (wgMk eG eSt eC eE 10 P Yv Off H Sig) K)) Rs
    let B := wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 0 Pf Yv Off H Sig)
      (consP (wgMk eG eSt eC eE 1 P Yv Off H Sig) K)) Rs
    let C := wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 0 Pf Yv Off (wgOp eG eSt eC eE tenLP P H)
        (wgTk eG eSt eC eE tkP Sig iLf))
      (consP (wgMk eG eSt eC eE 3 P Yv Off H Sig) K)) Rs
    let D := wgOut eG eSt eC eE K
      (consP (leafRP.comp ((wgEnv eG eSt eC eE).fanout (wgMk eG eSt eC eE 0 P Yv Off H Sig))) Rs)
    ifProgram (isNatProgram tag 8) (ifProgram (wgAt eG eSt eC eE islP P) A (ifProgram (wgAt eG eSt eC eE occP P) D B))
      (ifProgram (isNatProgram tag 9) C D)
  let compMid := ifProgram (has 1)
    (wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 0 Pg (addP Yv nVf) (addP Off (wgTurns eG eSt eC eE r0))
        (wgOp eG eSt eC eE compRP P H) (wgOutT eG eSt eC eE r0))
      (consP (wgMk eG eSt eC eE 2 P Yv Off H Sig) K)) Rs) (wgOut eG eSt eC eE K Rs)
  let compEnd := ifProgram (has 2)
    (wgOut eG eSt eC eE K (consP (compCP.comp ((wgCol eG eSt eC eE r1).fanout
        (wgCol eG eSt eC eE r0)) |>.fanout
      ((wgOutT eG eSt eC eE r0).fanout (addP (wgTurns eG eSt eC eE r1) (wgTurns eG eSt eC eE r0))))
        (wgRs2 eG eSt eC eE)))
    (wgOut eG eSt eC eE K Rs)
  let tensMid := ifProgram (has 1)
    (wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 0 Pg (addP Yv nVf) (addP Off (wgTurns eG eSt eC eE r0)) H
        (wgDr eG eSt eC eE drP Sig iLf))
      (consP (wgMk eG eSt eC eE 4 P Yv Off H Sig) K)) Rs) (wgOut eG eSt eC eE K Rs)
  let tensEnd := ifProgram (has 2)
    (wgOut eG eSt eC eE K (consP (tensCP.comp ((wgCol eG eSt eC eE r1).fanout
        (wgCol eG eSt eC eE r0)) |>.fanout
      ((wgCt eG eSt eC eE ctProgram (wgOutT eG eSt eC eE r1) (wgOutT eG eSt eC eE r0)).fanout
        (addP (wgTurns eG eSt eC eE r1) (wgTurns eG eSt eC eE r0)))) (wgRs2 eG eSt eC eE)))
    (wgOut eG eSt eC eE K Rs)
  let visitO := ifProgram (isNatProgram tag 8)
    (wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 5 Pf Yv Off H Sig)
      (consP (wgMk eG eSt eC eE 6 P Yv Off H Sig) K)) Rs)
    (ifProgram (isNatProgram tag 9)
      (wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 5 Pf Yv Off (wgOp eG eSt eC eE tenOP P H)
          (wgMv eG eSt eC eE mvOP P H (wgTk eG eSt eC eE tkP Sig iLf)))
        (consP (wgMk eG eSt eC eE 8 P Yv Off H Sig) K)) Rs)
      (wgOut eG eSt eC eE K
        (consP (leafOP.comp ((wgEnv eG eSt eC eE).fanout (wgMk eG eSt eC eE 5 P Yv Off H Sig))) Rs)))
  let compMidO := ifProgram (has 1)
    (wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 5 Pg (addP Yv nVf) (addP Off (wgTurns eG eSt eC eE r0)) H
        (wgOutT eG eSt eC eE r0))
      (consP (wgMk eG eSt eC eE 7 P Yv Off H Sig) K)) Rs) (wgOut eG eSt eC eE K Rs)
  let compEndO := ifProgram (has 2)
    (wgOut eG eSt eC eE K (consP ((constant _ (eC) (noneC)).fanout
      ((wgOutT eG eSt eC eE r0).fanout (addP (wgTurns eG eSt eC eE r1) (wgTurns eG eSt eC eE r0))))
        (wgRs2 eG eSt eC eE)))
    (wgOut eG eSt eC eE K Rs)
  let tensMidO := ifProgram (has 1)
    (wgOut eG eSt eC eE (consP (wgMk eG eSt eC eE 5 Pg (addP Yv nVf) (addP Off (wgTurns eG eSt eC eE r0)) H
        (wgDr eG eSt eC eE drP Sig iLf))
      (consP (wgMk eG eSt eC eE 9 P Yv Off H Sig) K)) Rs) (wgOut eG eSt eC eE K Rs)
  let tensEndO := ifProgram (has 2)
    (wgOut eG eSt eC eE K (consP ((constant _ (eC) (noneC)).fanout
      ((wgCt eG eSt eC eE ctProgram (wgOutT eG eSt eC eE r1) (wgOutT eG eSt eC eE r0)).fanout
        (addP (wgTurns eG eSt eC eE r1) (wgTurns eG eSt eC eE r0)))) (wgRs2 eG eSt eC eE)))
    (wgOut eG eSt eC eE K Rs)
  let islandEnd := ifProgram (has 1)
    (wgOut eG eSt eC eE K (consP ((islandColP.comp ((wgEnv eG eSt eC eE).fanout
        ((wgMk eG eSt eC eE 10 P Yv Off H Sig).fanout (wgOutT eG eSt eC eE r0)))).fanout
      ((wgOutT eG eSt eC eE r0).fanout (wgTurns eG eSt eC eE r0))) (wgRs1 eG eSt eC eE)))
    (wgOut eG eSt eC eE K Rs)
  let t := wgT eG eSt eC eE
  ifProgram (isNatProgram t 0) visit (ifProgram (isNatProgram t 1) compMid (ifProgram (isNatProgram t 2) compEnd (ifProgram (isNatProgram t 3) tensMid
    (ifProgram (isNatProgram t 4) tensEnd (ifProgram (isNatProgram t 5) visitO (ifProgram (isNatProgram t 6) compMidO (ifProgram (isNatProgram t 7) compEndO
      (ifProgram (isNatProgram t 8) tensMidO (ifProgram (isNatProgram t 9) tensEndO islandEnd)))))))))

/-- **One step of the walk at a state of the frames as a program**: the transition of the top frame, nothing on an
empty stack. -/
def walkStepPG : Program (E × WgStC G St Col) (E × WgStC G St Col) (prodBitEncoding eE (wgStBitsC eG eSt eC))
    (prodBitEncoding eE (wgStBitsC eG eSt eC)) :=
  optCaseE ((selectOptionalFramedList (wgFrBits eG eSt)).comp ((constant _ NB 0).fanout
      ((projectFirst _ _).comp (projectSecond eE (wgStBitsC eG eSt eC)))))
    (wgDispatch eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP leafOP islandColP
      tkP drP ctProgram compCP tensCP noneC)
    (Program.identity _)

end Branches

/-! ### The transitions are the steps of the walk -/

section Run

/-- **The step of the walk at a state of the frames for the functions computed by the programs** at an
environment. -/
def wStepGE (env : E) : WgStC G St Col → WgStC G St Col :=
  wStepG (fun p => tagP.run (env, p)) (fun p => startP.run (env, p)) (fun p => nVP.run (env, p))
    (fun p => iLP.run (env, p)) (fun p h => tenLP.run (env, (p, h))) (fun p h => compRP.run (env, (p, h)))
    (fun p h => tenOP.run (env, (p, h))) (fun p h σ => mvIP.run (env, (p, (h, σ))))
    (fun p h σ => mvOP.run (env, (p, (h, σ)))) (fun p => islP.run (env, p)) (fun p => occP.run (env, p))
    (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
    (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
    (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
    (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun a b => ctProgram.run (a, b))
    (fun a b => compCP.run (a, b)) (fun a b => tensCP.run (a, b)) noneC

variable [Inhabited St]

-- the dispatch and the step with all their data
local notation "DG" => wgDispatch eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP
  leafOP islandColP tkP drP ctProgram compCP tensCP noneC
local notation "SG" => wStepGE eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP leafOP
  islandColP tkP drP ctProgram compCP tensCP noneC

/-- At a visit frame (kind `0`), the dispatch program at a state of the frames runs one step of the walk. -/
theorem wgDispatch_visit (env : E) (p yv off : ℕ) (h : G) (σ : St) (K : List (WFrame G St))
    (Rs : List (WRes (Col) St)) :
    (DG).run ((0, p, yv, off, h, σ), (env, ((0, p, yv, off, h, σ) :: K, Rs))) =
      (env, SG env ((0, p, yv, off, h, σ) :: K, Rs)) := by
  simp only [wStepGE, wgDispatch, ifProgram_run, isNatProgram_run, wgT_run, decide_true, ↓reduceIte, wgOut, wgAt, wgMk, wgPg,
    wgPf, wgMv, wgOp, wgTk, Program.fanout_run, Program.comp_run, constant_run, consP_run, wgProgram_run, wgYv_run,
    wgOff_run, wgH_run, wgSig_run, wgEnv_run, wgK_run, wgRs_run, subP_run, List.drop_one, List.tail_cons, wStepG]
  by_cases h8 : tagP.run (env, p) = 8
  · by_cases hi : islP.run (env, p) = true
    · simp [h8, hi]
    · by_cases ho : occP.run (env, p) = true
      · simp [h8, hi, ho]
      · simp [h8, hi, ho]
  · by_cases h9 : tagP.run (env, p) = 9
    · simp [h9]
    · simp [h8, h9]

/-- At a frame between or after the arms of a composite or a tensor product (kinds `1` to `4` and `6` to `9`), the
dispatch program runs one step of the walk. -/
theorem wgDispatch_mid (env : E) (t p yv off : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9)
    (h : G) (σ : St) (K : List (WFrame G St)) (Rs : List (WRes (Col) St)) :
    (DG).run ((t, p, yv, off, h, σ), (env, ((t, p, yv, off, h, σ) :: K, Rs))) =
      (env, SG env ((t, p, yv, off, h, σ) :: K, Rs)) := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases Rs with _ | ⟨⟨c0, o0, t0⟩, _ | ⟨⟨c1, o1, t1⟩, Rs'⟩⟩ <;>
    simp [wStepGE, wgDispatch, wgOut, wgAt, wgMk, wgPg, wgPf, wgR0, wgR1, wgLen, wgRs1, wgRs2, wgCol, wgOutT, wgTurns,
      wgMv, wgOp, wgTk, wgDr, wgCt, wStepG]

/-- At a visit frame of kind `5` (in an island), the dispatch program runs one step of the walk. -/
theorem wgDispatch_visitO (env : E) (p yv off : ℕ) (h : G) (σ : St) (K : List (WFrame G St))
    (Rs : List (WRes (Col) St)) :
    (DG).run ((5, p, yv, off, h, σ), (env, ((5, p, yv, off, h, σ) :: K, Rs))) =
      (env, SG env ((5, p, yv, off, h, σ) :: K, Rs)) := by
  by_cases h8 : tagP.run (env, p) = 8
  · simp [wStepGE, wgDispatch, wgOut, wgAt, wgMk, wgPg, wgPf, wgR0, wgR1, wgLen, wgRs1, wgRs2, wgCol, wgOutT,
      wgTurns, wgMv, wgOp, wgTk, wgDr, wgCt, wStepG, h8]
  · by_cases h9 : tagP.run (env, p) = 9
    · simp [wStepGE, wgDispatch, wgOut, wgAt, wgMk, wgPg, wgPf, wgR0, wgR1, wgLen, wgRs1, wgRs2, wgCol, wgOutT,
        wgTurns, wgMv, wgOp, wgTk, wgDr, wgCt, wStepG, h9]
    · simp [wStepGE, wgDispatch, wgOut, wgAt, wgMk, wgPg, wgPf, wgR0, wgR1, wgLen, wgRs1, wgRs2, wgCol, wgOutT,
        wgTurns, wgMv, wgOp, wgTk, wgDr, wgCt, wStepG, h8, h9]

/-- At a frame of kind at least `10` (the end of an island), the dispatch program runs one step of the walk. -/
theorem wgDispatch_islandEnd (env : E) (t p yv off : ℕ) (ht : 10 ≤ t) (h : G) (σ : St) (K : List (WFrame G St))
    (Rs : List (WRes (Col) St)) :
    (DG).run ((t, p, yv, off, h, σ), (env, ((t, p, yv, off, h, σ) :: K, Rs))) =
      (env, SG env ((t, p, yv, off, h, σ) :: K, Rs)) := by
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
    simp [wStepGE, wgDispatch, wgOut, wgAt, wgMk, wgPg, wgPf, wgR0, wgR1, wgLen, wgRs1, wgRs2, wgCol, wgOutT, wgTurns,
      wgMv, wgOp, wgTk, wgDr, wgCt, wStepG, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- **The step program at a state of the frames is the step of the walk** for the functions computed by its programs,
on every input. -/
theorem walkStepPG_run (env : E) (st : WgStC G St Col) :
    (walkStepPG eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP leafOP islandColP tkP
      drP ctProgram compCP tensCP noneC).run (env, st) = (env, SG env st) := by
  obtain ⟨frames, Rs⟩ := st
  rcases frames with _ | ⟨⟨t, p, yv, off, h, σ⟩, K⟩
  · rw [walkStepPG, optCaseE_run]
    simp [wStepGE, wStepG]
  · rw [walkStepPG, optCaseE_run]
    simp only [Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run,
      selectOptionalFramedList_run, List.getElem?_cons_zero]
    obtain ht | ht | ht | ht : t = 0 ∨ t = 5 ∨ 10 ≤ t ∨
        (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) := by omega
    · subst ht
      exact wgDispatch_visit eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP leafOP
        islandColP tkP drP ctProgram compCP tensCP noneC env p yv off h σ K Rs
    · subst ht
      exact wgDispatch_visitO eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP leafOP
        islandColP tkP drP ctProgram compCP tensCP noneC env p yv off h σ K Rs
    · exact wgDispatch_islandEnd eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP
        leafOP islandColP tkP drP ctProgram compCP tensCP noneC env t p yv off ht h σ K Rs
    · exact wgDispatch_mid eG eSt eC eE tagP startP nVP iLP islP occP tenLP compRP tenOP mvIP mvOP leafRP leafOP
        islandColP tkP drP ctProgram compCP tensCP noneC env t p yv off ht h σ K Rs

end Run

end Step

/-! ## The step at the lifts of the letters -/

section LiftedC

open SymPlGH.Record.Direct (liftBits)

variable {H : Type} [Group H] [Fintype H] {St : Type} [Inhabited St] (eSt : BitEncoding St)
  {Col : Type} (eC : BitEncoding Col) {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes Col St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBitsC eSt eC))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) Col
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) eC)
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt)
  (compCP tensCP : Program (Col × Col) Col (prodBitEncoding eC eC) eC) (noneC : Col)

/-- **One step of the walk at the lifts of the letters as a program**, with columns of any kind: the step at a state
of the frames with the operations at the lifts. -/
def walkStepPLC : Program (E × WgStC (LiftSt H R.Perms) St Col) (E × WgStC (LiftSt H R.Perms) St Col)
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC))
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)) :=
  walkStepPG (liftStBits R H) eSt eC eE tagP startP nVP iLP islP occP (liftTenLP eE act inPP outPP topP)
    (liftCompRP (R := R) eE) (liftTenOP (R := R) eE outPP) (liftMvIP eE eSt inPP mvSP)
    (liftMvOP eE eSt startP inPP outPP topP mvSP) leafRP leafOP islandColP tkP drP ctProgram compCP tensCP noneC

/-- **The step program at the lifts with columns of any kind is the step of the walk at the lifts** for the functions
computed by its programs, on every input. -/
theorem walkStepPLC_run (env : E) (st : WgStC (LiftSt H R.Perms) St Col) :
    (walkStepPLC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
      ctProgram compCP tensCP noneC).run (env, st) =
      (env, wStepL act (fun p => startP.run (env, p)) (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p))
        (fun p ρ => topP.run (env, (p, ρ))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun p => tagP.run (env, p))
        (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => islP.run (env, p))
        (fun p => occP.run (env, p)) (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
        (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
        (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
        (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun a b => ctProgram.run (a, b))
        (fun a b => compCP.run (a, b)) (fun a b => tensCP.run (a, b)) noneC st) := by
  rw [walkStepPLC, walkStepPG_run]
  simp only [wStepGE, wStepL, liftTenLP_run, liftCompRP_run, liftTenOP_run, liftMvIP_run, liftMvOP_run]

end LiftedC

section Lifted

open SymPlGH.Record.Direct (liftBits)

variable {H : Type} [Group H] [Fintype H] {St : Type} [Inhabited St] (eSt : BitEncoding St)
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (Fin M.blocks → T.Entry) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt)

/-- **One step of the walk at the lifts of the letters as a program**: the step at a state of the frames with the
operations at the lifts. -/
def walkStepPL : Program (E × WgSt (LiftSt H R.Perms) St T) (E × WgSt (LiftSt H R.Perms) St T)
    (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB))
    (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)) :=
  walkStepPLC eSt (colBits T LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram (compColProgram T LB) (tensColProgram T LB) (noneCol T)

/-- **The step program at the lifts is the step of the walk at the lifts** for the functions computed by its
programs, on every input. -/
theorem walkStepPL_run (env : E) (st : WgSt (LiftSt H R.Perms) St T) :
    (walkStepPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
      ctProgram).run (env, st) =
      (env, wStepL act (fun p => startP.run (env, p)) (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p))
        (fun p ρ => topP.run (env, (p, ρ))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun p => tagP.run (env, p))
        (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => islP.run (env, p))
        (fun p => occP.run (env, p)) (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
        (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
        (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
        (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun a b => ctProgram.run (a, b))
        (compCol T) (tensCol T) (noneCol T) st) := by
  rw [walkStepPL, walkStepPLC_run]
  simp only [compColProgram_run, tensColProgram_run]

end Lifted

end SymPlGH.Evaluation.Odd.Record.EvenProg
