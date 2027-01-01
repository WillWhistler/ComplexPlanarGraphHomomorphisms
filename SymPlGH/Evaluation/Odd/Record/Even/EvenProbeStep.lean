module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgram

/-!
# The walk with columns of any kind as a program

Lemma 14.37. The step of the walk over the postfix
tokens (`wStep`) is a program for columns of any kind, given programs of the composite and the tensor step of the
columns (`gStepProgram`): the frames, the terms and the data at the tokens are those of the walk of the row evaluator. On
every input the program is the step of the walk for the functions computed by its programs (`gStepP_run`). The walk
runs as a bounded fold over its fuel (`gFoldP`), which iterates the step where every state reached fits the cap
(`gFoldP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Encodings

variable (R) (Col : Type) (eC : BitEncoding Col) (E : Type) (eE : BitEncoding E)

/-- A result of the walk with columns `Col` on tokens. -/
abbrev GRs := Col × List (Tok R) × ℕ

/-- The encoding of a result. -/
abbrev grsBits : BitEncoding (GRs R Col) := prodBitEncoding eC (prodBitEncoding (termBits R) NB)

/-- The stacks of the walk. -/
abbrev GSt := List (WFr R) × List (GRs R Col)

/-- The encoding of the stacks. -/
abbrev gstBits : BitEncoding (GSt R Col) :=
  prodBitEncoding (listBitEncoding (wfrBits R)) (listBitEncoding (grsBits R Col eC))

/-- The input of a transition: the top frame, the environment and the stacks. -/
abbrev GIn := WFr R × (E × GSt R Col)

/-- The encoding of the input of a transition. -/
abbrev ginBits : BitEncoding (GIn R Col E) := prodBitEncoding (wfrBits R) (prodBitEncoding eE (gstBits R Col eC))

end Encodings

section Step

variable {Col : Type} (eC : BitEncoding Col) (compCP tensCP : Program (Col × Col) Col (prodBitEncoding eC eC) eC)
  (noneC : Col) {E : Type} (eE : BitEncoding E)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (topP : Program (E × ℕ) R.Perms (prodBitEncoding eE NB) permsBits)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (leafRP leafOP : Program (E × WFr R) (GRs R Col) (prodBitEncoding eE (wfrBits R)) (grsBits R Col eC))
  (islandColP : Program (E × (WFr R × List (Tok R))) Col
    (prodBitEncoding eE (prodBitEncoding (wfrBits R) (termBits R))) eC)
  (tkP drP : Program (E × (List (Tok R) × ℕ)) (List (Tok R)) (prodBitEncoding eE (prodBitEncoding (termBits R) NB))
    (termBits R))
  (ctProgram : Program (List (Tok R) × List (Tok R)) (List (Tok R)) (prodBitEncoding (termBits R) (termBits R)) (termBits R))

/-! ### The fields of a transition input -/

section Fields

local notation "X" => ginBits R Col eC E eE
local notation "WI" => GIn R Col E

/-- The top frame. -/
def gFr : Program WI (WFr R) X (wfrBits R) := projectFirst _ _
/-- The kind of the top frame. -/
def gT : Program WI ℕ X NB := (projectFirst _ _).comp (gFr eC eE)
/-- The token of the top frame. -/
def gP : Program WI ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (gFr eC eE))
/-- The variable offset of the top frame. -/
def gYv : Program WI ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (gFr eC eE)))
/-- The turn offset of the top frame. -/
def gOff : Program WI ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (gFr eC eE))))
/-- The twist of the top frame. -/
def gH : Program WI R.Perms X permsBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (gFr eC eE)))))
/-- The term of the top frame. -/
def gSig : Program WI (List (Tok R)) X (termBits R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (gFr eC eE)))))
/-- The environment. -/
def gEnv : Program WI E X eE := (projectFirst _ _).comp (projectSecond _ _)
/-- The frames below the top frame. -/
def gK : Program WI (List (WFr R)) X (listBitEncoding (wfrBits R)) :=
  (dropFirstFramedList (wfrBits R)).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The results. -/
def gRs : Program WI (List (GRs R Col)) X (listBitEncoding (grsBits R Col eC)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The program reading the top frame of a walk input returns it. -/
@[simp] theorem gFr_run (x : WI) : (gFr eC eE).run x = x.1 := rfl
/-- The program reading the kind of the top frame returns it. -/
@[simp] theorem gT_run (x : WI) : (gT eC eE).run x = x.1.1 := rfl
/-- The program reading the token of the top frame returns it. -/
@[simp] theorem gProgram_run (x : WI) : (gP eC eE).run x = x.1.2.1 := rfl
/-- The program reading the variable offset of the top frame returns it. -/
@[simp] theorem gYv_run (x : WI) : (gYv eC eE).run x = x.1.2.2.1 := rfl
/-- The program reading the oracle offset of the top frame returns it. -/
@[simp] theorem gOff_run (x : WI) : (gOff eC eE).run x = x.1.2.2.2.1 := rfl
/-- The program reading the twist of the top frame returns it. -/
@[simp] theorem gH_run (x : WI) : (gH eC eE).run x = x.1.2.2.2.2.1 := rfl
/-- The program reading the selected word of the top frame returns it. -/
@[simp] theorem gSig_run (x : WI) : (gSig eC eE).run x = x.1.2.2.2.2.2 := rfl
/-- The program reading the environment of a walk input returns it. -/
@[simp] theorem gEnv_run (x : WI) : (gEnv eC eE).run x = x.2.1 := rfl
/-- The program reading the frames below the top returns the stack with its first frame dropped. -/
@[simp] theorem gK_run (x : WI) : (gK eC eE).run x = x.2.2.1.drop 1 := by
  simp [gK]
/-- The program reading the results of a walk input returns them. -/
@[simp] theorem gRs_run (x : WI) : (gRs eC eE).run x = x.2.2.2 := rfl

end Fields

/-! ### The transitions -/

section Branches

local notation "X" => ginBits R Col eC E eE
local notation "WI" => GIn R Col E

/-- The output of a transition: the environment, the new frames and the new results. -/
def gOut (fs : Program WI (List (WFr R)) X (listBitEncoding (wfrBits R)))
    (rs : Program WI (List (GRs R Col)) X (listBitEncoding (grsBits R Col eC))) :
    Program WI (E × GSt R Col) X (prodBitEncoding eE (gstBits R Col eC)) :=
  (gEnv eC eE).fanout (fs.fanout rs)

/-- A program of the environment at a position. -/
def gAt {O : Type} {eO : BitEncoding O} (f : Program (E × ℕ) O (prodBitEncoding eE NB) eO)
    (q : Program WI ℕ X NB) : Program WI O X eO :=
  f.comp ((gEnv eC eE).fanout q)

/-- A frame. -/
def gMk (t : ℕ) (p yv off : Program WI ℕ X NB) (h : Program WI R.Perms X permsBits)
    (σ : Program WI (List (Tok R)) X (termBits R)) : Program WI (WFr R) X (wfrBits R) :=
  (constant X NB t).fanout (p.fanout (yv.fanout (off.fanout (h.fanout σ))))

/-- The token before the root of the top frame (the root of its second arm). -/
def gPg : Program WI ℕ X NB := subP (gP eC eE) (constant _ NB 1)

/-- The root of the first arm of the top frame. -/
def gPf : Program WI ℕ X NB := subP (gAt eC eE startP (gPg eC eE)) (constant _ NB 1)

/-- The result on top. -/
def gR0 : Program WI (GRs R Col) X (grsBits R Col eC) :=
  getDP (constant _ NB 0) (gRs eC eE) (noneC, [], 0)

/-- The result below the top. -/
def gR1 : Program WI (GRs R Col) X (grsBits R Col eC) :=
  getDP (constant _ NB 1) (gRs eC eE) (noneC, [], 0)

/-- The number of results. -/
def gLen : Program WI ℕ X NB := (lengthFramedList _).comp (gRs eC eE)

/-- The results below the top. -/
def gRs1 : Program WI (List (GRs R Col)) X (listBitEncoding (grsBits R Col eC)) :=
  (dropFirstFramedList _).comp (gRs eC eE)

/-- The results below the two on top. -/
def gRs2 : Program WI (List (GRs R Col)) X (listBitEncoding (grsBits R Col eC)) :=
  (dropPrefixFramedList _ 2).comp (gRs eC eE)

/-- The column of a result. -/
def gCol (r : Program WI (GRs R Col) X (grsBits R Col eC)) : Program WI Col X eC := (projectFirst _ _).comp r

/-- The output of a result. -/
def gOutT (r : Program WI (GRs R Col) X (grsBits R Col eC)) : Program WI (List (Tok R)) X (termBits R) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp r)

/-- The number of word nodes of a result. -/
def gTurns (r : Program WI (GRs R Col) X (grsBits R Col eC)) : Program WI ℕ X NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp r)

/-- A moved term. -/
def gMv (h : Program WI R.Perms X permsBits) (σ : Program WI (List (Tok R)) X (termBits R)) :
    Program WI (List (Tok R)) X (termBits R) :=
  (termMoveProgram (R := R)).comp (h.fanout σ)

/-- A prefix of a term. -/
def gTk (σ : Program WI (List (Tok R)) X (termBits R)) (n : Program WI ℕ X NB) :
    Program WI (List (Tok R)) X (termBits R) :=
  tkP.comp ((gEnv eC eE).fanout (σ.fanout n))

/-- A suffix of a term. -/
def gDr (σ : Program WI (List (Tok R)) X (termBits R)) (n : Program WI ℕ X NB) :
    Program WI (List (Tok R)) X (termBits R) :=
  drP.comp ((gEnv eC eE).fanout (σ.fanout n))

/-- The joining of two terms. -/
def gCt (a b : Program WI (List (Tok R)) X (termBits R)) : Program WI (List (Tok R)) X (termBits R) :=
  ctProgram.comp (a.fanout b)

/-- **The transitions by kind of frame.** -/
def gDispatch : Program WI (E × GSt R Col) X (prodBitEncoding eE (gstBits R Col eC)) :=
  let P := gP eC eE
  let Yv := gYv eC eE
  let Off := gOff eC eE
  let H := gH eC eE
  let Sig := gSig eC eE
  let K := gK eC eE
  let Rs := gRs eC eE
  let Pg := gPg eC eE
  let Pf := gPf eC eE startP
  let tag := gAt eC eE tagP P
  let one : Program WI R.Perms X permsBits := constant _ _ 1
  let r0 := gR0 eC noneC eE
  let r1 := gR1 eC noneC eE
  let len := gLen eC eE
  let nVf := gAt eC eE nVP Pf
  let iLf := gAt eC eE iLP Pf
  let topg := gAt eC eE topP Pg
  let has (k : ℕ) : Program WI Bool X BB := leP (constant _ NB k) len
  let visit :=
    let A := gOut eC eE (consP (gMk eC eE 5 P Yv Off one (gMv eC eE H Sig))
      (consP (gMk eC eE 10 P Yv Off H Sig) K)) Rs
    let B := gOut eC eE (consP (gMk eC eE 0 Pf Yv Off H Sig) (consP (gMk eC eE 1 P Yv Off H Sig) K)) Rs
    let C := gOut eC eE (consP (gMk eC eE 0 Pf Yv Off (permMulProgram.comp (topg.fanout H))
      (gTk eC eE tkP Sig iLf)) (consP (gMk eC eE 3 P Yv Off H Sig) K)) Rs
    let D := gOut eC eE K (consP (leafRP.comp ((gEnv eC eE).fanout (gMk eC eE 0 P Yv Off H Sig))) Rs)
    ifProgram (isNatProgram tag 8) (ifProgram (gAt eC eE islP P) A (ifProgram (gAt eC eE occP P) D B)) (ifProgram (isNatProgram tag 9) C D)
  let compMid := ifProgram (has 1)
    (gOut eC eE (consP (gMk eC eE 0 Pg (addP Yv nVf) (addP Off (gTurns eC eE r0)) one (gOutT eC eE r0))
      (consP (gMk eC eE 2 P Yv Off H Sig) K)) Rs) (gOut eC eE K Rs)
  let compEnd := ifProgram (has 2)
    (gOut eC eE K (consP (compCP.comp ((gCol eC eE r1).fanout (gCol eC eE r0)) |>.fanout
      ((gOutT eC eE r0).fanout (addP (gTurns eC eE r1) (gTurns eC eE r0)))) (gRs2 eC eE)))
    (gOut eC eE K Rs)
  let tensMid := ifProgram (has 1)
    (gOut eC eE (consP (gMk eC eE 0 Pg (addP Yv nVf) (addP Off (gTurns eC eE r0)) H
      (gDr eC eE drP Sig iLf)) (consP (gMk eC eE 4 P Yv Off H Sig) K)) Rs) (gOut eC eE K Rs)
  let tensEnd := ifProgram (has 2)
    (gOut eC eE K (consP (tensCP.comp ((gCol eC eE r1).fanout (gCol eC eE r0)) |>.fanout
      ((gCt eC eE ctProgram (gOutT eC eE r1) (gOutT eC eE r0)).fanout
        (addP (gTurns eC eE r1) (gTurns eC eE r0)))) (gRs2 eC eE)))
    (gOut eC eE K Rs)
  let visitO := ifProgram (isNatProgram tag 8)
    (gOut eC eE (consP (gMk eC eE 5 Pf Yv Off H Sig) (consP (gMk eC eE 6 P Yv Off H Sig) K)) Rs)
    (ifProgram (isNatProgram tag 9)
      (gOut eC eE (consP (gMk eC eE 5 Pf Yv Off H (gMv eC eE topg (gTk eC eE tkP Sig iLf)))
        (consP (gMk eC eE 8 P Yv Off H Sig) K)) Rs)
      (gOut eC eE K (consP (leafOP.comp ((gEnv eC eE).fanout (gMk eC eE 5 P Yv Off one Sig))) Rs)))
  let compMidO := ifProgram (has 1)
    (gOut eC eE (consP (gMk eC eE 5 Pg (addP Yv nVf) (addP Off (gTurns eC eE r0)) H (gOutT eC eE r0))
      (consP (gMk eC eE 7 P Yv Off H Sig) K)) Rs) (gOut eC eE K Rs)
  let compEndO := ifProgram (has 2)
    (gOut eC eE K (consP ((constant _ eC noneC).fanout
      ((gOutT eC eE r0).fanout (addP (gTurns eC eE r1) (gTurns eC eE r0)))) (gRs2 eC eE)))
    (gOut eC eE K Rs)
  let tensMidO := ifProgram (has 1)
    (gOut eC eE (consP (gMk eC eE 5 Pg (addP Yv nVf) (addP Off (gTurns eC eE r0)) H
      (gDr eC eE drP Sig iLf)) (consP (gMk eC eE 9 P Yv Off H Sig) K)) Rs) (gOut eC eE K Rs)
  let tensEndO := ifProgram (has 2)
    (gOut eC eE K (consP ((constant _ eC noneC).fanout
      ((gCt eC eE ctProgram (gOutT eC eE r1) (gOutT eC eE r0)).fanout
        (addP (gTurns eC eE r1) (gTurns eC eE r0)))) (gRs2 eC eE)))
    (gOut eC eE K Rs)
  let islandEnd := ifProgram (has 1)
    (gOut eC eE K (consP ((islandColP.comp ((gEnv eC eE).fanout ((gMk eC eE 10 P Yv Off H Sig).fanout
      (gOutT eC eE r0)))).fanout ((gOutT eC eE r0).fanout (gTurns eC eE r0))) (gRs1 eC eE)))
    (gOut eC eE K Rs)
  let t := gT eC eE
  ifProgram (isNatProgram t 0) visit (ifProgram (isNatProgram t 1) compMid (ifProgram (isNatProgram t 2) compEnd (ifProgram (isNatProgram t 3) tensMid
    (ifProgram (isNatProgram t 4) tensEnd (ifProgram (isNatProgram t 5) visitO (ifProgram (isNatProgram t 6) compMidO (ifProgram (isNatProgram t 7) compEndO
      (ifProgram (isNatProgram t 8) tensMidO (ifProgram (isNatProgram t 9) tensEndO islandEnd)))))))))

/-- **One step of the walk as a program**: the transition of the top frame, nothing on an empty stack. -/
def gStepProgram : Program (E × GSt R Col) (E × GSt R Col) (prodBitEncoding eE (gstBits R Col eC))
    (prodBitEncoding eE (gstBits R Col eC)) :=
  optCaseE ((selectOptionalFramedList (wfrBits R)).comp ((constant _ NB 0).fanout
      ((projectFirst _ _).comp (projectSecond eE (gstBits R Col eC)))))
    (gDispatch eC compCP tensCP noneC eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP ctProgram)
    (Program.identity _)

end Branches

/-! ### The transitions are the steps of the walk -/

section Run

/-- **The step of the walk for the functions computed by the programs** at an environment. -/
def gStepE (env : E) : GSt R Col → GSt R Col :=
  wStep (fun p => tagP.run (env, p)) (fun p => startP.run (env, p))
    (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => topP.run (env, p)) (fun p => islP.run (env, p))
    (fun p => occP.run (env, p)) (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
    (fun p yv off σ => leafOP.run (env, (5, p, yv, off, 1, σ)))
    (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
    (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun h σ => σ.map (moveTok h))
    (fun a b => ctProgram.run (a, b)) (fun a b => compCP.run (a, b)) (fun a b => tensCP.run (a, b)) noneC

/-- The dispatch with all its data. -/
local notation "GD" => gDispatch eC compCP tensCP noneC eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP
  tkP drP ctProgram

/-- The step of the walk with all its data. -/
local notation "GE" => gStepE eC compCP tensCP noneC eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP
  tkP drP ctProgram

end Run

/-! ### The bounded fold -/

section Fold

/-- The step of the fold: the step of the walk, the unit of fuel ignored. -/
def gFoldStepProgram : Program ((E × GSt R Col) × Unit) (E × GSt R Col)
    (prodBitEncoding (prodBitEncoding eE (gstBits R Col eC)) unitBitEncoding)
    (prodBitEncoding eE (gstBits R Col eC)) :=
  (gStepProgram eC compCP tensCP noneC eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP ctProgram).comp
    (projectFirst _ _)

/-- The step of the walk with all its data. -/
local notation "GE" => gStepE eC compCP tensCP noneC eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP
  tkP drP ctProgram

/-- The step of the fold with all its data. -/
local notation "GF" => gFoldStepProgram eC compCP tensCP noneC eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP
  tkP drP ctProgram

end Fold

end Step

end SymPlGH.Evaluation.Odd.Record.EvenProg
