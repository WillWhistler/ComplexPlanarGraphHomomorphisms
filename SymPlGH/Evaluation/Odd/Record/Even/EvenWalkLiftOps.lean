module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkModel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The walk at the lifts of the letters

Lemma 14.37, read in the labelled frame of Lemmas 13.25, 13.27 and 14.24.

At the lifts of the letters a frame of the walk carries the state of the evaluator `evalOL`: the right lift `ρ`, the
label `h` of the move of the input and the twist `s` of the input line (`LiftSt`). The walk at a state of the frames
(`wStepG`) is read at these states (`wStepL`), from the permutations of the input and output words of the subterms
at the tokens of their roots (`inPT`, `outPT`) and the top labels of the subterms at a lift (`topT`); at a tensor
product at the token `p` the second arm has its root at `p - 1`:

* the first arm of a tensor product is read at the left lift of the output of the second arm, at the label
  `top g · act t h` and the twist `t s`, `t` the twist of the second arm (`liftTenL`); in the output-only walk at that
  lift (`liftTenO`), its input moved by `top g` at the left lift of that input (`liftMvO`);
* the second arm of a composite and the output-only walk of an island core keep the lift, at the label and the twist
  `1` (`liftCompR`); the input of that walk is moved by `h` at the left lift of the input of the core (`liftMvI`).

These are programs on an environment holding the tables (`liftTenLP`, `liftCompRP`, `liftTenOP`, `liftMvIP`,
`liftMvOP`), for a finite group of lifts, the lift and the twist encoded by their numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

/-- **The state of a frame at the lifts of the letters**: the right lift, the label of the move of the input and the
twist of the input line. -/
abbrev LiftSt (H Lab : Type) := H × Lab × H

section Ops

variable {H Lab St : Type} [Group H] [Mul Lab] [One Lab] (act : H → Lab → Lab) (start : ℕ → ℕ) (inPT outPT : ℕ → H)
  (topT : ℕ → H → Lab) (mvS : Lab → H → St → St)

/-- **The state of the first arm of a tensor product** at the token `p`: the left lift of the output of the second arm,
the label `top g · act t h` and the twist `t s`, `t` the twist of the second arm. -/
def liftTenL (p : ℕ) (st : LiftSt H Lab) : LiftSt H Lab :=
  (permLift (outPT (p - 1)) st.1, topT (p - 1) st.1 * act (permTwist (inPT (p - 1)) (outPT (p - 1)) st.1) st.2.1,
    permTwist (inPT (p - 1)) (outPT (p - 1)) st.1 * st.2.2)

/-- **The state of the second arm of a composite** and of the output-only walk of an island core: the lift, the label
`1` and the twist `1`. -/
def liftCompR (_ : ℕ) (st : LiftSt H Lab) : LiftSt H Lab := (st.1, 1, 1)

/-- **The state of the first arm of a tensor product in the output-only walk**: the left lift of the output of the
second arm. -/
def liftTenO (p : ℕ) (st : LiftSt H Lab) : LiftSt H Lab := (permLift (outPT (p - 1)) st.1, st.2.1, st.2.2)

/-- **The input of the output-only walk of an island core** at the token `p`: moved by the label at the left lift of
the input of the core. -/
def liftMvI (p : ℕ) (st : LiftSt H Lab) (σ : St) : St := mvS st.2.1 (permLift (inPT p) st.1) σ

/-- **The input of the first arm of a tensor product in the output-only walk** at the token `p`: moved by the top
label of the second arm at the left lift of the input of the first arm, whose root is the token before the first
token of the second arm. -/
def liftMvO (p : ℕ) (st : LiftSt H Lab) (σ : St) : St :=
  mvS (topT (p - 1) st.1) (permLift (inPT (start (p - 1) - 1)) (permLift (outPT (p - 1)) st.1)) σ

variable {Col : Type} (tag : ℕ → ℕ) (nV iL : ℕ → ℕ) (island occR : ℕ → Bool)
  (leafR leafO : ℕ → ℕ → ℕ → LiftSt H Lab → St → Col × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → LiftSt H Lab → St → St → Col) (tk dr : St → ℕ → St) (ct : St → St → St)
  (compC tensC : Col → Col → Col) (noneC : Col)

/-- **One step of the walk at the lifts of the letters**: the walk at the states of the frames, read at the states of
`evalOL`. -/
def wStepL : List (WFrame (LiftSt H Lab) St) × List (WRes Col St) →
    List (WFrame (LiftSt H Lab) St) × List (WRes Col St) :=
  wStepG tag start nV iL (liftTenL act inPT outPT topT) liftCompR (liftTenO outPT) (liftMvI inPT mvS)
    (liftMvO start inPT outPT topT mvS) island occR leafR leafO islandCol tk dr ct compC tensC noneC

end Ops

/-! ## The operations as programs -/

section Programs

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (liftBits)
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] [Fintype H]

variable (R H) in
/-- The encoding of a state at the lifts: the lift and the twist by their numbers, the label as a member. -/
abbrev liftStBits : BitEncoding (LiftSt H R.Perms) :=
  prodBitEncoding (liftBits H) (prodBitEncoding (permsBits (R := R)) (liftBits H))

variable {E St : Type} (eE : BitEncoding E) (eSt : BitEncoding St) (act : H → R.Perms → R.Perms)
  (startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)

-- the encodings of the inputs of a state operation (the environment, the token and the state) and of a move (with the
-- term)
local notation "XS" => prodBitEncoding eE (prodBitEncoding NB (liftStBits R H))
local notation "XM" => prodBitEncoding eE (prodBitEncoding NB (prodBitEncoding (liftStBits R H) eSt))

/-- **The state of the first arm of a tensor product as a program**: the permutations of the input and output words
and the top label of the second arm read from the environment at the token before the root. -/
def liftTenLP : Program (E × (ℕ × LiftSt H R.Perms)) (LiftSt H R.Perms) XS (liftStBits R H) :=
  let env : Program (E × (ℕ × LiftSt H R.Perms)) E XS eE := projectFirst _ _
  let tok : Program (E × (ℕ × LiftSt H R.Perms)) ℕ XS NB := (projectFirst _ _).comp (projectSecond _ _)
  let st : Program (E × (ℕ × LiftSt H R.Perms)) (LiftSt H R.Perms) XS (liftStBits R H) :=
    (projectSecond _ _).comp (projectSecond _ _)
  let pg := subP tok (constant _ NB 1)
  ((ofFiniteDomain (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
      (prodBitEncoding permsBits (liftStBits R H)))) (liftStBits R H)
      fun x => liftTenL act (fun _ => x.1) (fun _ => x.2.1) (fun _ _ => x.2.2.1) 1 x.2.2.2)).comp
    ((inPP.comp (env.fanout pg)).fanout ((outPP.comp (env.fanout pg)).fanout
      ((topP.comp (env.fanout (pg.fanout ((projectFirst _ _).comp st)))).fanout st)))

/-- The program of the state of the first arm of a tensor product at the lifts returns `liftTenL`. -/
@[simp] theorem liftTenLP_run (env : E) (p : ℕ) (st : LiftSt H R.Perms) :
    (liftTenLP eE act inPP outPP topP).run (env, (p, st)) =
      liftTenL act (fun q => inPP.run (env, q)) (fun q => outPP.run (env, q)) (fun q ρ => topP.run (env, (q, ρ)))
        p st := by
  simp [liftTenLP, liftTenL]

/-- **The state of the second arm of a composite as a program.** -/
def liftCompRP : Program (E × (ℕ × LiftSt H R.Perms)) (LiftSt H R.Perms) XS (liftStBits R H) :=
  (ofFiniteDomain (liftStBits R H) (liftStBits R H) (liftCompR 0)).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The program of the state of the second arm of a composite at the lifts returns `liftCompR`. -/
@[simp] theorem liftCompRP_run (env : E) (p : ℕ) (st : LiftSt H R.Perms) :
    (liftCompRP (R := R) eE).run (env, (p, st)) = liftCompR p st :=
  rfl

/-- **The state of the first arm of a tensor product in the output-only walk as a program.** -/
def liftTenOP : Program (E × (ℕ × LiftSt H R.Perms)) (LiftSt H R.Perms) XS (liftStBits R H) :=
  let env : Program (E × (ℕ × LiftSt H R.Perms)) E XS eE := projectFirst _ _
  let tok : Program (E × (ℕ × LiftSt H R.Perms)) ℕ XS NB := (projectFirst _ _).comp (projectSecond _ _)
  let st : Program (E × (ℕ × LiftSt H R.Perms)) (LiftSt H R.Perms) XS (liftStBits R H) :=
    (projectSecond _ _).comp (projectSecond _ _)
  ((ofFiniteDomain (prodBitEncoding (liftBits H) (liftStBits R H)) (liftStBits R H)
      fun x => liftTenO (fun _ => x.1) 1 x.2)).comp
    ((outPP.comp (env.fanout (subP tok (constant _ NB 1)))).fanout st)

/-- The program of the state of the first arm of a tensor product in the output-only walk returns `liftTenO`. -/
@[simp] theorem liftTenOP_run (env : E) (p : ℕ) (st : LiftSt H R.Perms) :
    (liftTenOP (R := R) eE outPP).run (env, (p, st)) = liftTenO (fun q => outPP.run (env, q)) p st := by
  simp [liftTenOP, liftTenO]

/-- **The move of the input of the output-only walk of an island core as a program.** -/
def liftMvIP : Program (E × (ℕ × (LiftSt H R.Perms × St))) St XM eSt :=
  let env : Program (E × (ℕ × (LiftSt H R.Perms × St))) E XM eE := projectFirst _ _
  let tok : Program (E × (ℕ × (LiftSt H R.Perms × St))) ℕ XM NB := (projectFirst _ _).comp (projectSecond _ _)
  let st : Program (E × (ℕ × (LiftSt H R.Perms × St))) (LiftSt H R.Perms) XM (liftStBits R H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let σ : Program (E × (ℕ × (LiftSt H R.Perms × St))) St XM eSt :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  mvSP.comp (env.fanout (((projectFirst _ _).comp ((projectSecond _ _).comp st)).fanout
    (((ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) fun x => permLift x.1 x.2).comp
      ((inPP.comp (env.fanout tok)).fanout ((projectFirst _ _).comp st))).fanout σ)))

/-- The program of the input of the output-only walk of an island core returns `liftMvI`. -/
@[simp] theorem liftMvIP_run (env : E) (p : ℕ) (st : LiftSt H R.Perms) (σ : St) :
    (liftMvIP eE eSt inPP mvSP).run (env, (p, (st, σ))) =
      liftMvI (fun q => inPP.run (env, q)) (fun g l τ => mvSP.run (env, (g, (l, τ)))) p st σ :=
  rfl

/-- **The move of the input of the first arm of a tensor product in the output-only walk as a program.** -/
def liftMvOP : Program (E × (ℕ × (LiftSt H R.Perms × St))) St XM eSt :=
  let env : Program (E × (ℕ × (LiftSt H R.Perms × St))) E XM eE := projectFirst _ _
  let tok : Program (E × (ℕ × (LiftSt H R.Perms × St))) ℕ XM NB := (projectFirst _ _).comp (projectSecond _ _)
  let st : Program (E × (ℕ × (LiftSt H R.Perms × St))) (LiftSt H R.Perms) XM (liftStBits R H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let σ : Program (E × (ℕ × (LiftSt H R.Perms × St))) St XM eSt :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let ρ : Program (E × (ℕ × (LiftSt H R.Perms × St))) H XM (liftBits H) := (projectFirst _ _).comp st
  let pg := subP tok (constant _ NB 1)
  let pf := subP (startP.comp (env.fanout pg)) (constant _ NB 1)
  mvSP.comp (env.fanout ((topP.comp (env.fanout (pg.fanout ρ))).fanout
    (((ofFiniteDomain (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H) (liftBits H))) (liftBits H)
      fun x => permLift x.1 (permLift x.2.1 x.2.2)).comp
      ((inPP.comp (env.fanout pf)).fanout ((outPP.comp (env.fanout pg)).fanout ρ))).fanout σ)))

/-- The program of the input of the first arm of a tensor product in the output-only walk returns `liftMvO`. -/
@[simp] theorem liftMvOP_run (env : E) (p : ℕ) (st : LiftSt H R.Perms) (σ : St) :
    (liftMvOP eE eSt startP inPP outPP topP mvSP).run (env, (p, (st, σ))) =
      liftMvO (fun q => startP.run (env, q)) (fun q => inPP.run (env, q)) (fun q => outPP.run (env, q))
        (fun q ρ => topP.run (env, (q, ρ))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) p st σ := by
  simp [liftMvOP, liftMvO]

/-- **A move program that does not read the environment**: the program on the label, the lift and the term, run on the
second component of its input. -/
def envFreeProgram {E X Y : Type} {eE : BitEncoding E} {eX : BitEncoding X} {eY : BitEncoding Y} (p : Program X Y eX eY) :
    Program (E × X) Y (prodBitEncoding eE eX) eY :=
  p.comp (projectSecond _ _)

/-- A program run beside an environment ignores the environment. -/
@[simp] theorem envFreeProgram_run {E X Y : Type} {eE : BitEncoding E} {eX : BitEncoding X} {eY : BitEncoding Y}
    (p : Program X Y eX eY) (e : E) (x : X) : (envFreeProgram (eE := eE) p).run (e, x) = p.run x :=
  rfl

/-- A move program that does not read the environment is a move program on the environment and its input. -/
instance envFreeCoe {E X Y : Type} {eE : BitEncoding E} {eX : BitEncoding X} {eY : BitEncoding Y} :
    Coe (Program X Y eX eY) (Program (E × X) Y (prodBitEncoding eE eX) eY) :=
  ⟨envFreeProgram⟩

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
