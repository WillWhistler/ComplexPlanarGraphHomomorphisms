module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkFoldL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeWalkL

/-!
# The probe walk at the lifts as a program

Lemma 14.37, read in the labelled frame of
Lemmas 13.25 and 14.24. The step of the walk at the lifts with columns of any kind (`walkStepPLC`), at the
columns of the probe walk with the programs of their composite and tensor steps (`pCompCP`, `pTensCP`), is a program of
the probe walk at the lifts (`pStepPL`): where the island test is false and the output-only blocks and the island
columns give nothing, it is the step `pStepL` of the probe walk at the lifts for the functions computed by its programs
(`pStepPL_run`). Its bounded fold over the fuel (`pFoldPL`) iterates that step where every state reached fits the cap
(`pFoldPL_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct (liftBits)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section ProbeL

variable {H : Type} [Group H] [Fintype H] {St : Type} [Inhabited St] (eSt : BitEncoding St)
  (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (PC P) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBitsC eSt (pcBits P LB)))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (PC P)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (pcBits P LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt)

/-- **One step of the probe walk at the lifts as a program**: the step of the walk at the lifts at the columns of the
probe walk. -/
def pStepPL : Program (E × WgStC (LiftSt H R.Perms) St (PC P)) (E × WgStC (LiftSt H R.Perms) St (PC P))
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB)))
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB))) :=
  walkStepPLC eSt (pcBits P LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
    drP ctProgram (pCompCP P LB) (pTensCP P LB) (PCol.col fun _ => none)

/-- The probe walk at the lifts for the functions computed by the programs at an environment. -/
local notation "PSL" env => pStepL act P (StripVal P) (applyVal P) (fun p => tagP.run (env, p))
  (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => inPP.run (env, p))
  (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ))) (fun p => occP.run (env, p))
  (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) (fun σ n => tkP.run (env, (σ, n)))
  (fun σ n => drP.run (env, (σ, n))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b))

/-- **The program of the probe walk at the lifts is the step of the probe walk at the lifts** for the functions
computed by its programs, where the island test is false and the output-only blocks and the island columns give
nothing. -/
theorem pStepPL_run (env : E) (hisl : ∀ p, islP.run (env, p) = false)
    (hlo : ∀ fr : WFrame (LiftSt H R.Perms) St, leafOP.run (env, fr) = (PCol.col fun _ => none, fr.2.2.2.2.2, 0))
    (hic : ∀ x, islandColP.run (env, x) = PCol.col fun _ => none) (st : WgStC (LiftSt H R.Perms) St (PC P)) :
    (pStepPL eSt P LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
      ctProgram).run (env, st) = (env, (PSL env) st) := by
  rw [pStepPL, walkStepPLC_run]
  simp only [pStepL, pCompCP_run, pTensCP_run, hisl, hlo, hic]

/-- The step of the probe walk at the lifts at an environment is the step of `walkStepPLC` there. -/
theorem wStepLEC_probe (env : E) (hisl : ∀ p, islP.run (env, p) = false)
    (hlo : ∀ fr : WFrame (LiftSt H R.Perms) St, leafOP.run (env, fr) = (PCol.col fun _ => none, fr.2.2.2.2.2, 0))
    (hic : ∀ x, islandColP.run (env, x) = PCol.col fun _ => none) :
    wStepLEC eSt (pcBits P LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
      drP ctProgram (pCompCP P LB) (pTensCP P LB) (PCol.col fun _ => none) env = PSL env := by
  funext st
  exact congrArg Prod.snd
    (pStepPL_run eSt P LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
      env hisl hlo hic st)

/-- **The probe walk at the lifts as a bounded fold over its fuel.** -/
def pFoldPL (reset : E × WgStC (LiftSt H R.Perms) St (PC P)) (C ex : ℕ) :
    Program ((E × WgStC (LiftSt H R.Perms) St (PC P)) × List Unit) (E × WgStC (LiftSt H R.Perms) St (PC P))
      (prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB)))
        (listBitEncoding unitBitEncoding))
      (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB))) :=
  walkFoldPLC eSt (pcBits P LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
    drP ctProgram (pCompCP P LB) (pTensCP P LB) (PCol.col fun _ => none) reset C ex

/-- **Where every state reached fits the cap, the bounded fold of the probe walk at the lifts iterates its step** as
often as the fuel is long. -/
theorem pFoldPL_run (reset : E × WgStC (LiftSt H R.Perms) St (PC P)) (C ex : ℕ) (env : E)
    (hisl : ∀ p, islP.run (env, p) = false)
    (hlo : ∀ fr : WFrame (LiftSt H R.Perms) St, leafOP.run (env, fr) = (PCol.col fun _ => none, fr.2.2.2.2.2, 0))
    (hic : ∀ x, islandColP.run (env, x) = PCol.col fun _ => none) (st : WgStC (LiftSt H R.Perms) St (PC P))
    (us : List Unit)
    (hbound : ∀ k, k ≤ us.length →
      (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB))).size (env, (PSL env)^[k] st) ≤
        C * ((prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB)))
          (listBitEncoding unitBitEncoding)).size ((env, st), us) + 1) ^ ex) :
    (pFoldPL eSt P LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset C ex).run ((env, st), us) = (env, (PSL env)^[us.length] st) := by
  have e := wStepLEC_probe eSt P LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram env hisl hlo hic
  have h := walkFoldPLC_run eSt (pcBits P LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
    islandColP tkP drP ctProgram (pCompCP P LB) (pTensCP P LB) (PCol.col fun _ => none) reset C ex env st us
    (by rw [e]; exact hbound)
  rw [e] at h
  exact h

end ProbeL

end SymPlGH.Evaluation.Odd.Record.EvenProg
