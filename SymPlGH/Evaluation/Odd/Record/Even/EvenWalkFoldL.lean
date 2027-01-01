module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkFold

/-!
# The walk at the lifts as a bounded fold

See Section 12. As `walkFoldP` for the walk at the twists, the walk at the lifts of the letters runs its
step (`walkStepPLC`, with columns of any kind) a fixed number of times, given as a list of units (the fuel), by a
threaded fold with a size cap (`walkFoldPLC`). Where every state reached fits the cap, the fold is the step of the walk
at the lifts iterated as often as the fuel is long (`walkFoldPLC_run`). With the columns of entries this is the walk at
the lifts of the row evaluator (`walkFoldPL`, `walkFoldPL_run`).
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

section Columns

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

-- the step program at the lifts with all its data
local notation "SPLC" => walkStepPLC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
  islandColP tkP drP ctProgram compCP tensCP noneC

/-- The step of the fold at the lifts: the step of the walk at the lifts, the unit of fuel ignored. -/
def walkFoldStepPLC : Program ((E × WgStC (LiftSt H R.Perms) St Col) × Unit) (E × WgStC (LiftSt H R.Perms) St Col)
    (prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)) unitBitEncoding)
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)) :=
  (SPLC).comp (projectFirst _ _)

/-- **The walk at the lifts as a bounded fold over its fuel**, with columns of any kind. -/
def walkFoldPLC (reset : E × WgStC (LiftSt H R.Perms) St Col) (C e : ℕ) :
    Program ((E × WgStC (LiftSt H R.Perms) St Col) × List Unit) (E × WgStC (LiftSt H R.Perms) St Col)
      (prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)) (listBitEncoding unitBitEncoding))
      (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)) :=
  boundedFold (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)) unitBitEncoding
    (walkFoldStepPLC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
      ctProgram compCP tensCP noneC) reset C e

/-- The step of the walk at the lifts at an environment, for the functions computed by the programs. -/
def wStepLEC (env : E) : WgStC (LiftSt H R.Perms) St Col → WgStC (LiftSt H R.Perms) St Col :=
  fun st => ((SPLC).run (env, st)).2

/-- The step program of the walk at the lifts with columns of any kind keeps the environment and runs the evaluated
step. -/
theorem walkStepPLC_run_env (env : E) (st : WgStC (LiftSt H R.Perms) St Col) :
    (SPLC).run (env, st) = (env, wStepLEC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP
      leafOP islandColP tkP drP ctProgram compCP tensCP noneC env st) := by
  rw [wStepLEC, walkStepPLC_run]

/-- Folding the step of the walk at the lifts with columns of any kind over `n` units iterates the evaluated step `n`
times. -/
theorem walkFoldLC_foldl : ∀ (us : List Unit) (env : E) (st : WgStC (LiftSt H R.Perms) St Col),
    us.foldl (fun s u => (walkFoldStepPLC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP
        leafOP islandColP tkP drP ctProgram compCP tensCP noneC).run (s, u)) (env, st) =
      (env, (wStepLEC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
        drP ctProgram compCP tensCP noneC env)^[us.length] st)
  | [], _, _ => rfl
  | u :: us, env, st => by
      rw [List.foldl_cons]
      show us.foldl _ ((SPLC).run (env, st)) = _
      rw [walkStepPLC_run_env, walkFoldLC_foldl us env, List.length_cons, Function.iterate_succ_apply]

/-- **Where every state reached fits the cap, the bounded fold at the lifts iterates the step of the walk at the
lifts** as often as the fuel is long, with columns of any kind. -/
theorem walkFoldPLC_run (reset : E × WgStC (LiftSt H R.Perms) St Col) (C e : ℕ) (env : E)
    (st : WgStC (LiftSt H R.Perms) St Col) (us : List Unit)
    (hbound : ∀ k, k ≤ us.length →
      (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC)).size
          (env, (wStepLEC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
            drP ctProgram compCP tensCP noneC env)^[k] st) ≤
        C * ((prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt eC))
          (listBitEncoding unitBitEncoding)).size ((env, st), us) + 1) ^ e) :
    (walkFoldPLC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        compCP tensCP noneC reset C e).run ((env, st), us) =
      (env, (wStepLEC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
        ctProgram compCP tensCP noneC env)^[us.length] st) := by
  unfold walkFoldPLC
  rw [boundedFold_run _ _ _ _ _ _ _ _ ?_]
  · exact walkFoldLC_foldl eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
      tkP drP ctProgram compCP tensCP noneC us env st
  · intro consumed remaining hsplit
    have hk : consumed.length ≤ us.length := by rw [hsplit, List.length_append]; omega
    have e1 : stateAfter (walkFoldStepPLC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP
        leafOP islandColP tkP drP ctProgram compCP tensCP noneC).run (env, st) consumed =
        (env, (wStepLEC eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
          drP ctProgram compCP tensCP noneC env)^[consumed.length] st) :=
      walkFoldLC_foldl eSt eC eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
        drP ctProgram compCP tensCP noneC consumed env st
    rw [e1]
    exact hbound _ hk

end Columns

section Entries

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

-- the step program at the lifts with all its data
local notation "SPL" => walkStepPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
  islandColP tkP drP ctProgram

/-- **The walk at the lifts as a bounded fold over its fuel.** -/
def walkFoldPL (reset : E × WgSt (LiftSt H R.Perms) St T) (C e : ℕ) :
    Program ((E × WgSt (LiftSt H R.Perms) St T) × List Unit) (E × WgSt (LiftSt H R.Perms) St T)
      (prodBitEncoding (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)) (listBitEncoding unitBitEncoding))
      (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)) :=
  walkFoldPLC eSt (colBits T LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
    drP ctProgram (compColProgram T LB) (tensColProgram T LB) (noneCol T) reset C e

/-- The step of the walk at the lifts at an environment, for the functions computed by the programs. -/
def wStepLE (env : E) : WgSt (LiftSt H R.Perms) St T → WgSt (LiftSt H R.Perms) St T :=
  fun st => ((SPL).run (env, st)).2

/-- The step program of the walk at the lifts keeps the environment and runs the evaluated step. -/
theorem walkStepPL_run_env (env : E) (st : WgSt (LiftSt H R.Perms) St T) :
    (SPL).run (env, st) = (env, wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
      islandColP tkP drP ctProgram env st) := by
  rw [wStepLE, walkStepPL_run]

/-- **Where every state reached fits the cap, the bounded fold at the lifts iterates the step of the walk at the
lifts** as often as the fuel is long. -/
theorem walkFoldPL_run (reset : E × WgSt (LiftSt H R.Perms) St T) (C e : ℕ) (env : E)
    (st : WgSt (LiftSt H R.Perms) St T) (us : List Unit)
    (hbound : ∀ k, k ≤ us.length →
      (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)).size
          (env, (wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
            drP ctProgram env)^[k] st) ≤
        C * ((prodBitEncoding (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB))
          (listBitEncoding unitBitEncoding)).size ((env, st), us) + 1) ^ e) :
    (walkFoldPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset C e).run ((env, st), us) =
      (env, (wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
        ctProgram env)^[us.length] st) :=
  walkFoldPLC_run eSt (colBits T LB) eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP
    tkP drP ctProgram (compColProgram T LB) (tensColProgram T LB) (noneCol T) reset C e env st us hbound

end Entries

end SymPlGH.Evaluation.Odd.Record.EvenProg
