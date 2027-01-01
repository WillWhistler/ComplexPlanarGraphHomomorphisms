module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgram

/-!
# The walk as a bounded fold

See Section 14. The walk runs its step a fixed number of times, given as a list of units (the fuel),
by a threaded fold with a size cap (`walkFoldP`). Where every state reached fits the cap, the fold is the step
iterated as often as the fuel is long (`walkFoldP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) {E : Type} (eE : BitEncoding E)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (topP : Program (E × ℕ) R.Perms (prodBitEncoding eE NB) permsBits)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (leafRP leafOP : Program (E × WFr R) (WRs (R := R) T) (prodBitEncoding eE (wfrBits R)) (wrsBits (R := R) T LB))
  (islandColP : Program (E × (WFr R × List (Tok R))) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wfrBits R) (termBits R))) (colBits T LB))
  (tkP drP : Program (E × (List (Tok R) × ℕ)) (List (Tok R)) (prodBitEncoding eE (prodBitEncoding (termBits R) NB))
    (termBits R))

/-- The step of the fold: the step of the walk, the unit of fuel ignored. -/
def walkFoldStepProgram : Program ((E × WSt (R := R) T) × Unit) (E × WSt (R := R) T)
    (prodBitEncoding (prodBitEncoding eE (wstBits (R := R) T LB)) unitBitEncoding)
    (prodBitEncoding eE (wstBits (R := R) T LB)) :=
  (walkStepP T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).comp (projectFirst _ _)

/-- **The walk as a bounded fold over its fuel.** -/
def walkFoldP (reset : E × WSt (R := R) T) (C e : ℕ) :
    Program ((E × WSt (R := R) T) × List Unit) (E × WSt (R := R) T)
      (prodBitEncoding (prodBitEncoding eE (wstBits (R := R) T LB)) (listBitEncoding unitBitEncoding))
      (prodBitEncoding eE (wstBits (R := R) T LB)) :=
  boundedFold (prodBitEncoding eE (wstBits (R := R) T LB)) unitBitEncoding
    (walkFoldStepProgram T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP) reset C e

/-- One step of the fold of the walk runs the step program of the walk. -/
theorem walkFoldStepProgram_run (x : E × WSt (R := R) T) (u : Unit) :
    (walkFoldStepProgram T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run (x, u) =
      (walkStepP T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP).run x := rfl

/-- Folding the step of the walk over `n` units keeps the environment and iterates the step of the walk `n` times. -/
theorem walkFold_foldl : ∀ (us : List Unit) (env : E) (st : WSt (R := R) T),
    us.foldl (fun s u => (walkFoldStepProgram T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP
        drP).run (s, u)) (env, st) =
      (env, (wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env)^[us.length] st)
  | [], _, _ => rfl
  | u :: us, env, st => by
      rw [List.foldl_cons, walkFoldStepProgram_run, walkStepP_run, walkFold_foldl us env, List.length_cons,
        Function.iterate_succ_apply]

/-- **Where every state reached fits the cap, the bounded fold iterates the step of the walk** as often as the fuel
is long. -/
theorem walkFoldP_run (reset : E × WSt (R := R) T) (C e : ℕ) (env : E) (st : WSt (R := R) T) (us : List Unit)
    (hbound : ∀ k, k ≤ us.length →
      (prodBitEncoding eE (wstBits (R := R) T LB)).size
          (env, (wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env)^[k] st) ≤
        C * ((prodBitEncoding (prodBitEncoding eE (wstBits (R := R) T LB)) (listBitEncoding unitBitEncoding)).size
          ((env, st), us) + 1) ^ e) :
    (walkFoldP T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP reset C e).run
        ((env, st), us) =
      (env, (wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env)^[us.length] st) := by
  unfold walkFoldP
  rw [boundedFold_run _ _ _ _ _ _ _ _ ?_]
  · exact walkFold_foldl T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP us env st
  · intro consumed remaining hsplit
    have hk : consumed.length ≤ us.length := by rw [hsplit, List.length_append]; omega
    have e1 : stateAfter (walkFoldStepProgram T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP
        drP).run (env, st) consumed =
        (env, (wStepE T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP env)^[consumed.length]
          st) :=
      walkFold_foldl T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP consumed env st
    rw [e1]
    exact hbound _ hk

end SymPlGH.Evaluation.Odd.Record.EvenProg
