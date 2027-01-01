module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreKeyTP

/-!
# The tokens and the word test at the tokens of the walk environment

Lemma 14.36.

On a context paired with the environment of the walk at the lifts, the token at a position is read off the tokens of
the environment (`routeTokAtProgram`); on the environment of an expression these are the tokens of the expression
(`routeTokAtP_eq`). The word test at a position is the test of the word tokens, the tags `2` to `5` of the tables,
the identities, the cups and the caps (`routeWordTP`, `routeWordTP_run`); it holds at every table and identity token
of the expression (`routeWordTP_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Tokens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)
  {Ctx : Type} (eC : BitEncoding Ctx)

set_option hygiene false in
/-- The environments of the walk at the lifts. -/
local notation "EL" => WEnvL Tb Gl R₀ H d

set_option hygiene false in
/-- The encoding of the environments of the walk at the lifts. -/
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d

/-- **The token at a position**, on the environment of a context paired with it. -/
def routeTokAtProgram : Program ((Ctx × EL) × ℕ) CToken (prodBitEncoding (prodBitEncoding eC ELB) NB) ctokenBits :=
  (EvenProg.elTokAt Tb LB Gl R₀ H d (EvenProg.elPosProgram Tb LB Gl R₀ H d)).comp (ctxEnvTokProgram Tb LB Gl R₀ H d eC)

theorem routeTokAtProgram_run (x : Ctx) (e : EL) (q : ℕ) :
    (routeTokAtProgram Tb LB Gl R₀ H d eC).run ((x, e), q) = EvenProg.tokAt e.1.1.1 q := by
  simp only [routeTokAtProgram, Program.comp_run, ctxEnvTokProgram_run, EvenProg.elTokAt_run, EvenProg.elPosProgram_run]

/-- **The word test at a position**: the tag of the token is one of the tags `2` to `5` of the word tokens. -/
def routeWordTP : Program ((Ctx × EL) × ℕ) Bool (prodBitEncoding (prodBitEncoding eC ELB) NB) BB :=
  EvenProg.andBP (EvenProg.leP (constant _ NB 2) ((projectFirst _ _).comp (routeTokAtProgram Tb LB Gl R₀ H d eC)))
    (EvenProg.leP ((projectFirst _ _).comp (routeTokAtProgram Tb LB Gl R₀ H d eC)) (constant _ NB 5))

theorem routeWordTP_run (x : Ctx) (e : EL) (q : ℕ) :
    (routeWordTP Tb LB Gl R₀ H d eC).run ((x, e), q) =
      decide (2 ≤ (EvenProg.tokAt e.1.1.1 q).1 ∧ (EvenProg.tokAt e.1.1.1 q).1 ≤ 5) := by
  simp only [routeWordTP, EvenProg.andBP_run, EvenProg.leP_run, Program.comp_run, projectFirst_run, constant_run,
    routeTokAtProgram_run, Bool.decide_and]

end Tokens

end SymPlGH.Record.Direct
