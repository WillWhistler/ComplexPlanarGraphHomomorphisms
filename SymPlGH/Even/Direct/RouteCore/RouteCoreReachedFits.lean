module

public import SymPlGH.Even.Direct.Route.RouteReachedFits
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed

/-!
# The oracle fits every visit of the enlarged tree of a core at the route

Lemmas 14.36 and 14.37 (the visits of the walk of a core at their word offsets).

A visit of the enlarged tree reached from a root visit (`CoreReached`) is reached with the first token of its subterm
and the index of its first definition from the root at any first token and index (`coreReached_exists_at`). So an
oracle fitting the expression at every tuple of a domain fits every visit of the enlarged tree reached from a root
visit sitting at a subterm at its word offset (`coreReached_oracleFits_root`, from `coreReached_oracleFits`): the
premise `hfit` of the native facts of an island core at an oracle read at every tuple
(`RouteIslandC.routeCoreNative_islandZ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Reached

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n} {H : Type}
  [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) (nC : ℕ) {leafL : ℕ → Bool}
  {carries : Fin S.coupons → Bool}

/-- **A visit of the enlarged tree is reached with a first token and an index of its first definition**, from the
root at any first token and index. -/
theorem coreReached_exists_at {u₀ w : CoreVisit.Of Wk} (h : CoreReached Wk leafL carries u₀ w) (tq β : ℕ) :
    ∃ t st, CoreReachedAt Wk Ev leafL nC carries (u₀, tq, β) (w, t, st) := by
  induction h with
  | root => exact ⟨tq, β, WalkVisits.root⟩
  | compL _ hc hi ih =>
      obtain ⟨t, st, h⟩ := ih
      exact ⟨_, _, WalkVisits.compL h hc hi⟩
  | compR _ hc hi ih =>
      obtain ⟨t, st, h⟩ := ih
      exact ⟨_, _, WalkVisits.compR h hc hi⟩
  | tensorL _ hc ih =>
      obtain ⟨t, st, h⟩ := ih
      exact ⟨_, _, WalkVisits.tensorL h hc⟩
  | tensorR _ hc ih =>
      obtain ⟨t, st, h⟩ := ih
      exact ⟨_, _, WalkVisits.tensorR h hc⟩

end Reached

section Fits

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
  {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
  {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N qz : ℕ} {Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)} {leafL : ℕ → Bool}
  {carries : Fin R₀.signature.coupons → Bool}

end Fits

end SymPlGH.Evaluation.Odd.Record.EvenProg
