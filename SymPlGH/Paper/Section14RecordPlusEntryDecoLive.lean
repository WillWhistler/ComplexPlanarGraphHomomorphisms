module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryAt

/-!
# The names forced at the turn slots of `D⁺` (Section 14.10, Lemma 14.47 with (NR1), (NR2); Lemma 14.37)

The walk of an entry sums over the labellings of the closed expansion that agree with the tuple at the coordinates of
its variables and with the oracle at the turn coordinates of its word nodes. Its value is the marginal of the record
when the oracle names, at every turn slot, the slot that every live labelling carries there (`TurnsForced`, the field
`hlive` of `EntryEvalFacts`), when some consistent labelling agreeing with the tuple agrees with the oracle
(`TurnsReached`, the field `hdef`), and when the tuple and the turns determine a consistent labelling
(`TurnsDetermine`, the field `huniq`). These are the facts of the decorations on `D⁺`: the name of a letter at an
occurrence is the label at the start of its run moved by the lists of the second arms of the tensor products whose
first arms the run enters on its way (`outSel`, `topLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S) (ws : WordProgram) (wp : CExpr S → List ℕ)
  (A : SelAlg R) (tw : ℕ → A.Sel) (c : CExpr S) (e : OExpr S [] []) (ps : List ℕ)
  (Cons : Expr.Labels R.Perms readers e → Prop) (rec : Expr.Labels R.Perms readers e → L.K)

/-- **The oracle names the forced slots** (`hlive`): every consistent labelling agreeing with the tuple `z` at the
coordinates of the variables, of nonzero record, agrees with the turns of the oracle at the turn coordinates. -/
def TurnsForced (z : Fin ps.length → Fin d) : Prop :=
  ∀ ℓ, Cons ℓ → Agrees code hrL e ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
    Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0)

/-- **The oracle is reached** (`hdef`): some consistent labelling agrees with the tuple `z` and with the turns of the
oracle. -/
def TurnsReached (z : Fin ps.length → Fin d) : Prop :=
  ∃ ℓ, Cons ℓ ∧ Agrees code hrL e ℓ ps (List.ofFn z) ∧
    Agrees code hrL e ℓ (wordCoords ws X wp c) (oracleTurns hr A tw c 0)

/-- **The tuple and the turns determine a consistent labelling** (`huniq`). -/
def TurnsDetermine : Prop :=
  ∀ (ℓ ℓ' : Expr.Labels R.Perms readers e) (y τ : List (Fin d)), Cons ℓ → Cons ℓ' →
    Agrees code hrL e ℓ ps y → Agrees code hrL e ℓ' ps y → Agrees code hrL e ℓ (wordCoords ws X wp c) τ →
    Agrees code hrL e ℓ' (wordCoords ws X wp c) τ → ℓ = ℓ'

end SymPlGH.Paper.Section14Record
