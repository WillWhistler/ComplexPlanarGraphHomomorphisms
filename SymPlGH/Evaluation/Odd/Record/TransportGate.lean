module

public import SymPlGH.Evaluation.Odd.Record.StateTransportFold
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.Compile.CompileForced

/-!
# The gate of the bent transport at one letter

Lemma 14.37 (the bent disk T := (I_L' (x) t (x) I_(L^v)) (D (x) I_(L^v)) (I_P (x)
coev_L) : P -> L' Y L^v; a transport with its current arguments read at two bounded ends is of
this form, with W^v bent out and the incoming N leg restricted at its own position), with Lemmas 13.25 and 14.36.

The letters passed by a current are read relative to the current on their right (`lo M x`, Lemma 13.25), and the
genuine dual of a letter read at `M` is read at the current after the letter, on its left (`lo (tr x M) xᵛ`). The
transport of a current `N` through a word `Y` is bent along its travelling word: the cup of `Yᵛ` beside the current,
then the transport, from the one bounded port `[N]` to `Yᵛ N' Y`. Read from the current inward, one letter `y` at a time
(the word `Y` from its right end), it is the word subdivision (Lemma 14.37) whose port is the current and whose gate at
`y` is `trGate y N : [N] → [yᵛ, tr y N, y]`: the cup `cupG N y` of the dual letter beside the current, then the
transport of the current through the letter. The gates are forced (`forced_trGate`), so a consistent gate has the top
label `1` (`topLabel_trGate`). At a letter map ignoring the current the cup is the cup of the dual letter (`dualCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter Word dualLetter transportLeafS castTarget OExpr Forced)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Gate

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y])

/-- **The gate of the bent transport at a letter** (Lemma 14.37): the cup of the dual letter beside the current, then
the transport of the current through the letter, from `[N]` to `[yᵛ, tr y N, y]`. -/
def trGate (y : Letter) (N : ℕ) :
    Expr R.signature [cl N] ([lo (tr y N) (dualLetter y)] ++ ([cl (tr y N)] ++ [lo N y])) :=
  Expr.comp (u := [] ++ [cl N]) (v := [lo (tr y N) (dualLetter y), lo N y] ++ [cl N])
    (w := [lo (tr y N) (dualLetter y)] ++ [cl (tr y N), lo N y])
    (Expr.tensor (cupG N y) (Expr.id [cl N]))
    (Expr.tensor (u := [lo (tr y N) (dualLetter y)]) (v := [lo (tr y N) (dualLetter y)]) (u' := [lo N y, cl N])
      (v' := [cl (tr y N), lo N y]) (Expr.id [lo (tr y N) (dualLetter y)]) (transportLeafS lo cl tr tp tin tout y N))

variable {lo cl tr tp tin tout cupG}

/-- **A gate is forced** when the cups are and the letter transport of its letter is a natural coupon. -/
theorem forced_trGate {laws : R.Laws} (hFcup : ∀ N y, Forced R laws (cupG N y)) {y : Letter} {N : ℕ}
    (hy : R.NaturalCoupon laws (tp y N)) : Forced R laws (trGate lo cl tr tp tin tout cupG y N) :=
  ⟨⟨hFcup N y, trivial⟩, ⟨trivial, forced_transportLeafS hy⟩⟩

/-- **A consistent gate has the top label `1`** when the letter transport of its letter is a natural coupon. -/
theorem topLabel_trGate {laws : R.Laws} (hFcup : ∀ N y, Forced R laws (cupG N y)) {y : Letter} {N : ℕ}
    (hy : R.NaturalCoupon laws (tp y N))
    (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y N))
    (hc : R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y N) ℓg) :
    R.topLabel (trGate lo cl tr tp tin tout cupG y N) ℓg = 1 :=
  topLabel_forced _ ℓg (forced_trGate hFcup hy) hc

end Gate

section Dual

variable (lo₀ : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo₀ a, lo₀ (dualLetter a)])

/-- With constant lowering, the words of a dual cup are the dual letter followed by the letter. -/
theorem dualCup_words (y : Letter) :
    [lo₀ (dualLetter y), lo₀ (dualLetter (dualLetter y))] = [lo₀ (dualLetter y), lo₀ y] := by
  simp [dualLetter]

/-- **The cup of the dual letter**, from `[]` to `[yᵛ, y]`: the cup of the gate at a letter map ignoring the current. -/
def dualCup (y : Letter) : OExpr R.signature [] [lo₀ (dualLetter y), lo₀ y] :=
  castTarget (dualCup_words lo₀ y) (letterCup (dualLetter y))

end Dual

end SymPlGH.Evaluation.Odd.Record
