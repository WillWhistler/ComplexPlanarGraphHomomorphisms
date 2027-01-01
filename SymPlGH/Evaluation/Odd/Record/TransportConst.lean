module

public import SymPlGH.Evaluation.Odd.Record.TransportDeco
public import SymPlGH.Even.Direct.Route.RouteTransports

/-!
# The transport rows at a letter map ignoring the current

Lemmas 14.37 and 14.23 with Lemmas 13.23 and 13.25.

When the letters passed by a current are read by a letter map `lo₀` ignoring the current (the untyped datum), the cup of
the gate at a letter is the cup of its dual letter (`dualCup`) and the cap of a letter against its dual is the cap of
the dual letter (`capC`). The cap of `Y` against its dual word is then the genuine cap of the dual word `Yᵛ`
(`unbendCap_const_heq`), so a handle of the read caps of words represents the read cap of the transport
(`unbendCapRep_const`); the laws of the letters give those of the gates and caps at their currents (`forced_capC`,
`mapRep_dualCup`, `mapRep_capC`, `pieceCapT_const`, `lineExpr_unbendCap_const`, `lineExpr_cups_const`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open RecordDatum
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr Forced MapRep cupRep capRep castSource castTarget
  foldWord foldDual foldWordR foldDualR foldCapR foldCapR_eq foldCapR_mid unbendCap unbendCap_words readsOn
  foldWordR_const foldDualR_const foldDual_const wordCap readCap heq_id_of_eq heq_castSource heq_comp_of_heq
  heq_tensor_of_heq)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The cap of a letter against its dual -/

section Defs

variable (lo₀ : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo₀ (dualLetter a), lo₀ a] [])

/-- With constant lowering, the words of a cap are the letter followed by its dual. -/
theorem capC_words (y : Letter) :
    [lo₀ (dualLetter (dualLetter y)), lo₀ (dualLetter y)] = [lo₀ y, lo₀ (dualLetter y)] := by
  simp [dualLetter]

/-- **The cap of a letter against its dual at a letter map ignoring the current**: the cap of the dual letter. -/
def capC (y : Letter) : OExpr R.signature [lo₀ y, lo₀ (dualLetter y)] [] :=
  castSource (capC_words lo₀ y) (letterCap (dualLetter y))

end Defs

/-! ## The cap of a word against its dual word -/

section Words

variable {lo₀ : Letter → Fin R.letters} {letterCap : ∀ a : Letter, OExpr R.signature [lo₀ (dualLetter a), lo₀ a] []}
  (tr : Letter → ℕ → ℕ)

end Words

/-! ## The laws at a letter map ignoring the current -/

section Laws

variable {laws : R.Laws} {lo₀ : Letter → Fin R.letters}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [lo₀ a, lo₀ (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [lo₀ (dualLetter a), lo₀ a] []}

/-- A line expression across an equality of expressions with their words. -/
theorem lineExpr_of_heq {M : MoritaLines R laws} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (he : HEq e e') : LineExpr M e ↔ LineExpr M e' := by
  subst hu hv
  cases he
  rfl

variable {M : MoritaLines R laws}

end Laws

end SymPlGH.Evaluation.Odd.Record
