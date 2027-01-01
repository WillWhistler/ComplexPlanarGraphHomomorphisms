module

public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.Route.RouteTypedOracle

/-!
# The split listing of a strip table and its unsplit form

Lemma 14.37. At a strip table the listed value of the
route is split, `.cat (.cat (.ref n 0 b₁) (.lit [])) (.cat (.ref n 0 o) (.lit []))`. An empty explicit word reads no
letter and is typed, so the split listing reads the letters of, and is typed exactly where, the listing with the second
part a reference is (`decoSelLetters_split`, `typedSelL_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Split

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **The split listing is typed exactly where the listing with a reference as its second part is.** -/
theorem typedSelL_split (a y : DecoSel R₀ ℕ) (ls : List H) :
    TypedSelL T lo st tw P (.cat a (.cat y (.lit []))) ls ↔ TypedSelL T lo st tw P (.cat a y) ls := by
  simp [TypedSelL]

end Split

end SymPlGH.Record.Direct
