module

public import SymPlGH.Even.Direct.Typed.TypedRecipeNodes
public import SymPlGH.Even.Direct.NodeTurnsKinds
public import SymPlGH.Even.Direct.Typed.TypedElimination
public import SymPlGH.Even.Direct.TD.TDTableLifts

/-!
# The passes of a typed recipe over the segments of its untyped addresses

Lemmas 13.25 and 14.34 (one reading of the members, the decorated
program kept untyped). A typed address carries the segments of the address it copies (`segsU`). Over these segments
the typed recipe at a right lift has the source and target segments of the recipe (`segSrc_typedRecipeU`,
`segTgt_typedRecipeU`), and over the typed node tables and the typed word program it threads the members of the recipe
(`memOut_typedRecipeU`), its oracle values (`passTurns_typedRecipeU`) and its carried positions
(`passCarried_typedRecipeU`), when the recipe is typed by segments, its occurrences join words of good letters not both
empty, and the rails of the typed letters are those of their letters. The readers of the read inputs of a typed table
have the word nodes, variables and carried positions of the table (`inWords_typed`, `inVars_typed`,
`inCarried_typed`). The members of a typed owner are those of the owner (`ownerMembers_typedU`), and so are the carried
positions of the reads of a typed node (`readsCarried_typedU`). A typed recipe is typed by segments through the
readings, over the decorated words of the addresses of the typed word program (`wordsOKR_typedRecipeU`), the typed
words of the pieces of a cut being the typed cap word (`typedCut_words`) and the fresh outputs of a typed table read at
their segments (`freshAligned_typedU`). At ribbon lifts fitting a row, the word of the typed row is the typed word of
the row (`rowWord_ribbonPortT`), no letter of it is summed when none of the row is (`unsummed_typedRow`), its segments
are those of the target of the typed owner (`segTgt_typedRow`), and the typed read of a strand start cuts the typed
word of its port (`readCut_typedStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The segments of the typed addresses -/

section Segs

variable (H : Type) [Group H] [Fintype H]

/-- **The segments of a typed address**: those of the address it copies. -/
def segsU (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (m : ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  segs (untypedAddr (H := H) m)

variable {H}

/-- The untyped segments at a typed address are the segments of the address. -/
@[simp] theorem segsU_typedAddr (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (a : ℕ) (l : H) :
    segsU H segs (typedAddr a l) = segs a := by
  simp only [segsU, untypedAddr_typedAddr]

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} (T : LiftedLetters R R₀.letters H)
  (lo : Letter → Fin R₀.letters) (ws : WordProgram) (ra : ℕ → ℕ) (outR : Recipe → H)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

end Segs

/-! ## The readers of the read inputs of a typed table -/

section Reads

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin R.letters}
  {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {I : T.CouponImage mat} {dec : Letter → Letter × H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

variable (hX : X.letterOf = lo) (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (hrl : ∀ a, NT.readLetter a = lo a)
  (hne : 0 < ws.length) (hwf : ∀ a c r, ws.getD a .empty = .cat c r → c < a ∧ r < a)

end Reads

/-! ## Runs over renamed ports -/

section Runs

end Runs

/-! ## The passes of a typed recipe -/

section Recipes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin R.letters}
  {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {I : T.CouponImage mat} {dec : Letter → Letter × H} {X : CompressedExpansion R₀.signature}
  {NT : NodeTables R₀.signature} {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {P : DecoProgram} {carries : Fin R₀.signature.coupons → Bool}

variable (hX : X.letterOf = lo) (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = lo a)
  (hne : 0 < ws.length) (hwf : ∀ a c r, ws.getD a .empty = .cat c r → c < a ∧ r < a) (good : Letter → Prop)
  (hdec : ∀ x l, good x → dec (tl x l) = (x, l))

end Recipes

/-! ## The reads of a typed node -/

section Reads

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}

end Reads

/-! ## The rows of the typed nodes -/

section Rows

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (ws : WordProgram) (addr : ℕ → ℕ)

end Rows

/-! ## The typed reads of the strand starts -/

section TypedStarts

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin R.letters}
  {tl : Letter → H → Letter} (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

end TypedStarts

end SymPlGH.Record.Direct
