module

public import SymPlGH.Even.Direct.IslandConn
public import SymPlGH.Even.Direct.SlotsLinks

/-!
# The turn slots of the island owners follow their outputs

Lemma 14.34 (the turn-slot clause), Lemma 14.37. The coupons of an island owner are occurrences,
decoders and tables, and they carry the letters of their words (`coreTree_coupons`), so the owner reads no input and
carries the letters of its row. Every turn slot of the owner is joined to the origin of an output letter, or to a start
variable (`islandOwner_links`): the slots of the strips and of the leaf coupons to their output letters; the decoder
steps, their decoders read beside the identities of their legs and the caps of their strands unread, have none. With
an output letter of `Z` joined to a start variable, `slots_of_turnLinks` gives the turn-slot clause at the island
owners (`slots_islandNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Coupons

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (X : CompressedExpansion R.signature)

end Coupons

section Slots

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ta : TreeAddrs) (ea : EnlargedAddrs) (wsR : WordProgram) (lab : IslandShape → ℕ) (A : ℕ) (fl : ℕ → List Bool)

end Slots

end SymPlGH.Record.Direct
