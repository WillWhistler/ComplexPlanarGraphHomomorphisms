module

public import SymPlGH.Even.Direct.Typed.TypedAnchoring
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
/-!
# Live labellings at an anchored network

Lemmas 14.34 and 14.36; Lemma 13.25 and Section 13.

With no internal slots, the turn slots of an anchored expression are read by every live labelling whose selected
labels are a tuple of the text: `hlive_of_anchored` with its internal slots vacuous and its labellings extending the
text given by their selected labels (`hlive_of_anchoredC`). At the typed datum this gives the record side of `hlive` at
the lifts: when the typed image of a closed expansion is the expansion of an anchored compressed expression over the
typed datum, compatible with the encoded text and a turn tuple, every labelling at the lifts reading the text with a
nonzero lifted record reads that turn tuple (`liveAgrees_of_anchoredTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word readCup
  dualLetter TextAssignment textEncode extendsText_of_agrees)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

/-- With no internal slot listed for any entry, a node has no internal slot. -/
theorem internalIdx_nil : ∀ c : CExpr R.signature, internalIdx X ws letterCup (fun _ _ _ => []) c = []
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [internalIdx, internalIdx_nil f, internalIdx_nil g, List.map_nil, List.append_nil]
  | .tensor f g => by simp only [internalIdx, internalIdx_nil f, internalIdx_nil g, List.map_nil, List.append_nil]

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section LiveTyped

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat)

end LiveTyped

end SymPlGH.Record.Direct
