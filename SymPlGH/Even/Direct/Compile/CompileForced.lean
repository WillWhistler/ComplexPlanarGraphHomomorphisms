module

public import SymPlGH.Even.Direct.Compile.CompileDatum
public import SymPlGH.Even.Direct.RecordIdentify

/-!
# The lists of the expansion over the datum are forced

Lemma 14.34 (gates, host passages, transports and junctions
carry the list `1`) and Lemmas 13.27 and 14.24 (Section 14). The genuine cup and cap of a word
over the datum are nested from the cup and cap coupons of its letters, identities, compositions and
tensor products, with no reader; when the cup and cap coupons of the letters are natural they are
forced (`forced_wordCup`, `forced_wordCap`). The expansion reads them at their output (cups) and input
(caps), so with the table coupons of list `1` forced up to reader layers, the expansion over the datum has
forced lists up to reader layers (`forcedLists_datumExpansion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Casting the source does not change being forced. -/
theorem forced_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v) :
    Forced R laws (castSource h e) ↔ Forced R laws e := by
  subst h; rfl

/-- Casting the target does not change being forced. -/
theorem forced_castTarget {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v) :
    Forced R laws (castTarget h e) ↔ Forced R laws e := by
  subst h; rfl

variable (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))

/-- **The cup of a word is forced** when the cup coupons of the datum are natural. -/
theorem forced_wordCup (cups : ∀ b, R.NaturalCoupon laws (datumCup R b)) :
    ∀ w : Word, Forced R laws (wordCup lo (letterCupOf lo hdual) w)
  | [] => trivial
  | a :: w => by
    rw [wordCup, forced_castTarget]
    refine ⟨?_,⟨⟨trivial,forced_wordCup cups w⟩,trivial⟩⟩
    unfold letterCupOf
    rw [forced_castTarget, forced_castSource]
    exact cups (lo a)

/-- **The cap of a word is forced** when the cap coupons of the datum are natural. -/
theorem forced_wordCap (caps : ∀ b, R.NaturalCoupon laws (datumCap R b)) :
    ∀ w : Word, Forced R laws (wordCap lo (letterCapOf lo hdual) w)
  | [] => trivial
  | a :: w => by
    rw [wordCap, forced_castSource]
    refine ⟨⟨⟨trivial,?_⟩,trivial⟩,?_⟩
    · unfold letterCapOf
      rw [forced_castTarget, forced_castSource]
      exact caps (lo a)
    · rw [forced_castSource]
      exact forced_wordCap caps w

end SymPlGH.Record.Direct
