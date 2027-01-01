module

public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Evaluation.Odd.Record.SummedOutputs
public import SymPlGH.Evaluation.Odd.Record.TransportRead

/-!
# The table rule at a transport

Lemma 14.37 (a transport with its current arguments read at two bounded ends is read by restricting
the incoming leg `N` at its own position, a bounded operation), Lemmas 14.24 and 14.37
(the travelling letters keep their positions; the current arguments are two bounded ends, each with
its own position), Lemma 14.34.

A transport read (`transportRead`: the fold of the letter transports through `Y`, then the bounded read of the new
current `N′` beside the identity of `Y`) has one reader slot, that of its bounded read
(`length_readSlots_transportRead`), and the value of a labelling there is the label of the bounded read
(`readVals_transportRead`). At a slot `i` of `N′` it has a consistent labelling reading `i`
(`exists_transportRead_labels`), so its labels read from a turn tuple `[j]` exist and read `j`
(`slotLabels_transportRead`). Its output on a selected word `sx ++ [m]` of the letters `Y N` is the new current at the
slot of its bounded read, then the travelling letters at their positions (`outSel_transportRead_slot`). When its letter
transports carry no positions and `Y` is not empty, every input letter enters a letter transport
(`mem_occInputs_transportFold`), so the bounded read comes after occurrences only and the compatibility asks nothing of
it (`exprCompat_transportRead`): no strand runs through a transport.

At a table node whose entry is a transport read the turn coordinates are one slot (`length_turnCoords_transport`), the
carried positions at the turn tuple `[j]` are the new current at `j`, then the travelling letters (`flowC_transport`),
and the node is compatible (`compat_transport`): the fit, the compatibility and the flow of the table rule at a
transport whose source word carries no summed letter, where an input agreeing with the source off the summed letters
is the source itself (`tableFlow_transport`).

Through a reading of the members (`MemberReading`, Lemma 14.24), every port read from its lift, the table
rule at a transport holds when the reader of the table reads its oracle value as from the lift of its target, and the
travelling segments are read alike from the lift of the source and after the new current (`tableFlowR_transport`); at
one datum, with one lift, this is `tableFlow_transport`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr castTarget castSource Letter
  Word trW transportLeaf transportFold transportRead boundedRead dualLetter portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Read

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {lo : Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))

end Read

section Node

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))

variable {d : ℕ} (code : R.Perms ↪ Fin d)

end Node

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Segs

variable {P : DecoProgram}

/-- The decorated word of one segment of one letter is that letter. -/
theorem exists_decoWordAt_single {σ : ℕ × Bool × Bool × ℕ} (h : P.len σ.1 = 1) :
    ∃ t, decoWordAt P σ.1 σ.2.1 = [t] := by
  have hl : (decoWordAt P σ.1 σ.2.1).length = 1 := by rw [length_decoWordAt, h]
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
  exact ⟨t, ht⟩

/-- The segment word of segments headed by `σ` starts with the word of `σ`. -/
theorem segDecoWord_cons (σ : ℕ × Bool × Bool × ℕ) (l : List (ℕ × Bool × Bool × ℕ)) :
    segDecoWord P (σ :: l) = decoWordAt P σ.1 σ.2.1 ++ segDecoWord P l := by
  simp [segDecoWord]

/-- The segment word of one segment is its decorated word. -/
theorem segDecoWord_single (σ : ℕ × Bool × Bool × ℕ) : segDecoWord P [σ] = decoWordAt P σ.1 σ.2.1 := by
  simp [segDecoWord]

end Segs

/-! ## The table rule at a transport through a reading of the members -/

section RuleReading

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {R₀ : RecordDatum L} {rd : MemberReading R₀ R} {PW : ℕ → DecoWord} {lw : ℕ × Bool → rd.Lift}

end RuleReading

/-! ## The table rule at a transport at one datum -/

section Rule

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} {D : DecoReading R}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M))
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

end Rule

end SymPlGH.Record.Direct
