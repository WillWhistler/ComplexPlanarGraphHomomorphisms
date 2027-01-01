module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree

/-!
# The readings at a detached site of `D⁺` (Section 14.10; proof of Lemma 14.23)

At a detached site, the public expansion `d` of the detached tree read at `(ys, ts)` and the private island core `d'`
read at `(ys', ts')`, from one input `σ` at one right lift `ρ`, are related by three facts of the two readings
(`IslandReadings`):

* **(R0)** the private reading is a reading of `d'` at the lift (its hypotheses `FlowHypsL`, with the private table
  clause);
* **(R1)** at every output letter of `d` whose public origin is the output of an occurrence (an output of a listed
  readout read backwards, whose leg carries no variable), the two outputs have the same position;
* **(R2)** at every output letter of `d` whose public origin is a turn slot `i` (a cup of a crossing node), the private
  origin of the same letter is a turn slot `i'` with the same value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (carries' : Fin R₀.signature.coupons → Bool)
  (tabC' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (occVal' : ℕ → Fin d)

/-- **The readings at a detached site**: (R0) the private reading is a reading of the island core `d'` at the lift; (R1) at the output letters of `d` whose public origin is an
occurrence output the two outputs have one position; (R2) at the output letters of `d` whose public origin is a turn
slot, the private origin is a turn slot of the same value. -/
def IslandReadings (ρ : H) (σ : TSel R₀.readerCount) (e e' : CExpr R₀.signature) (ys ys' ts ts' : List (Fin d)) :
    Prop :=
  T.FlowHypsL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL carries' tabC' tabF'
      occVal' ρ e' 0 0 ys' ts' σ ∧
  (∀ k < (outLettersC X ws e).length, (outOrigins X ws letterCup tabOrig e 0 0).getD k .occOut = .occOut →
    R₀.posOf (T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e'
        ys' ts' σ) k =
      R₀.posOf (T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e ys ts σ)
        k) ∧
  (∀ k < (outLettersC X ws e).length, ∀ i, (outOrigins X ws letterCup tabOrig e 0 0).getD k .occOut = .turn i →
    ∃ i', (outOrigins X' ws' letterCup' tabOrig' e' 0 0).getD k .occOut = .turn i' ∧ slotVal ts' i' = slotVal ts i)

end SymPlGH.Paper.Section14Record
