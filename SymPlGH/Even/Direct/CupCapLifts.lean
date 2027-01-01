module

public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.TD.TDSlotRuns
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Even.Direct.Typed.TypedWordProgram

/-!
# The lifts of the read cups and caps run from the left lift of their output

Lemma 13.25 (every letter of the word is typed at its running lift), at the word nodes of
Section 14, Lemma 14.37.

A read cup reads its word in one run from the left lift of its output, and so does the read cap of a word when the
dual letters undo the permutations of their letters (`readsInRunAt_readCup`, `readsInRunAt_wordCapAt`). So at a read
cup or cap whose turn coordinates carry the readers of the letters of its value, the lifts of the turn coordinates,
taken to the length of the value, are the running lifts of its letters from the left lift of the output of the node
(`nodeLiftsRunAt_cupCap`), at every word node of an expression (`wordNodesFit_liftsRunAt_cupCap`), and at the values
normalized at the kinds of the word nodes (`wordNodesFit_liftsRunAt_normTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section CupCap

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {X : CompressedExpansion R₀.signature} {ws : WordProgram} {P : DecoProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []} {rail : Letter → Bool}

/-- **The lifts of the turn coordinates of a read cup or cap run from the left lift of its output** (Lemma 13.25): at
a word node with an expansion whose turn coordinates carry the readers of the letters of its value, taken to the
length of the value. -/
theorem nodeLiftsRunAt_cupCap (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (Tm : List (ℕ × DecoSel R₀ ℕ))
    (ρ : H) (J : CExpr R₀.signature) (o : ℕ) (hexp : ∃ E ps, CExpr.expandVars X ws J = some (E, ps))
    (hlet : NodeLetterFit X ws (turnCoords X letterCup ws) Tm P J o) :
    ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ J).take
          (decoSelLetters X.letterOf P ((Tm.lookup o).getD (.lit []))).length =
        runLifts (leftLift T.σ (outLettersC X ws J) ρ)
          ((decoSelLetters X.letterOf P ((Tm.lookup o).getD (.lit []))).map T.σ) := by
  intro q hq
  obtain ⟨E, ps, hE⟩ := hexp
  have hw : IsWordNode J := by rcases hq with rfl | rfl <;> trivial
  have hwp := turnCoords_eq_readSlots hcupX hcup_r J hw hE
  have hl := letters_eq_readLetters hE hwp hlet
  have hrun : ReadsInRunAt T E.2.2 := by
    rcases hq with rfl | rfl
    · have hE' := hE
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      exact readsInRunAt_readCup T X.letterOf letterCup hcup_r _
    · have hE' := hE
      simp only [CExpr.expandVars, hcapX, Option.map_some, Option.some.injEq] at hE'
      cases hE'
      refine readsInRunAt_wordCapAt T X.letterOf letterCap hcapR rail _ ?_
      rw [List.map_append, wordPerm_append, wordPerm_dualWord hmate, mul_inv_cancel]
  rw [nodeSlotLifts_eq_readLifts hE hwp, hl, hrun ρ, ← outLettersC_spec X ws J hE,
    List.take_of_length_le (by rw [length_runLifts, List.length_map])]

/-- **At every read cup and cap of an expression the lifts of the turn coordinates run from the left lift of the
output** (Lemma 13.25), when the turn coordinates of every word node carry the readers of the letters of its value. -/
theorem wordNodesFit_liftsRunAt_cupCap (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (Tm : List (ℕ × DecoSel R₀ ℕ))
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps))
    (hlet : WordNodesFit T X ws (fun _ J o => NodeLetterFit X ws (turnCoords X letterCup ws) Tm P J o) ρ c off) :
    WordNodesFit T X ws (fun ρ J o => ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ J).take
          (decoSelLetters X.letterOf P ((Tm.lookup o).getD (.lit []))).length =
        runLifts (leftLift T.σ (outLettersC X ws J) ρ)
          ((decoSelLetters X.letterOf P ((Tm.lookup o).getD (.lit []))).map T.σ)) ρ c off :=
  WordNodesFit.mono (fun ρ J o h => nodeLiftsRunAt_cupCap T hcupX hcapX hcup_r hcapR hmate Tm ρ J o h.1 h.2) ρ c off
    (WordNodesFit.and ρ c off (wordNodesFit_expands T X ws c ρ off hE) hlet)

/-- **At every read cup and cap the lifts of the turn coordinates run along the normalized values** (Lemma 13.25): as
`wordNodesFit_liftsRunAt_cupCap` at the values normalized at the kinds of the word nodes. -/
theorem wordNodesFit_liftsRunAt_normTurns (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (len : ℕ → ℕ) (kinds : List ℕ)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (c : CExpr R₀.signature) (ρ : H) (off : ℕ)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hlet : WordNodesFit T X ws (fun _ J o =>
      NodeLetterFit X ws (turnCoords X letterCup ws) (normTurns len kinds turns) P J o) ρ c off) :
    WordNodesFit T X ws (fun ρ J o => ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ J).take
          (decoSelLetters X.letterOf P (normAt len (kinds.getD o 0) ((turns.lookup o).getD (.lit [])))).length =
        runLifts (leftLift T.σ (outLettersC X ws J) ρ)
          ((decoSelLetters X.letterOf P (normAt len (kinds.getD o 0) ((turns.lookup o).getD (.lit [])))).map
            T.σ)) ρ c off := by
  have hv : ∀ o, ((normTurns len kinds turns).lookup o).getD (.lit []) =
      normAt len (kinds.getD o 0) ((turns.lookup o).getD (.lit [])) := by
    intro o
    rw [lookup_normTurns]
    cases turns.lookup o with
    | none => exact (normAt_lit_nil len _).symm
    | some σ => rfl
  refine WordNodesFit.mono (fun ρ J o h => ?_) ρ c off
    (wordNodesFit_liftsRunAt_cupCap T hcupX hcapX hcup_r hcapR hmate _ c ρ off hE hlet)
  simpa only [hv] using h

end CupCap

end SymPlGH.Record.Direct
