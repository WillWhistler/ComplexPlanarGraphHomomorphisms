module

public import SymPlGH.Even.Direct.Elim.ElimSlots
public import SymPlGH.Even.Direct.LetterFitCompact
public import SymPlGH.Even.Direct.Elim.ElimTypedElim
public import SymPlGH.Even.Direct.Route.RouteTDKappa

/-!
# The typing of the compact values of an output with sharing

Lemma 14.37 (the output with sharing of the instrumented elimination)
with Lemma 14.37.

The compact values of an output with sharing (`sharedOf`) read at the lifts of the turn coordinates are typed
(`typedRefsL_sharedOf`) when every value of the elimination off the strip keys is typed at these lifts over the
labelled program, its members read at the twists of the leaves and the unit frames, and the compact value of every
strip key is typed over the standalone nodes. A compiled value has the values of its members in every group
(`lookup_compileTurns_value_group`), and its references, guarded to the labelled program, are placed after it
(`typedSelLH_guardRefs`, `typedSelLH_append_left`, `typedSelLH_shiftRefs`). The twists of the leaves at the root lift
are those of their occurrences (`leafAt_liftLeafTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Lookups in compiled values -/

section Lookups

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Lookups

/-! ## The root lift -/

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **At the root lift the leaves are read at the twists of their occurrences.** -/
theorem leafAt_liftLeafTwist (c : CExpr R₀.signature) : LeafAt T X ws c 1 (liftLeafTwist T (outPC T X ws) c) := by
  intro j _
  unfold liftLeafTwist
  rw [List.getD_eq_getElem?_getD]
  cases (CExpr.occLifts (outPC T X ws) 1 c)[j]? with
  | none => rfl
  | some o =>
      cases o with
      | none => rfl
      | some kρ => rfl

end Root

/-! ## The compact values -/

section Shared

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (P extra : DecoProgram) (decoWord : ℕ → AccTerm) (stripKey : ℕ → Bool) (sd : ℕ → ℕ × Bool × AccTerm)
  (turns : List (ℕ × DecoSel R₀ AccTerm)) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (inp : List (ℕ × DecoSel R₀ AccTerm)) (leaf : ℕ → H) (lifts : List (List H)) (c : CExpr R₀.signature)

end Shared

/-! ## The references of one letter at the compact values -/

section OneLetter

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- One-letter references are preserved by shifting into an appended program. -/
theorem oneLetterRefs_shiftRefs {G : Type} (P Q : DecoProgram) :
    ∀ σ : DecoSel R₀ G, OneLetterRefs (P ++ Q.shiftRefs P.length) (σ.shiftRefs P.length) ↔ OneLetterRefs Q σ
  | .lit _ => Iff.rfl
  | .ref j _ b => by simp only [DecoSel.shiftRefs, OneLetterRefs, decoWordAt_append_shiftRefs]
  | .cat x y => by
      simp only [DecoSel.shiftRefs, OneLetterRefs, oneLetterRefs_shiftRefs P Q x, oneLetterRefs_shiftRefs P Q y]
  | .dupRef _ _ _ _ => Iff.rfl

variable {H : Type} [Group H] (P extra : DecoProgram) (decoWord : ℕ → AccTerm) (stripKey : ℕ → Bool)
  (sd : ℕ → ℕ × Bool × AccTerm) (turns : List (ℕ × DecoSel R₀ AccTerm))
  (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (inp : List (ℕ × DecoSel R₀ AccTerm))

end OneLetter

end SymPlGH.Record.Direct
