module

public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.TD.TDStripOutputs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs

/-!
# The permutations of the letters of the strip values

Lemma 14.37.

A word node with the letter fit carries at its turn coordinates the readers of the letters of its value; when the turn
coordinates are the reader slots of its expansion, the letters of the value are the letters read by the expansion
(`decoSelLetters_of_nodeLetterFit`), the kinds of the reader slots being the readers of the read letters. So at every
strip of an expression that expands, the letters of the oracle value have the permutation of the output word when the
letters read by the strip entry do (`wordNodesFit_stripPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Two lists related to one list through the successors of a function of it are equal.** -/
theorem eq_of_forall₂_succ {α : Type} {n : ℕ} (g : α → Fin (n + 1)) :
    ∀ {l : List α} {l₁ l₂ : List (Fin n)}, List.Forall₂ (fun p a => g p = a.succ) l l₁ →
      List.Forall₂ (fun p a => g p = a.succ) l l₂ → l₁ = l₂
  | [], _, _, h₁, h₂ => by rw [List.forall₂_nil_left_iff.mp h₁, List.forall₂_nil_left_iff.mp h₂]
  | _ :: _, _, _, h₁, h₂ => by
      obtain ⟨a, l₁, ha, h₁', rfl⟩ := List.forall₂_cons_left_iff.mp h₁
      obtain ⟨b, l₂, hb, h₂', rfl⟩ := List.forall₂_cons_left_iff.mp h₂
      rw [Fin.succ_injective _ (ha.symm.trans hb), eq_of_forall₂_succ g h₁' h₂']

section Strips

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (stripL : ℕ → Bool)
  (trLabel : ℕ)

/-- **The letters of the value of a word node with the letter fit are the letters read by its expansion** (Lemma 14.37),
when its turn coordinates are the reader slots of the expansion. -/
theorem decoSelLetters_of_nodeLetterFit {J : CExpr R₀.signature} {off : ℕ}
    (hfit : NodeLetterFit X ws wp turns P J off) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws J = some (E, ps)) (hwp : wp J = readSlots E.2.2) :
    decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) = Expr.readLetters E.2.2 := by
  have h := hfit E ps hE
  rw [hwp] at h
  exact eq_of_forall₂_succ _ h (kindIdx_readSlots E.2.2)

/-- **At every strip the letters of the oracle value have the permutation of the output word** (Lemma 14.37): in an
expression that expands, with the letter fit at every word node, when at every strip the turn coordinates are the reader
slots of the strip entry and the letters read by the entry have the permutation of its output word. -/
theorem wordNodesFit_stripPerm
    (hwp : ∀ (l : ℕ) (a b : ℕ × Bool) (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      isStripT stripL trLabel (CExpr.table (S := R₀.signature) l a b) = true →
        CExpr.expandVars X ws (.table l a b) = some (E, ps) → wp (.table l a b) = readSlots E.2.2)
    (hread : ∀ (l : ℕ) (a b : ℕ × Bool) (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      isStripT stripL trLabel (CExpr.table (S := R₀.signature) l a b) = true →
        CExpr.expandVars X ws (.table l a b) = some (E, ps) →
          wordPerm T.σ (Expr.readLetters E.2.2) = EvenProg.outPC T X ws (.table l a b))
    {c : CExpr R₀.signature} {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hc : CExpr.expandVars X ws c = some (E, ps)) (ρ : H) (off : ℕ)
    (hlet : WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws wp turns P J off) ρ c off) :
    WordNodesFit T X ws (fun _ J off => isStripT stripL trLabel J = true →
      wordPerm T.σ (decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit []))) = EvenProg.outPC T X ws J)
      ρ c off := by
  refine WordNodesFit.mono (fun _ J off h hst => ?_) ρ c off
    (WordNodesFit.and ρ c off hlet (wordNodesFit_expands T X ws c ρ off hc))
  obtain ⟨hfit, E', ps', hE'⟩ := h
  obtain ⟨l, a, b, rfl⟩ : ∃ l a b, J = .table l a b := by
    cases J <;> simp [isStripT] at hst
    exact ⟨_, _, _, rfl⟩
  rw [decoSelLetters_of_nodeLetterFit X ws wp turns P hfit hE' (hwp l a b E' ps' hst hE')]
  exact hread l a b E' ps' hst hE'

end Strips

end SymPlGH.Record.Direct
