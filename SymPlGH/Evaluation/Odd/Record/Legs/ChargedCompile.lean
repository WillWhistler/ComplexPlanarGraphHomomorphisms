module

public import SymPlGH.Evaluation.Odd.Record.Legs.Charged
public import SymPlGH.Evaluation.Odd.Record.Legs.Compilation

/-!
# Compile on the charged datum, then expand the legs

Lemmas 15.17 and 15.18.

The leg expansion of the charged letters has non-empty words (`ResolvedChargedData.legExpansion_word_ne_nil`) of
length at most `2 · period` (`legExpansion_word_length_le`), given by a fixed table of letter codes
(`ResolvedChargedData.wordTable`). A record compilation read at every letter over the datum with the rotations of the
charged datum therefore gives one over the datum with the rotations of the leg-expanded charged datum
(`ResolvedChargedData.expandCompilation`). On a slot resolution of a code family (`ChargedInputData`) these are the
statements at the data on its resolved frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record.Legs
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ChargedInputData

variable {period : ℕ} [NeZero period]
theorem length_pairs {m : ℕ} {b c : Fin m} : ∀ j, (pairs b c j).length = 2 * j
  | 0 => rfl
  | j + 1 => by simp [pairs, length_pairs j]; ring

end ChargedInputData

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- The table of the words of the leg expansion, as letter codes. -/
def wordTable : List (List ℕ) := List.ofFn fun a : Fin (Charged.dLetters period) => (X.legExpansion.word a).map Fin.val

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

end ResolvedChargedData

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- The table of the words of the leg expansion, as letter codes. -/
abbrev wordTable : List (List ℕ) := X.toResolved.wordTable

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
