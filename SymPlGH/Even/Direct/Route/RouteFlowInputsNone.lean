module

public import SymPlGH.Even.Direct.Route.RouteFlowInputsMoved

/-!
# The condition at the transports on an expression without transports

Lemma 14.34, read in the labelled frame of Lemma 14.24. An expression without
transports (no offset of a transport) meets the condition at the transports at every family of input words
(`flowInputsL_of_trOffsets_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (trLabel : ℕ)

/-- **An expression without transports meets the condition at the transports** at every family of input words. -/
theorem flowInputsL_of_trOffsets_nil (inp : ℕ → TSel R₀.readerCount) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (off : ℕ) (σ : TSel R₀.readerCount),
      trOffsets trLabel c off = [] →
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t off σ
  | ρ, .comp f g, y, t, off, σ, h => by
      simp only [trOffsets, List.append_eq_nil_iff] at h
      unfold LiftedLetters.FlowInputsL
      split_ifs
      exact ⟨flowInputsL_of_trOffsets_nil inp ρ f _ _ off σ h.1,
        flowInputsL_of_trOffsets_nil inp ρ g _ _ _ _ h.2⟩
  | ρ, .tensor f g, y, t, off, σ, h => by
      simp only [trOffsets, List.append_eq_nil_iff] at h
      exact ⟨flowInputsL_of_trOffsets_nil inp _ f _ _ off _ h.1, flowInputsL_of_trOffsets_nil inp ρ g _ _ _ _ h.2⟩
  | _, .table l _ _, _, _, _, _, h => fun hl => by simp [trOffsets, hl] at h
  | _, .occ _, _, _, _, _, _ => trivial
  | _, .read _, _, _, _, _, _ => trivial
  | _, .identity _, _, _, _, _, _ => trivial
  | _, .cup _, _, _, _, _, _ => trivial
  | _, .cap _, _, _, _, _, _ => trivial
  | _, .select _, _, _, _, _, _ => trivial

end SymPlGH.Record.Direct
