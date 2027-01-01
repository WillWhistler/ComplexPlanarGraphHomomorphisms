module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns
public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip

/-!
# The turn tuples of two oracles node by node, and the read caps of a compatible tuple

Lemmas 14.23, 14.34 and 14.37 (the reader layer of a read cap is diagonal). Two oracles whose selected
words have the same slots at every word node give the same turn tuple (`oracleTurns_selTurns_congr`). A compatible
turn tuple of an oracle that fits the turn coordinates reads, at every read cap reading slots, a diagonal selection of
the slots of the value at the cap (`capDiag_of_compat`): the occurrences read at their outputs, where the
compatibility asks nothing, hold no read cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ}
  {S : CouponSignature n} {A A' : SelAlg R} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}

/-- **Two oracles with the same slots at the word nodes give the same turn tuple.** -/
theorem oracleTurns_selTurns_congr : ∀ (c : CExpr S) (off : ℕ),
    (∀ k J, CutGraph.WordNodeAt c k J → selTurns hr (A.den (O (off + k))) = selTurns hr (A'.den (O' (off + k)))) →
      oracleTurns hr A O c off = oracleTurns hr A' O' c off
  | .comp f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_selTurns_congr f off fun k J hJ => h k J (Or.inl hJ),
        oracleTurns_selTurns_congr g (off + nWord f) fun k J hJ => by
          have e := h (wordCount f + k) J (Or.inr ⟨by omega, by simpa using hJ⟩)
          rwa [← nWord_eq_wordCount, ← Nat.add_assoc] at e]
  | .tensor f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_selTurns_congr f off fun k J hJ => h k J (Or.inl hJ),
        oracleTurns_selTurns_congr g (off + nWord f) fun k J hJ => by
          have e := h (wordCount f + k) J (Or.inr ⟨by omega, by simpa using hJ⟩)
          rwa [← nWord_eq_wordCount, ← Nat.add_assoc] at e]
  | .table l s t, off, h => by
      simpa [oracleTurns] using h 0 _ ⟨rfl, rfl⟩
  | .identity q, off, h => by
      simpa [oracleTurns] using h 0 _ ⟨rfl, rfl⟩
  | .cup q, off, h => by
      simpa [oracleTurns] using h 0 _ ⟨rfl, rfl⟩
  | .cap q, off, h => by
      simpa [oracleTurns] using h 0 _ ⟨rfl, rfl⟩
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

end Congr

section Compat

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  {RA : RecordDatum L} (hr : ∀ a, RA.readerCount a ≤ d) (AR : SelAlg RA) (OR : ℕ → AR.Sel)
  (Q : CExpr R₀.signature → AR.Sel → Prop)

/-- **The turn tuple of an oracle fitting the turn coordinates has as many slots as the turn coordinates.** -/
theorem length_oracleTurns_nTurns (c : CExpr R₀.signature) (off : ℕ)
    (hfit : OracleFits (turnCoords X letterCup ws) AR OR Q c off) :
    (oracleTurns hr AR OR c off).length = nTurns X ws letterCup c := by
  rw [length_oracleTurns (hr := hr) c off hfit, nTurns, length_wordCoords]

/-- **A compatible turn tuple of an oracle reads a diagonal selection at every read cap reading slots**
(Lemmas 14.34 and 14.37): the compatibility reaches every read cap, the occurrences read at their
outputs holding none. -/
theorem capDiag_of_compat : ∀ (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (σ : TSel R₀.readerCount)
    (off : ℕ), OracleFits (turnCoords X letterCup ws) AR OR Q c off →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y
      (oracleTurns hr AR OR c off) σ →
    ∀ k q, CutGraph.WordNodeAt c k (.cap q) → turnCoords X letterCup ws (.cap q) ≠ [] →
      ∃ tw, readsSel (readers := R₀.readerCount)
          ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
          (selTurns hr (AR.den (OR (off + k)))) = some tw ∧
        TurnDiag (portWordAt ws q).length tw.pos
  | ρ, .comp f g, y, σ, off, hfit, hc, k, q, hk, hne => by
      have hlf := length_oracleTurns_nTurns X ws letterCup hr AR OR Q f off hfit.1
      simp only [LiftedLetters.StrandCompatibleCL] at hc
      by_cases hoc : (occReadNode carries f g || occReadLeg carries f g) = true
      · exfalso
        rcases Bool.or_eq_true_iff.mp hoc with h | h
        · obtain ⟨k₀, ls, rfl, rfl, -⟩ := eq_of_occReadNode h
          rcases hk with hk | ⟨-, hk⟩ <;> exact hk.elim
        · obtain ⟨k₀, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg h
          rcases hk with hk | ⟨-, hk | ⟨-, hk⟩⟩
          · exact hk.elim
          · exact hk.elim
          · cases hk.2
      · have hoc' : (occReadNode carries f g || occReadLeg carries f g) = false := by simpa using hoc
        simp only [hoc', Bool.false_eq_true, ↓reduceIte] at hc
        simp only [oracleTurns] at hc
        rw [← hlf, List.take_left' rfl, List.drop_left' rfl] at hc
        rcases hk with hk | ⟨hle, hk⟩
        · exact capDiag_of_compat ρ f _ σ off hfit.1 hc.1 k q hk hne
        · have h := capDiag_of_compat ρ g _ _ (off + nWord f) hfit.2 hc.2 (k - wordCount f) q hk hne
          rwa [nWord_eq_wordCount, Nat.add_assoc, Nat.add_sub_cancel' hle] at h
  | ρ, .tensor f g, y, σ, off, hfit, hc, k, q, hk, hne => by
      have hlf := length_oracleTurns_nTurns X ws letterCup hr AR OR Q f off hfit.1
      simp only [LiftedLetters.StrandCompatibleCL, oracleTurns] at hc
      rw [← hlf, List.take_left' rfl, List.drop_left' rfl] at hc
      rcases hk with hk | ⟨hle, hk⟩
      · exact capDiag_of_compat _ f _ _ off hfit.1 hc.1 k q hk hne
      · have h := capDiag_of_compat ρ g _ _ (off + nWord f) hfit.2 hc.2 (k - wordCount f) q hk hne
        rwa [nWord_eq_wordCount, Nat.add_assoc, Nat.add_sub_cancel' hle] at h
  | ρ, .cap q', y, σ, off, hfit, hc, k, q, hk, hne => by
      obtain ⟨rfl, he⟩ := hk
      cases he
      simp only [LiftedLetters.StrandCompatibleCL, hne, ↓reduceIte, oracleTurns] at hc
      rw [Nat.add_zero]
      revert hc
      cases readsSel (readers := R₀.readerCount)
          ((WordNode.dualWord (portWordAt ws q') ++ portWordAt ws q').map X.letterOf)
          (selTurns hr (AR.den (OR off))) with
      | none => exact False.elim
      | some tw => exact fun h => ⟨tw, rfl, h.2⟩
  | _, .table _ _ _, _, _, _, _, _, _, _, hk, _ => by cases hk.2
  | _, .identity _, _, _, _, _, _, _, _, hk, _ => by cases hk.2
  | _, .cup _, _, _, _, _, _, _, _, hk, _ => by cases hk.2
  | _, .occ _, _, _, _, _, _, _, _, hk, _ => hk.elim
  | _, .read _, _, _, _, _, _, _, _, hk, _ => hk.elim
  | _, .select _, _, _, _, _, _, _, _, hk, _ => hk.elim

end Compat

end SymPlGH.Record.Direct
