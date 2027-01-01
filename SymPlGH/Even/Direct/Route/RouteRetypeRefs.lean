module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles

/-!
# The terms of the walk retyped at the typed decorated program

Lemma 14.37, read in the labelled frame of Section 13 and Lemma 14.37.

At the typed decorated program of a decorated program `P` (`typedDecoProgram`), with the reading at the typed datum
(`tdReading`), a term retyped token by token from a left lift (`retypeRef`) keeps its untyped selected word
(`untypeSel_den_retypeRef`) and has the typed letters of its untyped letters from that lift
(`letters_den_retypeRef`): the copy of a node shifted by `c` read with the member moved by `c⁻¹` has the untyped
selected word of the copy (`untypeSel_den_shift`), and the copy at the lift of a port read from `l` has the typed word
of the port from `l` (`letters_den_typedAddr`, `refLift_portLiftAt`). These are the premises `hrtD` and `hrtL` of the
output handle at the lifts of the nodes (`tdHoutLR_den_outSelL`, `leafTypedO_tdHoutLR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Retype

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ

include hτ hunlo hlo hdual in
/-- **A retyped term keeps its untyped selected word** at the typed decorated program (Lemma 13.25): a reference is
replaced by the copy of its node shifted by `c = ν⁻¹ μ`, `ν` the lift of its copy and `μ` the lift of its port, read
with the member moved by `c⁻¹` (`untypeSel_den_shift`); an explicit word typed at its lifts untypes to itself. -/
theorem untypeSel_den_retypeRef [RT.PrincipalReaders] : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers untyped hun (DecoSel.den PT DT
        (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)) =
      untypeSel readers untyped hun (DecoSel.den PT DT σ)
  | l, .lit s, _ => untypeSel_selWord T readers hreaders untyped hun hunlo (untypeSel readers untyped hun s) l
  | l, .ref a k b, _ => by
      unfold retypeRef
      by_cases ha' : a = 0 ∨ (PT).len a = 0
      · simp only [ha', ↓reduceIte]
      · have ha : a ≠ 0 := fun h' => ha' (Or.inl h')
        simp only [ha', ↓reduceIte]
        have e := untypeSel_den_shift lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual
          ((addrLift H a)⁻¹ * portLiftAt T lo P ((a - 1) / Fintype.card H) b l) ((a - 1) / Fintype.card H)
          (addrLift H a) k b
        rw [mul_inv_cancel_left, typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha)] at e
        exact e
  | l, .cat x y, h => by
      unfold retypeRef
      rw [DecoSel.den_cat, DecoSel.den_cat, untypeSel_append, untypeSel_append,
        untypeSel_den_retypeRef l x h.1, untypeSel_den_retypeRef _ y h.2]
  | _, .dupRef _ _ _ _, h => h.elim

include hunlo hlo hdual hmate in
/-- **A retyped term has the typed letters of its untyped letters from the lift** at the typed decorated program
(Section 13 and Lemma 14.37): the copy of a node at the lift of its port read from `l` has the typed word of the port
from `l` (`letters_den_typedAddr`, `refLift_portLiftAt`), whose untyped letters are those of the reference; the empty
node has no letters; the second part of a concatenation is typed from the lift after the first. -/
theorem letters_den_retypeRef : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)) =
      T.word ((untypeSel readers untyped hun (DecoSel.den PT DT σ)).map Sigma.fst) l
  | l, .lit s, _ => T.letters_selWord readers hreaders (untypeSel readers untyped hun s) l rfl
  | l, .ref a k b, _ => by
      unfold retypeRef
      by_cases ha' : a = 0 ∨ (PT).len a = 0
      · have h0 : DecoSel.den PT DT (.ref a k b) = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [← DecoSel.len_eq PT DT]
          show (PT).len a = 0
          rcases ha' with ha' | ha'
          · rw [ha']
            exact len_typed_zero T lo tl P
          · exact ha'
        simp only [ha', ↓reduceIte, h0]
        rfl
      · have ha : a ≠ 0 := fun h' => ha' (Or.inl h')
        simp only [ha', ↓reduceIte]
        have hlo' : ∀ x l, (DT).lo (tl x l) = T.lo l (lo x) := hlo
        have ea := typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha)
        have hu : (untypeSel readers untyped hun (DecoSel.den PT DT (.ref a k b))).map Sigma.fst =
            portLetters lo P ((a - 1) / Fintype.card H) b := by
          change TSel.letters (untypeSel readers untyped hun _) = _
          rw [letters_untypeSel, ← ea, letters_den_typedAddr T lo tl P DT hmate hdual hlo', map_un_word T untyped hunlo,
            ea]
        rw [hu, letters_den_typedAddr T lo tl P DT hmate hdual hlo', refLift_portLiftAt lo P]
  | l, .cat x y, h => by
      unfold retypeRef
      have hx := letters_den_retypeRef l x h.1
      have hy := letters_den_retypeRef (selPerm T untyped (DecoSel.den PT DT x) * l) y h.2
      rw [DecoSel.den_cat, DecoSel.den_cat, untypeSel_append, List.map_append, T.word_append]
      change SelWord.letters (_ ++ _) = _
      rw [SelWord.letters, List.map_append]
      change SelWord.letters _ ++ SelWord.letters _ = _
      rw [hx, hy, selPerm_eq_letters T readers untyped hun]
  | _, .dupRef _ _ _ _, h => h.elim

end Retype

end SymPlGH.Record.Direct
