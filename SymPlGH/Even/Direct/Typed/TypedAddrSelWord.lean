module

public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Typed.TypedWordTabs

/-!
# The selected word of a typed copy from its untyped selected word

Lemma 14.36 (the word tables read the selected word of a node at its lift), read at the lifts of the
letters (Lemma 14.37).

A reference to a typed copy of a node has the typed word of its port from its start lift (`letters_den_typedAddr`),
so its selected word is recovered from its untyped selected word at that lift (`selWord_untypeSel_den_typedAddr`). In
the orientation `false` that lift is the class lookup of the copy (`selWord_untypeSel_den_typedAddr_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Copy

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (P : DecoProgram) (DT : DecoReading RT)
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (lo x)) (hunlo : ∀ l a, un (T.lo l a) = a)

include hmate hdual hlo hunlo in
/-- **The selected word of a reference to a typed copy is its untyped selected word typed from its start lift.** -/
theorem selWord_untypeSel_den_typedAddr (i : ℕ) (μ : H) (m : RT.Perms) (b : Bool) :
    T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den (typedDecoProgram T lo tl P) DT
        (.ref (typedAddr i μ) m b))) (if b then μ else decoNodePerm T lo P i * μ) =
      DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) m b) :=
  selWord_untypeSel T readers hreaders un hun hunlo _ _ _ (letters_den_typedAddr T lo tl P DT hmate hdual hlo i μ m b)

include hmate hdual hlo hunlo in
/-- **In the orientation `false` the start lift is the class lookup of the copy**, so the untyped selected word of
the reference typed at the lookup is the selected word of the reference. -/
theorem selWord_untypeSel_den_typedAddr_false {un' : Letter → Fin R₀.letters} (hun' : ∀ x l, un' (tl x l) = lo x)
    (i : ℕ) (μ : H) (m : RT.Perms) :
    T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den (typedDecoProgram T lo tl P) DT
        (.ref (typedAddr i μ) m false))) (tabNodeLift T.σ un' (typedDecoProgram T lo tl P) (typedAddr i μ) false μ) =
      DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) m false) := by
  have hl : tabNodeLift T.σ un' (typedDecoProgram T lo tl P) (typedAddr i μ) false μ = decoNodePerm T lo P i * μ := by
    rw [tabNodeLift_typed_false T lo tl P un' hmate hdual hun']
    simp [decoNodePerm, tabNodeLetters, decoWordAt]
  rw [hl]
  exact selWord_untypeSel_den_typedAddr T readers hreaders un hun lo tl P DT hmate hdual hlo hunlo i μ m false

end Copy

end SymPlGH.Record.Direct
