module

public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Even.Direct.Typed.TypedImageSel

/-!
# The moved selected word of a typed copy is a reference at a moved member

Lemma 14.36 (the table of the node of the strip at the
member `k`), read at the lifts of the letters (Lemma 13.19, the move at the lifts, and Lemma 14.37).

A reference to a typed copy of a node read in the orientation `true` starts at the lift of the copy
(`refLift_typedAddr`). Its untyped selected word moved by a label at a lift is the untyped selected word of the
reference with its member multiplied by the label carried from the lift to the lift of the copy (`den_moveTyped`), and
typed from the lift of the copy it is the selected word of that reference (`selWord_moveSel_den_typedAddr`); at the
member `1` and the lift of the copy it is the reference at the label itself (`selWord_moveSel_den_typedAddr_one`).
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
  (act : H → RT.Perms → RT.Perms) (hS : T.ActsOnSorts readers hreaders act)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (P : DecoProgram) (DT : DecoReading RT)
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (lo x)) (hunlo : ∀ l a, un (T.lo l a) = a)

include hS hmate hdual hlo hunlo in
/-- **The moved untyped selected word of a typed copy, typed from the lift of the copy, is the reference at the moved
member** (Lemma 13.19): moving by `g` at the lift `l` multiplies the member by the label `g` carried from `l` to the
lift `μ` of the copy. -/
theorem selWord_moveSel_den_typedAddr (i : ℕ) (μ : H) (g m : RT.Perms) (l : H) :
    T.selWord readers hreaders (T.moveSel readers hreaders g l (untypeSel readers un hun
        (DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) m true)))) μ =
      DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) (act (μ⁻¹ * l) g * m) true) := by
  have hm := den_moveTyped T readers hreaders un hun act (typedDecoProgram T lo tl P) DT hS
    (refCons_typed T un lo tl P DT hmate hdual hlo hunlo) g (.ref (typedAddr i μ) m true) l trivial
  have hr : moveTyped T readers hreaders un hun act (typedDecoProgram T lo tl P) DT g l (.ref (typedAddr i μ) m true) =
      .ref (typedAddr i μ) (act (μ⁻¹ * l) g * m) true := by
    simp only [moveTyped, refLift_typedAddr T un lo tl P DT hmate hdual hlo hunlo, ↓reduceIte]
  rw [hr] at hm
  rw [← hm]
  have hl := letters_den_typedAddr T lo tl P DT hmate hdual hlo i μ (act (μ⁻¹ * l) g * m) true
  simp only [↓reduceIte] at hl
  exact selWord_untypeSel T readers hreaders un hun hunlo _ _ _ hl

include hS hmate hdual hlo hunlo in
/-- **At the lift of the copy, the moved untyped selected word of a typed copy at the member `1` is the reference at
the label** (for Lemma 14.36, read at the left outer identity), when the label of the unit lift is
trivial. -/
theorem selWord_moveSel_den_typedAddr_one (hact1 : ∀ g, act 1 g = g) (i : ℕ) (μ : H) (g : RT.Perms) :
    T.selWord readers hreaders (T.moveSel readers hreaders g μ (untypeSel readers un hun
        (DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) 1 true)))) μ =
      DecoSel.den (typedDecoProgram T lo tl P) DT (.ref (typedAddr i μ) g true) := by
  rw [selWord_moveSel_den_typedAddr T readers hreaders un hun act hS lo tl P DT hmate hdual hlo hunlo, inv_mul_cancel,
    hact1, mul_one]

end Copy

end SymPlGH.Record.Direct
