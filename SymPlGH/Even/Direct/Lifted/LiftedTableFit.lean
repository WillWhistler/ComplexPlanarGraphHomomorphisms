module

public import SymPlGH.Even.Direct.Lifted.LiftedTableAtoms

/-!
# The fit of the tables of list `1` at the typed datum

Lemmas 14.34 and 14.37, read at the lifts.

The typed term of a term at any lifts, read at any reading, has one selected letter per letter of the term
(`length_den_typedSelL`): an explicit word is typed letter by letter, a reference by the typed port word of its node,
of the length of its word. So the reader of the word nodes at the typed datum reads at a table node as many letters as
the term has (`length_tdWordReader_table`). A property holding at every atom holds at the atoms of every recipe
(`atAtomsL_of_forall`), so the tables of list `1` of a recipe fit when every table of list `1` fits under any members
(`atAtomsL_tableFitL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Length

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) (D : DecoReading RT)

/-- **The typed term has one selected letter per letter of the term**, at any lifts and any reading. -/
theorem length_den_typedSelL : ∀ (σ : DecoSel R₀ RT.Perms) (ls : List H),
    (DecoSel.den (typedDecoProgram T lo tl P) D (typedSelL T lo hreaders P σ ls)).length =
      (decoSelLetters lo P σ).length
  | .lit s, ls => by
      show (T.selWordL R₀.readerCount hreaders s ls).length = (s.map Sigma.fst).length
      rw [T.length_selWordL, List.length_map]
  | .ref j m b, ls => by
      simp only [typedSelL, decoSelLetters, DecoSel.den_ref, decoWordAt_typedDecoProgram, List.length_map,
        length_typedDecoPortWord_eq]
  | .cat x y, ls => by
      simp only [typedSelL, decoSelLetters, DecoSel.den_cat, List.length_append, length_den_typedSelL x,
        length_den_typedSelL y]
  | .dupRef _ _ _ _, _ => rfl

end Length

section Reader

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (outP : CExpr R₀.signature → H)

/-- **The reader of the word nodes at the typed datum reads at a table node one letter per letter of the term.** -/
theorem length_tdWordReader_table (ρ : H) (l : ℕ) (s t : ℕ × Bool)
    (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) :
    (tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP ρ (.table l s t) σ).length =
      (decoSelLetters lo P σ).length := by
  show (DecoSel.den (typedDecoProgram T lo tl P) _ (typedSelL T lo hreaders P (σ.map fun x => x.left) _)).length = _
  rw [length_den_typedSelL, decoSelLetters_map]

end Reader

section Fit

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
  (mr : MemberReading R₀ RT) (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ev : AccTerm → mr.M)

end Fit

end SymPlGH.Record.Direct
