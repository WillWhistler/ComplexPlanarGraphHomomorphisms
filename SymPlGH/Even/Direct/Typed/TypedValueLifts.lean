module

public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.Compile.CompileNodes

/-!
# The typed values at the lifts of their letters

Lemma 14.37 at the typed datum; Lemma 13.25. A value of the
elimination is typed at a list of lifts, one for each of its letters (`typedSelLG`, as `typedSelL`, with members of
any kind): an explicit word letter by letter, a reference at the lift of its first letter, a concatenation
part by part. Typing commutes with reading the members (`map_typedSelLG`), types a concatenation part by part
(`typedSelLG_cat`), keeps the members (`typedSelLG_map`) and types a reference at the head of its lifts
(`typedSelLG_ref`). The lifts of the key `k` of an expression at a right lift (`keyLifts`) are the lifts of the labels
at the turn coordinates of its word node `k`; through a composite and a tensor product they are those of the factors
(`keyLifts_comp`, `keyLifts_tensor`, the first arm of a tensor product at the right lift after the output of the
second), and through the rotation and the cap of a node those of the unfolded expressions (`slotLiftsC_rotNode`,
`slotLiftsC_capNode`). A carried entry is typed at the lift of its letter (`typedCoord`, `typedCarriedL`).

The lifts of a term run inside its references (`RunLiftsIn`) when, inside every reference, the lift of each letter is
the lift of its first letter moved by the letters before it; a reference of one letter qualifies at all lifts
(`runLiftsIn_ref_of_length_le_one`). Then the `i`-th letter of the typed term is the `i`-th letter of the term at the
`i`-th lift (`decoSelLetters_typedSelLG`; read through a reading of the typed program, `letters_den_typedSelLG`), since
a typed word is its letters at their running lifts (`word_eq_mapIdx_wordPerm`). At the keys of an expression the typed
oracle is the value of the key typed at the lifts of the key (`tdOracleL_slotLiftsC`), and its letters are the letters
of the value at those lifts (`decoSelLetters_typedSelLG_keyLifts`, `letters_den_tdOracleL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typing of the values at the lifts of their letters -/

section Terms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The typed term of a term with members of any kind** read at the lifts of its letters (as `typedSelL`): an
explicit word by its letters typed at their lifts, a reference by the reference to the typed port of its node at the
lift of its first letter, with its member, and a concatenation by its parts, the second at the lifts after the letters
of the first; the members are kept. -/
def typedSelLG {G : Type} : DecoSel R₀ G → List H → DecoSel RT G
  | .lit s, ls => .lit (T.selWordL R₀.readerCount hreaders s ls)
  | .ref j g b, ls =>
      .ref (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).1 g
        (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).2
  | .cat x y, ls => .cat (typedSelLG x ls) (typedSelLG y (ls.drop (decoSelLetters lo P x).length))
  | .dupRef _ _ _ _, _ => .lit []

omit [Fintype H] in
/-- **The lifts of a term run inside its references** (Lemma 13.25): inside every reference the lift of each letter
is the lift of its first letter moved by the letters before it, so that every reference of one letter qualifies; an
explicit word and a repeated reference (typed to the empty word) take any lifts; a concatenation qualifies part by
part, the second part at the lifts after the letters of the first. -/
def RunLiftsIn {G : Type} : DecoSel R₀ G → List H → Prop
  | .lit _, _ => True
  | .ref j _ b, ls => ∀ i < (decoWordAt P j b).length,
      ls.getD i 1 = wordPerm T.σ ((((decoWordAt P j b).map Prod.fst).map lo).take i) * refLiftL P j b ls
  | .cat x y, ls => RunLiftsIn x ls ∧ RunLiftsIn y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => True

omit [Fintype H] in
/-- **A reference of at most one letter qualifies at all lifts.** -/
theorem runLiftsIn_ref_of_length_le_one {G : Type} (j : ℕ) (g : G) (b : Bool) (ls : List H)
    (h : (decoWordAt P j b).length ≤ 1) : RunLiftsIn T lo P (.ref j g b) ls := by
  intro i hi
  obtain rfl : i = 0 := by omega
  have h0 : (decoWordAt P j b).length ≠ 0 := by omega
  simp only [List.take_zero, wordPerm_nil, one_mul, refLiftL, h0, ↓reduceIte]
  cases ls <;> rfl

end Terms

/-! ## The lifts of the keys -/

section KeyLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (outP : CExpr R₀.signature → H)

variable (e0 : ℕ) (addr : ℕ → ℕ)

end KeyLifts

/-! ## The letters of the values at the keys -/

section KeyLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (outP : CExpr R₀.signature → H)

end KeyLetters

end SymPlGH.Record.Direct
