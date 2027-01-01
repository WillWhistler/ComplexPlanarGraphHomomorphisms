module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.TD.TDStripProg

/-!
# The strip value of the oracle of the route at an empty strip node

See Lemma 14.37, at the lifts of the letters (Lemma 14.37).

At a strip table whose listed value reads an empty node `n` forward and then as its dual, the letter midpoint of the
value is `0` (`midRefs_strip_nil`), so the table split by the kinds of the word nodes reads the empty word and then the
two readings of `n`; both readings have no letters, so the typed oracle reads the typed copy of `n` at the unit lift
in both orientations (`tdOracleL_normTurns_strip_nil`). With the nonempty case (`tdOracleL_normTurns_strip`) the
typed oracle at every strip node is the strip value of the program of the strips (`tdOracleL_normTurns_stripVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Nil

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

omit [Fintype H] in
/-- **A strip value of one empty node splits before its readings.** -/
theorem stripNorm_pair_nil {G : Type} (n : ℕ) (x : G) (hn : P.len n = 0) :
    stripNorm P.len (DecoSel.cat (R := R₀) (.ref n x true) (.ref n x false)) =
      .cat (.lit []) (.cat (.ref n x true) (.cat (.ref n x false) (.lit []))) := by
  have hm : midRefs P.len (DecoSel.cat (R := R₀) (.ref n x true) (.ref n x false)) = 0 := by
    unfold midRefs
    have : ((DecoSel.cat (R := R₀) (.ref n x true) (.ref n x false)).refs.map fun r => P.len r.1).sum / 2 = 0 := by
      simp [DecoSel.refs, hn]
    rw [this]
    simp [DecoSel.refs, refsWithin]
  have hne : (DecoSel.cat (R := R₀) (.ref n x true) (.ref n x false)).refs ≠ [] := by simp [DecoSel.refs]
  unfold stripNorm
  simp only [hne, ↓reduceIte]
  rw [hm]
  rfl

/-- **The strip value of the typed oracle at an empty strip node** (Lemma 14.37): when the listed value at a key of kind
`3` reads an empty node `n` forward and then as its dual under the address `0` and `val 0 = 1`, the typed value is the
empty word, then the references under the unit to the typed copy of `n` at the unit lift in both orientations, and the
empty word. -/
theorem tdOracleL_normTurns_strip_nil (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (val : ℕ → RT.Perms)
    (hval : val 0 = 1) (lifts : List (List H)) (off n : ℕ)
    (hlk : (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false))
    (hk : kinds.getD off 0 = 3) (hn : P.len n = 0) :
    tdOracleL T lo hreaders₀ P (tableOracle (normTurns P.len kinds Tm) val) lifts off =
      .cat (.lit []) (.cat (.ref (typedAddr n (1 : H)) 1 true)
        (.cat (.ref (typedAddr n (1 : H)) 1 false) (.lit []))) := by
  have hsome : Tm.lookup off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tm.lookup off with
    | none => rw [h] at hlk; simp at hlk
    | some σ => rw [h] at hlk; exact congrArg some hlk
  have hlk' : (normTurns P.len kinds Tm).lookup off =
      some (.cat (.lit []) (.cat (.ref n 0 true) (.cat (.ref n 0 false) (.lit [])))) := by
    rw [lookup_normTurns, hsome, hk, Option.map_some, normAt_strip, stripNorm_pair_nil P n 0 hn]
  have hw : P.word n = [] := List.length_eq_zero_iff.mp hn
  have hl : ∀ b, (decoWordAt P n b).length = 0 := fun b => by rw [length_decoWordAt]; exact hn
  unfold tdOracleL tableOracle
  rw [hlk']
  simp [DecoSel.map, hval, typedSelL, refLiftL, hl, typedDecoPort, hw, LiftedLetters.selWordL]

end Nil

end SymPlGH.Record.Direct
