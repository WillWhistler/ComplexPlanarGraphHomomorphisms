module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# The pairs of the steps of a chain of letters (Section 14.10, Lemma 14.47; Lemma 14.37)

Along a band, the letter `k` of the target of the first arm of a composite passes into the source of its second arm
and is moved by the top labels of the tensor products whose first arms it enters (`stepPerm`). On the global slots
this move follows the list of the pair of the band (`srcPair`), from the typed letter of the letter at its lift in the
target of the first arm to its typed letter at its lift in the leaf of the second arm that reads it
(`follows_stepPerm_band`); the pair is the same for all the letters of a block (`srcPair_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **The move of a band follows the list of its pair** (Lemma 14.47): at the composite `i` of an expression
read at the right lift `ρ`, `e` its right lift, arms, first variable and first leaf, the letter `k` of the source of the
second arm, of letter `a`, is moved along the band by the list of `srcPair`, from its typed letter at its lift in the
target of the first arm to its typed letter at its lift in the leaf that reads it. -/
theorem follows_stepPerm_band [RT.PrincipalReaders] (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (i k : ℕ)
    {e : H × CExpr R₀.signature × CExpr R₀.signature × ℕ × ℕ} (he : (compInfo (outP := outP) ρ c 0 0)[i]? = some e)
    (htyp : outLettersC X ws e.2.1 = inLettersC X ws e.2.2.1) {a : Fin R₀.letters}
    (ha : (inLettersC X ws e.2.2.1)[k]? = some a) :
    Follows (stepPerm T code act inProgram outP X ws ρ c y (.band i k) true)
      (listHom hτ.act hτ.mul (srcPair hτ code inProgram outP X ws e.1 (permLift (inProgram e.2.2.1) e.1) e.2.2.1
        (e.2.2.2.1 + nVars e.2.1) y k))
      (T.lo (wordPerm T.σ ((outLettersC X ws e.2.1).take k) * permLift (outP e.2.1) e.1) a)
      (T.lo (movesEnd (wordPerm T.σ ((inLettersC X ws e.2.2.1).take k) * permLift (inProgram e.2.2.1) e.1)
        (srcMovesL T code act inProgram outP X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k)) a) := by
  have hstep : stepPerm T code act inProgram outP X ws ρ c y (.band i k) true =
      movesPerm (srcMoves T code act inProgram outP X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k) := by
    simp only [stepPerm, ite_true, stepMoves, bandMoves]
    rw [compMoves_eq_compInfo code act ρ c 0 y 0, List.getD_eq_getElem?_getD, List.getElem?_map,
      he]
    rfl
  have hl : wordPerm T.σ ((outLettersC X ws e.2.1).take k) * permLift (outP e.2.1) e.1 =
      wordPerm T.σ ((inLettersC X ws e.2.2.1).take k) * permLift (inProgram e.2.2.1) e.1 := by
    rw [htyp, hout, hin, htyp]
  rw [hstep, srcMoves_eq_lifts T code act inProgram outP X ws _ _ _ y k ha, hl]
  exact follows_movesPair hτ a _ _

/-! ## Crossings -/

/-- **The pair of a change of lift**: no move, the twist from the lift `l` to the lift `l'`. -/
def liftPair (l l' : H) : RT.Perms ⋊[actHom hτ.act hτ.mul] H := ⟨1, l'⁻¹ * l⟩

/-- **The identity follows the list of a change of lift** from the typed letter of an untyped letter at one lift to
its typed letter at the other. -/
theorem follows_liftPair [RT.PrincipalReaders] (l l' : H) (a : Fin R₀.letters) :
    Follows (1 : Equiv.Perm ℕ) (listHom hτ.act hτ.mul (liftPair hτ l l')) (T.lo l a) (T.lo l' a) := by
  have h := follows_twist hτ (l'⁻¹ * l) l a
  have hl : l * (l'⁻¹ * l)⁻¹ = l' := by group
  rw [hl] at h
  have h1 : RT.slotSigma (1 : RT.Perms) = 1 := by
    ext x
    · rfl
    · rfl
  rw [listHom_apply]
  simpa [liftPair, h1] using h

/-- **A crossing does not move the positions.** -/
theorem stepPerm_cross (ρ : H) (c : CExpr R₀.signature)
    (y : List (Fin d)) (o j : ℕ) (dir : Bool) :
    stepPerm T code act inProgram outP X ws ρ c y (.cross o j) dir = 1 := by
  cases dir <;> simp [stepPerm, stepMoves, movesPerm]

/-- **The pair of a change of lift is the same for the letters of a block passed by a crossing**: when the letters of
the target at the places `j + q` continue the letters of the source at the places `j' + q`, the lifts of the two
sides, after the letters before them, differ by the same twist. -/
theorem liftPair_shift (src tgt : List (Fin R₀.letters)) (ls lt : H) (j j' p : ℕ)
    (h : ∀ q < p, src[j' + q]? = tgt[j + q]?) :
    liftPair hτ (wordPerm T.σ (src.take (j' + p)) * ls) (wordPerm T.σ (tgt.take (j + p)) * lt) =
      liftPair hτ (wordPerm T.σ (src.take j') * ls) (wordPerm T.σ (tgt.take j) * lt) := by
  have hseg : (src.drop j').take p = (tgt.drop j).take p := by
    apply List.ext_getElem?
    intro q
    by_cases hq : q < p
    · rw [List.getElem?_take_of_lt hq, List.getElem?_take_of_lt hq, List.getElem?_drop, List.getElem?_drop]
      exact h q hq
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  unfold liftPair
  rw [List.take_add, List.take_add, wordPerm_append, wordPerm_append, hseg]
  congr 1
  group

/-- **Every letter of a block crossing a band follows the pair of the band at the place of the first letter**
(Lemma 14.47): when the places `k` and `k'` of the source of the second arm are read by the same leaf, the
move of the letter at `k'` follows the list of the pair of the band at `k`. -/
theorem follows_stepPerm_band_block [RT.PrincipalReaders] (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (i k k' : ℕ)
    {e : H × CExpr R₀.signature × CExpr R₀.signature × ℕ × ℕ} (he : (compInfo (outP := outP) ρ c 0 0)[i]? = some e)
    (htyp : outLettersC X ws e.2.1 = inLettersC X ws e.2.2.1) {a : Fin R₀.letters}
    (ha : (inLettersC X ws e.2.2.1)[k']? = some a) (hk : k < inLen ws e.2.2.1) (hk' : k' < inLen ws e.2.2.1)
    (hleaf : ((runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1))[k]?).map (fun p => p.1.1) =
      ((runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1))[k']?).map (fun p => p.1.1)) :
    Follows (stepPerm T code act inProgram outP X ws ρ c y (.band i k') true)
      (listHom hτ.act hτ.mul (srcPair hτ code inProgram outP X ws e.1 (permLift (inProgram e.2.2.1) e.1) e.2.2.1
        (e.2.2.2.1 + nVars e.2.1) y k))
      (T.lo (wordPerm T.σ ((outLettersC X ws e.2.1).take k') * permLift (outP e.2.1) e.1) a)
      (T.lo (movesEnd (wordPerm T.σ ((inLettersC X ws e.2.2.1).take k') * permLift (inProgram e.2.2.1) e.1)
        (srcMovesL T code act inProgram outP X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k')) a) := by
  rw [srcPair_eq hτ code inProgram outP X ws e.1 _ e.2.2.1 _ y
    (sameBranch_of_leaf ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1) k k' hk hk' hleaf)]
  exact follows_stepPerm_band hτ code hin hout ρ c y i k' he htyp ha

end SymPlGH.Paper.Section14Record
