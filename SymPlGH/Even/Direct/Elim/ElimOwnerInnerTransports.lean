module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerTyped
public import SymPlGH.Even.Direct.Elim.ElimOwnerReaders

/-!
# The currents of a transport are read at their places

Lemma 14.34 (a transport `β_(X,M) : XM → NX` has a separate position at each of
`M, N`. The two strands end there), at the typed datum (Lemma 14.37).

At a table of list `1` whose first output piece is fresh and of one letter, the reader of its new current, the first
variable after the readers of its read inputs, reads the first letter of its output at the lift of its place
(`readerLift_freshHead`); at a table reading only its last input piece, of one letter, the reader of its current
argument, its first variable, reads the last letter of its input at the lift of its place (`readerLift_readLast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Transports

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}

omit [Group H] in
/-- Expressions side by side, at least one, are one expression. -/
theorem exists_tensorList_eq : ∀ (l : List (CExpr R₀.signature)), l ≠ [] → ∃ e, tensorList l = some e
  | [], h => absurd rfl h
  | [c], _ => ⟨c, rfl⟩
  | c :: c' :: cs, _ => by
      obtain ⟨e, he⟩ := exists_tensorList_eq (c' :: cs) (List.cons_ne_nil _ _)
      exact ⟨.tensor c e, by simp [tensorList, he]⟩

/-- The variables of an expression are as many as its variable kinds. -/
theorem length_varLifts_eq_nVars (c : CExpr R₀.signature) (ρ : H) : (varLifts T X ws c ρ).length = nVars c := by
  rw [length_varLifts, length_liftVarKinds]

/-- **The reader of the new current of a table** (Lemma 14.34): at a table of list `1` whose first output
piece is fresh and of one letter, its read pieces of one letter, the first variable after the readers of its read
inputs reads the first letter of its output at the lift of its place. -/
theorem readerLift_freshHead {c : ℕ × ℕ × ℕ} (hl : NT.listOne c.1 = true)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hpos : 0 < (spinePieces ws (ra c.2.2)).length)
    (hlen : (pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).length = (spinePieces ws (ra c.2.2)).length)
    (h0 : (pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).getD 0 false = true)
    (hone : ∀ p ∈ (pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).zip (spinePieces ws (ra c.2.2)), p.1 = true →
      (ws.word p.2).length = 1) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[inVars NT ws c.1 (ra c.2.1) (ra c.2.2)]? =
      some (some (X.letterOf ((ws.word (ra c.2.2)).getD 0 (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ ((c.2.2, 0), false)) := by
  set fl := pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2) with hfl
  set cs := spinePieces ws (ra c.2.2) with hcs
  have hany : fl.any id = true := by
    rw [List.any_eq_true]
    exact ⟨true, by
      rw [List.getD_eq_getElem _ _ (by omega)] at h0
      rw [← h0]
      exact List.getElem_mem _, rfl⟩
  obtain ⟨fr, hfr⟩ := exists_tensorList_eq (List.zipWith (freshPiece NT.readLetter ws) fl cs)
    (List.ne_nil_of_length_pos (by simp [List.length_zipWith]; omega))
  have hfresh : freshReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) = some fr := by
    simp only [freshReadOf, ← hfl, ← hcs, hany, ↓reduceIte, hfr]
  have hin : (((inReadOf NT ws c.1 (ra c.2.1) (ra c.2.2)).map fun ri => varLifts T X ws ri ρ).getD []).length =
      inVars NT ws c.1 (ra c.2.1) (ra c.2.2) := by
    unfold inVars
    cases inReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) with
    | none => rfl
    | some ri => exact length_varLifts_eq_nVars ri ρ
  rw [varLifts_couponExpr_listOne T X ws NT hl, ← hin, List.getElem?_append_right (le_refl _), Nat.sub_self,
    hfresh, Option.map_some, Option.getD_some, varLifts_tensorList T X ws ρ _ fr hfr]
  have key := getElem?_liftsAlong_fresh T X ws NT.readLetter hrl ρ fl cs hlen hone 0 hpos h0
  simp only [List.take_zero, List.count_nil, List.drop_zero] at key
  rw [key]
  have hw : cs.flatMap (fun c => (ws.word c).map X.letterOf) = (ws.word (ra c.2.2)).map X.letterOf := by
    rw [← List.map_flatMap, hcs, flatMap_spinePieces]
  have hhead : (ws.word cs[0]).headD (0, false) = (ws.word (ra c.2.2)).getD 0 (0, false) := by
    have hz : (fl[0]'(by omega), cs[0]) ∈ fl.zip cs := by
      have h := List.getElem_mem (show 0 < (fl.zip cs).length by simp [List.length_zip]; omega)
      rwa [List.getElem_zip] at h
    have h1 := hone _ hz (by
      rw [List.getD_eq_getElem _ _ (by omega)] at h0
      exact h0)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    have hcons : cs[0] :: cs.drop 1 = cs :=
      (List.cons_getElem_drop_succ (l := cs) (h := hpos)).trans List.drop_zero
    have hsplit : ws.word (ra c.2.2) = ws.word cs[0] ++ (cs.drop 1).flatMap ws.word := by
      rw [← flatMap_spinePieces ws (ra c.2.2), ← hcs, ← List.flatMap_cons, hcons]
    rw [hsplit, ha]
    rfl
  rw [hw, hhead]
  simp [endLift, placeLift_eq_drop, outLettersC, portWordAt]

/-- **The reader of the current argument of a table** (Lemma 14.34): at a table of list `1` reading only its last input
piece, of one letter, its first variable reads the last letter of its input at the lift of its place. -/
theorem readerLift_readLast {c : ℕ × ℕ × ℕ} (hl : NT.listOne c.1 = true) (hst : c.2.1 ≠ c.2.2)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) {ri : CExpr R₀.signature}
    (hri : inReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) =
      tensorList (List.zipWith (freshPiece NT.readLetter ws) (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2))
        (spinePieces ws (ra c.2.1))))
    (hsome : inReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) = some ri)
    {k : ℕ} (hk : k + 1 = (spinePieces ws (ra c.2.1)).length)
    (hkf : (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).getD k false = true)
    (hbefore : ((pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).take k).count true = 0)
    (hlast : (ws.word (spinePieces ws (ra c.2.1))[k]).length = 1)
    (hone : ∀ p ∈ (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).zip (spinePieces ws (ra c.2.1)), p.1 = true →
      (ws.word p.2).length = 1) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[0]? =
      some (some (X.letterOf ((ws.word (ra c.2.1)).getD ((ws.word (ra c.2.1)).length - 1) (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ
          ((c.2.1, (ws.word (ra c.2.1)).length - 1), true)) := by
  set fl := pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2) with hfl
  set cs := spinePieces ws (ra c.2.1) with hcs
  have hlen : fl.length = cs.length := by simp [hfl, pieceInFlags, hcs]
  have hkc : k < cs.length := by omega
  have key := getElem?_liftsAlong_fresh T X ws NT.readLetter hrl ρ fl cs hlen hone k hkc hkf
  rw [hbefore] at key
  have hvl : varLifts T X ws ri ρ = liftsAlong T X ws ρ (List.zipWith (freshPiece NT.readLetter ws) fl cs) :=
    varLifts_tensorList T X ws ρ _ ri (hri.symm.trans hsome)
  have hpos : 0 < (varLifts T X ws ri ρ).length := by
    rw [hvl]
    exact (List.getElem?_eq_some_iff.mp key).1
  rw [varLifts_couponExpr_listOne T X ws NT hl, hsome, Option.map_some, Option.getD_some,
    List.getElem?_append_left hpos, hvl, key]
  -- the last piece is the last letter of the input
  have hlast' : (ws.word cs[k]).length = 1 := hlast
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlast'
  have hdrop : cs.drop k = [cs[k]] := by
    rw [List.drop_eq_getElem_cons hkc, List.drop_eq_nil_of_le (by omega)]
  have hsplit : ws.word (ra c.2.1) = (cs.take k).flatMap ws.word ++ [a] := by
    have h1 : cs.flatMap ws.word = (cs.take k).flatMap ws.word ++ (cs.drop k).flatMap ws.word := by
      rw [← List.flatMap_append, List.take_append_drop]
    rw [← flatMap_spinePieces ws (ra c.2.1), ← hcs, h1, hdrop]
    simp [ha]
  have hlenW : (ws.word (ra c.2.1)).length - 1 = ((cs.take k).flatMap ws.word).length := by
    rw [hsplit]
    simp
  rw [hdrop]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [ha, List.headD_cons, List.map_cons, List.map_nil]
  simp only [endLift, hst, ↓reduceIte, placeLift_eq_drop]
  rw [hlenW]
  simp [outLettersC, portWordAt, hsplit, List.getD_eq_getElem?_getD]

end Transports

end SymPlGH.Record.Direct
