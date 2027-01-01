module

public import SymPlGH.Even.Direct.Elim.ElimOwnerLifts
public import SymPlGH.Even.Direct.Typed.TypedWordProgram

/-!
# The leaves of a compiled recipe are untwisted

Lemmas 13.19 and 13.25 (`d_f = 1` at the word constructors), on the owner recipes of Lemma 14.37.

The word nodes and the readers of a compiled recipe other than its tables have input and output words of one
permutation: the readers and the identities read their letters, a cup and a cap read a word beside its dual, of
inverse permutation when the dual letters permute by the inverse. So a compiled recipe whose tables are untwisted has
untwisted leaves (`leavesUntwisted_recipeC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- A tensor of expressions with untwisted leaves has untwisted leaves. -/
theorem leavesUntwisted_tensorList : ∀ (cs : List (CExpr R₀.signature)) (e : CExpr R₀.signature),
    (∀ c ∈ cs, LeavesUntwisted T X ws c) → tensorList cs = some e → LeavesUntwisted T X ws e
  | [], _, _, h => by simp [tensorList] at h
  | [c], e, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, e, hc, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨e', he', rfl⟩ := h
      exact ⟨hc c List.mem_cons_self,
        leavesUntwisted_tensorList (c' :: cs) e' (fun x hx => hc x (List.mem_cons_of_mem _ hx)) he'⟩

/-- Fresh pieces have untwisted leaves. -/
theorem leavesUntwisted_freshPieces (fl : List Bool) (cs : List ℕ) :
    ∀ c ∈ List.zipWith (freshPiece NT.readLetter ws) fl cs, LeavesUntwisted T X ws c := by
  intro c hc
  rw [List.zipWith_eq_zipWith_take_min, List.mem_iff_getElem] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  simp only [List.getElem_zipWith]
  unfold freshPiece
  split_ifs
  · exact ⟨rfl, rfl⟩
  · rfl

/-- **A coupon of list `1` of a recipe has untwisted leaves** when its table is untwisted. -/
theorem leavesUntwisted_couponExpr_listOne {l s t : ℕ} (hL : NT.listOne l = true)
    (htab : wordPerm T.σ ((ws.word t).map X.letterOf) = wordPerm T.σ ((ws.word s).map X.letterOf)) :
    LeavesUntwisted T X ws (couponExpr NT ws l s t) := by
  have ht : LeavesUntwisted T X ws (.table l (s, false) (t, false) : CExpr R₀.signature) := htab
  have htE : LeavesUntwisted T X ws (tableExpr NT ws l s t) := by
    unfold tableExpr
    cases hf : freshReadOf NT ws l s t with
    | none => exact ht
    | some e =>
        refine ⟨ht, ?_⟩
        unfold freshReadOf at hf
        split_ifs at hf
        exact leavesUntwisted_tensorList T X ws _ _ (leavesUntwisted_freshPieces T X ws NT _ _) hf
  unfold couponExpr
  simp only [hL, ite_true]
  cases hi : inReadOf NT ws l s t with
  | none => exact htE
  | some ri =>
      refine ⟨?_, htE⟩
      unfold inReadOf at hi
      split at hi
      · simp at hi
      · split_ifs at hi
        exact leavesUntwisted_tensorList T X ws _ _ (leavesUntwisted_freshPieces T X ws NT _ _) hi

/-- **A compiled cap with the readers of its cuts has untwisted leaves.** -/
theorem leavesUntwisted_cutCap (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (letter : ℕ × Bool → Fin R₀.letters) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), LeavesUntwisted T X ws (cutCap letter A ts : CExpr R₀.signature)
  | [] => by
      show wordPerm T.σ [] = wordPerm T.σ ((WordNode.dualWord (portWordAt ws (A, false)) ++
        portWordAt ws (A, false)).map X.letterOf)
      rw [List.map_append, wordPerm_append, SymPlGH.Record.Direct.wordPerm_dualWord hmate]
      simp
  | t :: ts => ⟨⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, leavesUntwisted_cutCap hmate letter A ts⟩

/-- **A compiled recipe whose tables are untwisted has untwisted leaves** Lemmas 13.19 and 13.25: its readers,
identities, cups and caps are untwisted when the dual letters permute by the inverse. -/
theorem leavesUntwisted_recipeC (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) :
    ∀ r : Recipe, (∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      wordPerm T.σ ((ws.word (ra c.2.2)).map X.letterOf) = wordPerm T.σ ((ws.word (ra c.2.1)).map X.letterOf)) →
    LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r)
  | .coupon l s t, htab => by
      simp only [recipeC, translateRecipeCut]
      cases hL : NT.listOne l
      · unfold couponExpr
        simp only [hL, Bool.false_eq_true, ite_false]
        cases hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | none => rfl
        | some k =>
            simp only
            cases decoderLeg NT ws l (ra t) k with
            | none => exact ⟨rfl, trivial, rfl⟩
            | some _ => exact ⟨rfl, trivial, rfl, rfl⟩
      · exact leavesUntwisted_couponExpr_listOne T X ws NT hL (htab (l, s, t) (by simp [recipeTriples]) hL)
  | .identity _, _ => rfl
  | .cup w, _ => by
      show wordPerm T.σ ((portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).map
        X.letterOf) = wordPerm T.σ []
      rw [List.map_append, wordPerm_append, SymPlGH.Record.Direct.wordPerm_dualWord hmate]
      simp
  | .cap w, _ => leavesUntwisted_cutCap T X ws hmate _ _ _
  | .comp f g, htab =>
      ⟨leavesUntwisted_recipeC hmate f (fun c hc => htab c (by simp [recipeTriples, hc])),
        leavesUntwisted_recipeC hmate g (fun c hc => htab c (by simp [recipeTriples, hc]))⟩
  | .tensor f g, htab =>
      ⟨leavesUntwisted_recipeC hmate f (fun c hc => htab c (by simp [recipeTriples, hc])),
        leavesUntwisted_recipeC hmate g (fun c hc => htab c (by simp [recipeTriples, hc]))⟩

end SymPlGH.Record.Direct
