module

public import SymPlGH.Even.Direct.Elim.ElimTwists
public import SymPlGH.Even.Direct.TerminalFactors
public import SymPlGH.Even.Direct.Typed.TypedRecipeNodes

/-!
# The lifts of the ends of an owner recipe

Lemmas 14.34 and 14.37 (the position of a strand at a piece is its start carried along the strand, unchanged through
the continuations of Lemma 14.23 and moved by the list of each branch of the reference that it crosses), at the typed
datum (Lemma 14.24: an old letter `X` takes `λ` to `σ_X λ`; Lemma 13.25: the twist of a node and the tensor rule).

Read at the right lift `ρ`, the expression of an owner recipe sits every atom at a right lift: the two arms of a
composite at `ρ`, the first arm of a tensor product at the left lift of the output of the second. An end of a letter
of the recipe is read at the lift before its place in the word of its atom (`endLift`): the target ends of the recipe
at the lifts before their places in its output (`endLift_tgtEnds`), its source ends at the lifts before their places in
its input divided by the multipliers of the tensor products they enter (`endLift_srcEnds`), the leaves read at the
twists of their occurrences. Across the middle word of a composite the lift of an end is that of its partner times the
factor of the join (`endLift_join`), and the dual end of a letter of a cup or a cap is read at the lift after the letter
(`endLift_cup_dual`, `endLift_cap_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The lift before a place of a word -/

section Place

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- **The lift before the place `j` of a word read at the right lift `ρ`**: the permutation of the letters before the
place times the left lift of the word. -/
def placeLift (W : List (Fin n)) (ρ : H) (j : ℕ) : H := wordPerm σ (W.take j) * leftLift σ W ρ

/-- The places of the first part of a word are read at the left lift of the second part. -/
theorem placeLift_append_left (u v : List (Fin n)) (ρ : H) {j : ℕ} (hj : j ≤ u.length) :
    placeLift σ (u ++ v) ρ j = placeLift σ u (leftLift σ v ρ) j := by
  simp only [placeLift, List.take_append_of_le_length hj, leftLift_append]

/-- The places of the second part of a word are read at the right lift. -/
theorem placeLift_append_right (u v : List (Fin n)) (ρ : H) (j : ℕ) :
    placeLift σ (u ++ v) ρ (u.length + j) = placeLift σ v ρ j := by
  rw [placeLift, placeLift, List.take_length_add_append, wordPerm_append, leftLift_append, mul_assoc,
    wordPerm_mul_leftLift]

/-- **The permutation of a word around one of its letters**: the part after it, the letter, the part before it. -/
theorem wordPerm_split (u : List (Fin n)) {i : ℕ} (hi : i < u.length) :
    wordPerm σ u = wordPerm σ (u.drop (i + 1)) * σ u[i] * wordPerm σ (u.take i) := by
  conv_lhs => rw [← List.take_append_drop (i + 1) u, ← List.take_append_getElem hi]
  rw [wordPerm_append, wordPerm_append]
  simp [mul_assoc]

end Place

/-! ## The dual legs of the letters of cups and caps -/

section Duals

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {lo : Letter → Fin R₀.letters}

/-- The first letters of the genuine dual of a word, up to the dual of a letter, are the dual of the letters after
it. -/
theorem take_dualWord (w : Word) {i : ℕ} (hi : i < w.length) :
    (WordNode.dualWord w).take (w.length - 1 - i) = WordNode.dualWord (w.drop (i + 1)) := by
  unfold WordNode.dualWord
  rw [← List.map_take, List.take_reverse]
  congr 3
  omega

variable (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- **The dual leg of a letter of a cup is read at the lift after the letter** Lemma 14.24, under the mate law. -/
theorem placeLift_cup_dual (w : Word) (ρ : H) {i : ℕ} (hi : i < w.length) :
    placeLift T.σ ((w ++ WordNode.dualWord w).map lo) ρ (2 * w.length - 1 - i) =
      T.σ (lo w[i]) * placeLift T.σ ((w ++ WordNode.dualWord w).map lo) ρ i := by
  unfold placeLift
  rw [leftLift_cupWord hmate]
  have e2 : 2 * w.length - 1 - i = (w.map lo).length + (w.length - 1 - i) := by simp; omega
  rw [e2, List.map_append, List.take_length_add_append, List.take_append_of_le_length (by simp; omega),
    ← List.map_take, take_dualWord w hi, wordPerm_append, wordPerm_dualWord hmate,
    wordPerm_split T.σ (w.map lo) (i := i) (by simpa using hi)]
  simp only [List.map_drop, List.getElem_map]
  group

include hmate in
/-- **The dual half of a letter of a cap is read at the lift after the letter** Lemma 14.24, under the mate law. -/
theorem placeLift_cap_dual (w : Word) (ρ : H) {i : ℕ} (hi : i < w.length) :
    placeLift T.σ ((WordNode.dualWord w ++ w).map lo) ρ (w.length - 1 - i) =
      T.σ (lo w[i]) * placeLift T.σ ((WordNode.dualWord w ++ w).map lo) ρ (w.length + i) := by
  unfold placeLift
  rw [leftLift_capWord hmate]
  have hd : ((WordNode.dualWord w).map lo).length = w.length := by simp [WordNode.dualWord]
  rw [List.map_append, List.take_append_of_le_length (by rw [hd]; omega), ← List.map_take, take_dualWord w hi,
    ← hd, List.take_length_add_append, wordPerm_append, wordPerm_dualWord hmate, wordPerm_dualWord hmate,
    wordPerm_split T.σ (w.map lo) (i := i) (by simpa using hi)]
  simp only [List.map_drop, List.getElem_map]
  group

end Duals

/-! ## The lifts of the ends -/

section Ends

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **The lift of an end of a letter of a recipe** read at the right lift `ρ` Lemmas 13.25 and 14.24: the lift before
its place in the word of its atom, the first arm of a tensor product read at the left lift of the output of the second;
a letter of a cup is read forward at its first end and dualized at its second, a letter of a cap dualized at its first
end and forward at its second. -/
def endLift : Recipe → H → (ℕ × ℕ) × Bool → H
  | .coupon _ s t, ρ, e =>
      if e.1.1 = t then placeLift T.σ (outLettersC X ws (.identity (ra t, false) : CExpr R₀.signature)) ρ e.1.2
      else placeLift T.σ (outLettersC X ws (.identity (ra s, false) : CExpr R₀.signature)) ρ e.1.2
  | .identity w, ρ, e => placeLift T.σ (outLettersC X ws (.identity (ra w, false) : CExpr R₀.signature)) ρ e.1.2
  | .cup w, ρ, e => placeLift T.σ (outLettersC X ws (.cup (ra w, false) : CExpr R₀.signature)) ρ
      (if e.2 then e.1.2 else 2 * (ws.word (ra w)).length - 1 - e.1.2)
  | .cap w, ρ, e => placeLift T.σ (inLettersC X ws (.cap (ra w, false) : CExpr R₀.signature)) ρ
      (if e.2 then (ws.word (ra w)).length - 1 - e.1.2 else (ws.word (ra w)).length + e.1.2)
  | .comp f g, ρ, e => if e.1.1 ∈ f.addresses then endLift f ρ e else endLift g ρ e
  | .tensor f g, ρ, e => if e.1.1 ∈ f.addresses then
      endLift f (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) e else endLift g ρ e

/-- **The compiled atoms of a recipe read the letters of their words**: every coupon its source and its target, every
cap with its cuts its word dualized and then forward. -/
def RecipeWordsC : Recipe → Prop
  | .coupon l s t => inLettersC X ws (couponExpr NT ws l (ra s) (ra t)) = (ws.word (ra s)).map X.letterOf ∧
      outLettersC X ws (couponExpr NT ws l (ra s) (ra t)) = (ws.word (ra t)).map X.letterOf
  | .identity _ => True
  | .cup _ => True
  | .cap w => inLettersC X ws (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) : CExpr R₀.signature) =
      inLettersC X ws (.cap (ra w, false) : CExpr R₀.signature)
  | .comp f g => RecipeWordsC f ∧ RecipeWordsC g
  | .tensor f g => RecipeWordsC f ∧ RecipeWordsC g

/-- **The ends of a recipe reading their letters dualized**: the second end of a letter of a cup, the first end of a
letter of a cap. -/
def endDual : Recipe → (ℕ × ℕ) × Bool → Bool
  | .cup _, e => !e.2
  | .cap _, e => e.2
  | .comp f g, e => if e.1.1 ∈ f.addresses then endDual f e else endDual g e
  | .tensor f g, e => if e.1.1 ∈ f.addresses then endDual f e else endDual g e
  | _, _ => false

variable {X ws NT ra cutsAt}

omit [Group H] in
/-- The letters at the output of the expression of a recipe are as many as the letters of its target. -/
theorem length_outLettersC_recipeC (ws0 : WordProgram) : ∀ r : Recipe,
    (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
    (outLettersC X ws (recipeC NT ws ra cutsAt r)).length = (Expr.tgtPos ws0 r).length
  | .coupon l s t, hlen, h => by
      simp only [recipeC, translateRecipeCut]
      rw [h.2]
      simp [Expr.tgtPos, Expr.length_posWord, hlen t (by simp [Expr.addresses])]
  | .identity w, hlen, _ => by
      simp [recipeC, translateRecipeCut, outLettersC, portWordAt, Expr.tgtPos, Expr.length_posWord,
        hlen w (by simp [Expr.addresses])]
  | .cup w, hlen, _ => by
      simp [recipeC, translateRecipeCut, outLettersC, portWordAt, Expr.tgtPos, Expr.length_posWord,
        WordNode.dualWord, hlen w (by simp [Expr.addresses])]
  | .cap w, _, _ => by
      simp only [recipeC, translateRecipeCut, Expr.tgtPos, List.length_nil]
      rw [outLettersC_cutCap]
      rfl
  | .comp f g, hlen, h => by
      simp only [recipeC, translateRecipeCut, outLettersC, Expr.tgtPos]
      exact length_outLettersC_recipeC ws0 g (fun a ha => hlen a (List.mem_append_right _ ha)) h.2
  | .tensor f g, hlen, h => by
      simp only [recipeC, translateRecipeCut, outLettersC, Expr.tgtPos, List.length_append]
      rw [length_outLettersC_recipeC ws0 f (fun a ha => hlen a (List.mem_append_left _ ha)) h.1,
        length_outLettersC_recipeC ws0 g (fun a ha => hlen a (List.mem_append_right _ ha)) h.2]

omit [Group H] in
/-- The letters at the input of the expression of a recipe are as many as the letters of its source. -/
theorem length_inLettersC_recipeC (ws0 : WordProgram) : ∀ r : Recipe,
    (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
    (inLettersC X ws (recipeC NT ws ra cutsAt r)).length = (Expr.srcPos ws0 r).length
  | .coupon l s t, hlen, h => by
      simp only [recipeC, translateRecipeCut]
      rw [h.1]
      simp [Expr.srcPos, Expr.length_posWord, hlen s (by simp [Expr.addresses])]
  | .identity w, hlen, _ => by
      simp [recipeC, translateRecipeCut, inLettersC, portWordAt, Expr.srcPos, Expr.length_posWord,
        hlen w (by simp [Expr.addresses])]
  | .cup _, _, _ => rfl
  | .cap w, hlen, h => by
      simp only [recipeC, translateRecipeCut]
      rw [show RecipeWordsC X ws NT ra cutsAt (.cap w) = _ from rfl] at h
      rw [h]
      simp [inLettersC, portWordAt, Expr.srcPos, Expr.length_posWord, WordNode.dualWord,
        hlen w (by simp [Expr.addresses])]
  | .comp f g, hlen, h => by
      simp only [recipeC, translateRecipeCut, inLettersC, Expr.srcPos]
      exact length_inLettersC_recipeC ws0 f (fun a ha => hlen a (List.mem_append_left _ ha)) h.1
  | .tensor f g, hlen, h => by
      simp only [recipeC, translateRecipeCut, inLettersC, Expr.srcPos, List.length_append]
      rw [length_inLettersC_recipeC ws0 f (fun a ha => hlen a (List.mem_append_left _ ha)) h.1,
        length_inLettersC_recipeC ws0 g (fun a ha => hlen a (List.mem_append_right _ ha)) h.2]

omit [Group H] in
/-- An end at the target of a recipe is an end of a letter of a word of the recipe. -/
theorem addr_of_tgtEnds {ws0 : WordProgram} {r : Recipe} {e : (ℕ × ℕ) × Bool} (h : e ∈ Expr.tgtEnds ws0 r) :
    e.1.1 ∈ r.addresses := by
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp (Expr.mem_positions_of_tgtEnds ws0 h)
  rw [(Expr.mem_posWord ws0).mp hx |>.1]
  exact hw

omit [Group H] in
/-- An end at the source of a recipe is an end of a letter of a word of the recipe. -/
theorem addr_of_srcEnds {ws0 : WordProgram} {r : Recipe} {e : (ℕ × ℕ) × Bool} (h : e ∈ Expr.srcEnds ws0 r) :
    e.1.1 ∈ r.addresses := by
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp (Expr.mem_positions_of_srcEnds ws0 h)
  rw [(Expr.mem_posWord ws0).mp hx |>.1]
  exact hw

/-- **The target ends of a recipe are read at the lifts before their places in its output** Lemmas 13.25 and 14.24: the
first arm of a tensor product reads its output at the left lift of the output of the second. -/
theorem endLift_tgtEnds (ws0 : WordProgram) : ∀ r : Recipe, r.addresses.Nodup →
    (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
    ∀ (ρ : H) (k : ℕ), k < (Expr.tgtPos ws0 r).length →
      endLift T X ws NT ra cutsAt r ρ ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)) =
        placeLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt r)) ρ k
  | .coupon l s t, _, hlen, h, ρ, k, hk => by
      have hk' : k < (ws0.word t).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      rw [tgtEnds_coupon_getD ws0 l s t k hk']
      simp only [endLift, ↓reduceIte, recipeC, translateRecipeCut]
      rw [h.2]
      rfl
  | .identity w, _, hlen, _, ρ, k, hk => by
      have hk' : k < (ws0.word w).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      have he : (Expr.tgtEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), true) := by
        simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, List.getD_eq_getElem?_getD, hk']
      rw [he]
      rfl
  | .cup w, _, hlen, _, ρ, k, hk => by
      have hn := hlen w (by simp [Expr.addresses])
      have hk' : k < 2 * (ws0.word w).length := by
        simp only [Expr.tgtPos, List.length_append, List.length_map, List.length_reverse,
          Expr.length_posWord] at hk
        omega
      rw [tgtEnds_cup_getD ws0 hk']
      by_cases h1 : k < (ws0.word w).length
      · simp only [h1, ↓reduceIte, endLift]
        rfl
      · simp only [h1, ↓reduceIte, endLift, Bool.false_eq_true]
        congr 1
        rw [hn]
        omega
  | .cap _, _, _, _, _, k, hk => by simp [Expr.tgtPos] at hk
  | .comp f g, hnd, hlen, h, ρ, k, hk => by
      have hmem : ((Expr.tgtEnds ws0 g).getD k ((0, 0), false)).1.1 ∈ g.addresses := by
        have hk' : k < (Expr.tgtEnds ws0 g).length := by simpa [Expr.tgtEnds, Expr.tgtPos] using hk
        refine addr_of_tgtEnds (ws0 := ws0) ?_
        rw [List.getD_eq_getElem _ _ hk']
        exact List.getElem_mem hk'
      have hnf : ((Expr.tgtEnds ws0 g).getD k ((0, 0), false)).1.1 ∉ f.addresses := fun hf =>
        List.disjoint_of_nodup_append hnd hf hmem
      have ht : Expr.tgtEnds ws0 (.comp f g) = Expr.tgtEnds ws0 g := rfl
      rw [ht]
      simp only [endLift, hnf, ↓reduceIte]
      exact endLift_tgtEnds ws0 g (List.nodup_append.mp hnd).2.1 (fun a ha => hlen a (List.mem_append_right _ ha))
        h.2 ρ k hk
  | .tensor f g, hnd, hlen, h, ρ, k, hk => by
      have hlf := length_outLettersC_recipeC ws0 f (fun a ha => hlen a (List.mem_append_left _ ha)) h.1
      have ht : Expr.tgtEnds ws0 (.tensor f g) = Expr.tgtEnds ws0 f ++ Expr.tgtEnds ws0 g := by
        simp [Expr.tgtEnds, Expr.tgtPos]
      have hlt : (Expr.tgtEnds ws0 f).length = (Expr.tgtPos ws0 f).length := by simp [Expr.tgtEnds]
      rw [ht]
      simp only [recipeC, translateRecipeCut, outLettersC]
      by_cases h1 : k < (Expr.tgtPos ws0 f).length
      · rw [List.getD_append _ _ _ _ (by rw [hlt]; exact h1)]
        have hmem : ((Expr.tgtEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
          refine addr_of_tgtEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ (by rw [hlt]; exact h1)]
          exact List.getElem_mem _
        simp only [endLift, hmem, ↓reduceIte]
        rw [endLift_tgtEnds ws0 f (List.nodup_append.mp hnd).1 (fun a ha => hlen a (List.mem_append_left _ ha))
          h.1 _ k h1, placeLift_append_left _ _ _ _ (by rw [hlf]; exact h1.le)]
      · have hk2 : k - (Expr.tgtPos ws0 f).length < (Expr.tgtPos ws0 g).length := by
          simp only [Expr.tgtPos, List.length_append] at hk
          omega
        rw [List.getD_append_right _ _ _ _ (by rw [hlt]; omega), hlt]
        have hk3 : k - (Expr.tgtPos ws0 f).length < (Expr.tgtEnds ws0 g).length := by
          simpa [Expr.tgtEnds] using hk2
        have hmem : ((Expr.tgtEnds ws0 g).getD (k - (Expr.tgtPos ws0 f).length) ((0, 0), false)).1.1 ∈
            g.addresses := by
          refine addr_of_tgtEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ hk3]
          exact List.getElem_mem _
        have hnf : ((Expr.tgtEnds ws0 g).getD (k - (Expr.tgtPos ws0 f).length) ((0, 0), false)).1.1 ∉
            f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hmem
        simp only [endLift, hnf, ↓reduceIte]
        rw [endLift_tgtEnds ws0 g (List.nodup_append.mp hnd).2.1 (fun a ha => hlen a (List.mem_append_right _ ha))
          h.2 ρ _ hk2]
        have e1 : k = (outLettersC X ws (recipeC NT ws ra cutsAt f)).length + (k - (Expr.tgtPos ws0 f).length) := by
          rw [hlf]; omega
        conv_rhs => rw [e1]
        rw [placeLift_append_right]

omit [Group H] in
/-- An end at the source of a coupon is an end of a letter of its source word. -/
theorem srcEnds_coupon_getD (ws0 : WordProgram) (l s t k : ℕ) (hk : k < (ws0.word s).length) :
    (Expr.srcEnds ws0 (.coupon l s t)).getD k ((0, 0), false) = ((s, k), false) := by
  simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, List.getD_eq_getElem?_getD, hk]

omit [Group H] in
/-- The source ends of an identity, read at an index in range, are the ends of its word. -/
theorem srcEnds_identity_getD (ws0 : WordProgram) (w k : ℕ) (hk : k < (ws0.word w).length) :
    (Expr.srcEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), false) := by
  simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, List.getD_eq_getElem?_getD, hk]

omit [Group H] in
/-- The source of a cap reads its word dualized, from its last letter, then forward. -/
theorem srcEnds_cap_getD (ws0 : WordProgram) {w k : ℕ} (hk : k < 2 * (ws0.word w).length) :
    (Expr.srcEnds ws0 (.cap w)).getD k ((0, 0), false) =
      if k < (ws0.word w).length then ((w, (ws0.word w).length - 1 - k), true)
      else ((w, k - (ws0.word w).length), false) := by
  unfold Expr.srcEnds
  rw [List.getD_eq_getElem?_getD]
  simp only [Expr.srcPos]
  by_cases h : k < (ws0.word w).length
  · rw [List.getElem?_append_left (by simpa [Expr.length_posWord] using h),
      List.getElem?_reverse (by simpa [Expr.length_posWord] using h)]
    simp only [List.length_map, Expr.length_posWord, List.getElem?_map]
    rw [Expr.getElem?_posWord ws0 (by omega)]
    simp [h]
  · rw [List.getElem?_append_right (by simp [Expr.length_posWord]; omega)]
    simp only [List.length_reverse, List.length_map, Expr.length_posWord, List.getElem?_map]
    rw [Expr.getElem?_posWord ws0 (by omega)]
    simp [h]

/-- **The leaves of the two arms of a composite** read at the twists of their occurrences, at the offsets of the
arms. -/
theorem leafTw_comp {f g : CExpr R₀.signature} {ρ : H} {base : ℕ} {leaf : ℕ → H}
    (h : ∀ j < (CExpr.varKinds (.comp f g)).length,
      leaf (base + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (.comp f g)).getD j none)) :
    (∀ j < (CExpr.varKinds f).length, leaf (base + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ f).getD j none)) ∧
      ∀ j < (CExpr.varKinds g).length, leaf (base + (CExpr.varKinds f).length + j) =
        varTwist T ((CExpr.occLifts (outPC T X ws) ρ g).getD j none) := by
  have hlf := CExpr.length_occLifts (outPC T X ws) ρ f
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h' := h j (by simp only [CExpr.varKinds, List.length_append]; omega)
    simp only [CExpr.occLifts] at h'
    rwa [List.getD_append _ _ _ _ (by omega)] at h'
  · have h' := h ((CExpr.varKinds f).length + j) (by simp only [CExpr.varKinds, List.length_append]; omega)
    simp only [CExpr.occLifts] at h'
    rw [← hlf, getD_append_length_add, hlf, ← Nat.add_assoc] at h'
    exact h'

/-- **The leaves of the two arms of a tensor product** read at the twists of their occurrences: the first arm at the
left lift of the output of the second. -/
theorem leafTw_tensor {f g : CExpr R₀.signature} {ρ : H} {base : ℕ} {leaf : ℕ → H}
    (h : ∀ j < (CExpr.varKinds (.tensor f g)).length,
      leaf (base + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (.tensor f g)).getD j none)) :
    (∀ j < (CExpr.varKinds f).length, leaf (base + j) =
        varTwist T ((CExpr.occLifts (outPC T X ws) (leftLift T.σ (outLettersC X ws g) ρ) f).getD j none)) ∧
      ∀ j < (CExpr.varKinds g).length, leaf (base + (CExpr.varKinds f).length + j) =
        varTwist T ((CExpr.occLifts (outPC T X ws) ρ g).getD j none) := by
  have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws g)⁻¹ * ρ) f
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h' := h j (by simp only [CExpr.varKinds, List.length_append]; omega)
    simp only [CExpr.occLifts] at h'
    rwa [List.getD_append _ _ _ _ (by omega)] at h'
  · have h' := h ((CExpr.varKinds f).length + j) (by simp only [CExpr.varKinds, List.length_append]; omega)
    simp only [CExpr.occLifts] at h'
    rw [← hlf, getD_append_length_add, hlf, ← Nat.add_assoc] at h'
    exact h'

/-- **The source ends of a recipe are read at the lifts before their places in its input, divided by their
multipliers** Lemmas 13.25 and 14.24, the leaves read at the twists of their occurrences: entering the first arm of a
tensor product an end is read at the left lift of the output of the second arm, which differs from that of its input by
the twist of the second arm, its top label. -/
theorem endLift_srcEnds (ws0 : WordProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) : ∀ r : Recipe,
    r.addresses.Nodup → (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
    ∀ (ρ : H) (offV : ℕ) (leaf fr : ℕ → H),
      (∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt r)).length,
        leaf (offV + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD j none)) →
      LetTyped X ws (recipeC NT ws ra cutsAt r) → LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r) →
      ∀ k < (Expr.srcPos ws0 r).length,
        endLift T X ws NT ra cutsAt r ρ ((Expr.srcEnds ws0 r).getD k ((0, 0), false)) *
            (srcMult NT ws ra cutsAt segs r offV k).eval leaf fr =
          placeLift T.σ (inLettersC X ws (recipeC NT ws ra cutsAt r)) ρ k
  | .coupon l s t, hnd, hlen, _, h, ρ, offV, leaf, fr, _, _, _, k, hk => by
      have hk' : k < (ws0.word s).length := by simpa [Expr.srcPos, Expr.length_posWord] using hk
      have hst : s ≠ t := by
        intro e
        simp [Expr.addresses, e] at hnd
      rw [srcEnds_coupon_getD ws0 l s t k hk']
      simp only [endLift, hst, ↓reduceIte, srcMult, AccTerm.eval, mul_one, recipeC, translateRecipeCut]
      rw [h.1]
      rfl
  | .identity w, _, _, _, _, ρ, offV, leaf, fr, _, _, _, k, hk => by
      have hk' : k < (ws0.word w).length := by simpa [Expr.srcPos, Expr.length_posWord] using hk
      rw [srcEnds_identity_getD ws0 w k hk']
      simp only [endLift, srcMult, AccTerm.eval, mul_one]
      rfl
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, k, hk => by simp [Expr.srcPos] at hk
  | .cap w, _, hlen, _, h, ρ, offV, leaf, fr, _, _, _, k, hk => by
      have hn := hlen w (by simp [Expr.addresses])
      have hk' : k < 2 * (ws0.word w).length := by
        simp only [Expr.srcPos, List.length_append, List.length_map, List.length_reverse,
          Expr.length_posWord] at hk
        omega
      rw [srcEnds_cap_getD ws0 hk']
      simp only [srcMult, AccTerm.eval, mul_one, recipeC, translateRecipeCut]
      rw [show RecipeWordsC X ws NT ra cutsAt (.cap w) = _ from rfl] at h
      rw [h]
      by_cases h1 : k < (ws0.word w).length
      · simp only [h1, ↓reduceIte, endLift]
        congr 1
        rw [hn]
        omega
      · simp only [h1, ↓reduceIte, endLift, Bool.false_eq_true]
        congr 1
        rw [hn]
        omega
  | .comp f g, hnd, hlen, hseg, h, ρ, offV, leaf, fr, hleaf, hlet, hu, k, hk => by
      have hk' : k < (Expr.srcEnds ws0 f).length := by simpa [Expr.srcEnds, Expr.srcPos] using hk
      have hmem : ((Expr.srcEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
        refine addr_of_srcEnds (ws0 := ws0) ?_
        rw [List.getD_eq_getElem _ _ hk']
        exact List.getElem_mem hk'
      have hs : Expr.srcEnds ws0 (.comp f g) = Expr.srcEnds ws0 f := rfl
      rw [hs]
      simp only [endLift, hmem, ↓reduceIte, srcMult]
      exact endLift_srcEnds ws0 segs f (List.nodup_append.mp hnd).1 (fun a ha => hlen a (List.mem_append_left _ ha))
        (fun a ha => hseg a (List.mem_append_left _ ha)) h.1 ρ offV leaf fr (fun j hj => by
          have h' := hleaf j (by simp only [recipeC, translateRecipeCut, CExpr.varKinds, List.length_append] at hj ⊢
                                 omega)
          simp only [recipeC, translateRecipeCut, CExpr.occLifts] at h'
          rwa [List.getD_append _ _ _ _ (by rw [CExpr.length_occLifts]; exact hj)] at h') hlet.1 hu.1 k hk
  | .tensor f g, hnd, hlen, hseg, h, ρ, offV, leaf, fr, hleaf, hlet, hu, k, hk => by
      have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws (recipeC NT ws ra cutsAt g))⁻¹ * ρ)
        (recipeC NT ws ra cutsAt f)
      have hlfF := length_inLettersC_recipeC ws0 f (fun a ha => hlen a (List.mem_append_left _ ha)) h.1
      have hsegF := length_segSrc ra segs ws0 f (fun a ha => hseg a (List.mem_append_left _ ha))
      have hlt : (Expr.srcEnds ws0 f).length = (Expr.srcPos ws0 f).length := rfl
      have hs : Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g := rfl
      -- the leaves of the two arms
      have hleafF : ∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length,
          leaf (offV + j) = varTwist T ((CExpr.occLifts (outPC T X ws)
            ((outPC T X ws (recipeC NT ws ra cutsAt g))⁻¹ * ρ) (recipeC NT ws ra cutsAt f)).getD j none) := by
        intro j hj
        have h' := hleaf j (by simp only [recipeC, translateRecipeCut, CExpr.varKinds, List.length_append] at hj ⊢
                               omega)
        simp only [recipeC, translateRecipeCut, CExpr.occLifts] at h'
        rwa [List.getD_append _ _ _ _ (by rw [hlf]; exact hj)] at h'
      have hleafG : ∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt g)).length,
          leaf (offV + (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length + j) =
            varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt g)).getD j none) := by
        intro j hj
        have h' := hleaf ((CExpr.varKinds (recipeC NT ws ra cutsAt f)).length + j)
          (by simp only [recipeC, translateRecipeCut, CExpr.varKinds, List.length_append] at hj ⊢; omega)
        simp only [recipeC, translateRecipeCut, CExpr.occLifts] at h'
        rw [← hlf, getD_append_length_add, hlf, ← Nat.add_assoc] at h'
        exact h'
      rw [hs]
      simp only [recipeC, translateRecipeCut, inLettersC]
      by_cases h1 : k < (Expr.srcPos ws0 f).length
      · rw [List.getD_append _ _ _ _ (by rw [hlt]; exact h1)]
        have hmem : ((Expr.srcEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
          refine addr_of_srcEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ (by rw [hlt]; exact h1)]
          exact List.getElem_mem _
        have hif : k < (f.segSrc segs ra).length := by rw [hsegF]; exact h1
        simp only [endLift, hmem, ↓reduceIte, srcMult, hif, AccTerm.eval]
        have ihf := endLift_srcEnds ws0 segs f (List.nodup_append.mp hnd).1
          (fun a ha => hlen a (List.mem_append_left _ ha)) (fun a ha => hseg a (List.mem_append_left _ ha)) h.1
          ((outPC T X ws (recipeC NT ws ra cutsAt g))⁻¹ * ρ) offV leaf fr hleafF hlet.1 hu.1 k h1
        have htw := eval_rootTerm_twist T X ws (recipeC NT ws ra cutsAt g) ρ
          (offV + nVars (recipeC NT ws ra cutsAt f)) leaf fr hleafG hlet.2 hu.2
        rw [htw, ← mul_assoc]
        change _ * (srcMult NT ws ra cutsAt segs f offV k).eval leaf fr * _ = _
        rw [show leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ =
          (outPC T X ws (recipeC NT ws ra cutsAt g))⁻¹ * ρ from rfl, ihf,
          placeLift_append_left _ _ _ _ (by rw [hlfF]; exact h1.le)]
        simp only [placeLift, nodeTwist, leftLift, outPC]
        group
      · have hk2 : k - (Expr.srcPos ws0 f).length < (Expr.srcPos ws0 g).length := by
          simp only [Expr.srcPos, List.length_append] at hk
          omega
        rw [List.getD_append_right _ _ _ _ (by rw [hlt]; omega), hlt]
        have hk3 : k - (Expr.srcPos ws0 f).length < (Expr.srcEnds ws0 g).length := hk2
        have hmem : ((Expr.srcEnds ws0 g).getD (k - (Expr.srcPos ws0 f).length) ((0, 0), false)).1.1 ∈
            g.addresses := by
          refine addr_of_srcEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ hk3]
          exact List.getElem_mem _
        have hnf : ((Expr.srcEnds ws0 g).getD (k - (Expr.srcPos ws0 f).length) ((0, 0), false)).1.1 ∉
            f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hmem
        have hif : ¬ k < (f.segSrc segs ra).length := by rw [hsegF]; exact h1
        simp only [endLift, hnf, ↓reduceIte, srcMult, hif]
        rw [hsegF, endLift_srcEnds ws0 segs g (List.nodup_append.mp hnd).2.1
          (fun a ha => hlen a (List.mem_append_right _ ha)) (fun a ha => hseg a (List.mem_append_right _ ha)) h.2
          ρ _ leaf fr hleafG hlet.2 hu.2 _ hk2]
        have e1 : k = (inLettersC X ws (recipeC NT ws ra cutsAt f)).length + (k - (Expr.srcPos ws0 f).length) := by
          rw [hlfF]; omega
        conv_rhs => rw [e1]
        rw [placeLift_append_right]

/-- **Across a join the lift of an end is that of its partner times the factor of the join** Lemmas 13.25 and 14.24,
the leaves read at the twists of their occurrences, at a join inside no table: across the middle word of a composite
the factor is the multiplier of the place of the second arm, or its inverse. -/
theorem endLift_join (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) : ∀ r : Recipe,
    r.addresses.Nodup → (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
    ∀ (ρ : H) (offV : ℕ) (leaf fr : ℕ → H),
      (∀ j < (CExpr.varKinds (recipeC NT ws ra cutsAt r)).length,
        leaf (offV + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD j none)) →
      LetTyped X ws (recipeC NT ws ra cutsAt r) → LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r) →
      ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
        (∀ c ∈ recipeTriples r, Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e ≠ some e') →
        endLift T X ws NT ra cutsAt r ρ e' *
            (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e).eval leaf fr =
          endLift T X ws NT ra cutsAt r ρ e
  | .coupon l s t, _, _, _, _, _, _, _, _, _, _, _, e, e', h, hnot =>
      absurd h (hnot (l, s, t) (by simp [recipeTriples]))
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [Expr.joinPartner] at h
  | .comp f g, hnd, hlen, hseg, h, ρ, offV, leaf, fr, hleaf, hlet, hu, e, e', hj, hnot => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have hlenF : ∀ a ∈ f.addresses, (ws.word (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      have hlenG : ∀ a ∈ g.addresses, (ws.word (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_right _ ha)
      have hsegF : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hseg a (List.mem_append_left _ ha)
      have hsegG : ∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hseg a (List.mem_append_right _ ha)
      have hnotF : ∀ c ∈ recipeTriples f, _ := fun c hc => hnot c (List.mem_append_left _ hc)
      have hnotG : ∀ c ∈ recipeTriples g, _ := fun c hc => hnot c (List.mem_append_right _ hc)
      obtain ⟨hleafF, hleafG⟩ := leafTw_comp T hleaf
      have haddr : ∀ {x x' : (ℕ × ℕ) × Bool} {q : Recipe}, Expr.joinPartner ws0 listOne tsrc q x = some x' →
          x.1.1 ∈ q.addresses ∧ x'.1.1 ∈ q.addresses := by
        intro x x' q hx
        obtain ⟨h1, h2⟩ := Expr.joinPartner_mem ws0 listOne tsrc q hx
        obtain ⟨w1, hw1, hx1⟩ := List.mem_flatMap.mp h1
        obtain ⟨w2, hw2, hx2⟩ := List.mem_flatMap.mp h2
        exact ⟨((Expr.mem_posWord ws0).mp hx1).1 ▸ hw1, ((Expr.mem_posWord ws0).mp hx2).1 ▸ hw2⟩
      rw [Expr.joinPartner_comp] at hj
      cases hjf : Expr.joinPartner ws0 listOne tsrc f e with
      | some x =>
          rw [hjf, Option.orElse_some] at hj
          obtain rfl := Option.some.inj hj
          obtain ⟨he, he'⟩ := haddr hjf
          simp only [endLift, he, he', ↓reduceIte, joinFactor, hjf, Option.isSome_some]
          exact endLift_join ws0 listOne tsrc segs f hf hlenF hsegF h.1 ρ offV leaf fr hleafF hlet.1 hu.1 e x hjf hnotF
      | none =>
          rw [hjf, Option.orElse_none] at hj
          cases hjg : Expr.joinPartner ws0 listOne tsrc g e with
          | some x =>
              rw [hjg, Option.orElse_some] at hj
              obtain rfl := Option.some.inj hj
              obtain ⟨he, he'⟩ := haddr hjg
              have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he
              have hnf' : x.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he'
              simp only [endLift, hnf, hnf', ↓reduceIte, joinFactor, hjf, hjg, Option.isSome_some,
                Option.isSome_none, Bool.false_eq_true]
              exact endLift_join ws0 listOne tsrc segs g hg hlenG hsegG h.2 ρ _ leaf fr hleafG hlet.2.1 hu.2
                e x hjg hnotG
          | none =>
              rw [hjg, Option.orElse_none] at hj
              have hlenFG : (Expr.tgtPos ws0 f).length = (Expr.srcPos ws0 g).length := by
                rw [← length_outLettersC_recipeC ws0 f hlenF h.1, ← length_inLettersC_recipeC ws0 g hlenG h.2]
                exact congrArg List.length hlet.2.2
              by_cases hT : e ∈ Expr.tgtEnds ws0 f
              · simp only [hT, ↓reduceIte] at hj
                set k := (Expr.tgtEnds ws0 f).idxOf e with hk
                have hkf : k < (Expr.tgtEnds ws0 f).length := List.idxOf_lt_length_of_mem hT
                have hkf' : k < (Expr.tgtPos ws0 f).length := by simpa [Expr.tgtEnds] using hkf
                have hkg : k < (Expr.srcPos ws0 g).length := hlenFG ▸ hkf'
                have he : (Expr.tgtEnds ws0 f).getD k ((0, 0), false) = e := by
                  rw [List.getD_eq_getElem _ _ hkf]
                  exact List.getElem_idxOf hkf
                have he' : (Expr.srcEnds ws0 g).getD k ((0, 0), false) = e' := by
                  rw [List.getD_eq_getElem?_getD, hj]
                  rfl
                have hmf : e.1.1 ∈ f.addresses := addr_of_tgtEnds (ws0 := ws0) hT
                have hmg : e'.1.1 ∈ g.addresses := by
                  refine addr_of_srcEnds (ws0 := ws0) ?_
                  rw [← he', List.getD_eq_getElem _ _ (show k < (Expr.srcEnds ws0 g).length from hkg)]
                  exact List.getElem_mem _
                have hnf' : e'.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hmg
                simp only [endLift, hmf, hnf', ↓reduceIte, joinFactor, hjf, hjg, Option.isSome_none,
                  Bool.false_eq_true, hT, ← hk]
                have h2 := endLift_srcEnds T ws0 segs g hg hlenG hsegG h.2 ρ _ leaf fr hleafG hlet.2.1 hu.2 k hkg
                have h1 := endLift_tgtEnds T ws0 f hf hlenF h.1 ρ k hkf'
                rw [he'] at h2
                rw [he] at h1
                rw [h2, h1, hlet.2.2]
              · simp only [hT, ↓reduceIte] at hj
                by_cases hS : e ∈ Expr.srcEnds ws0 g
                · simp only [hS, ↓reduceIte] at hj
                  set k := (Expr.srcEnds ws0 g).idxOf e with hk
                  have hkg : k < (Expr.srcEnds ws0 g).length := List.idxOf_lt_length_of_mem hS
                  have hkg' : k < (Expr.srcPos ws0 g).length := hkg
                  have hkf' : k < (Expr.tgtPos ws0 f).length := hlenFG ▸ hkg'
                  have he : (Expr.srcEnds ws0 g).getD k ((0, 0), false) = e := by
                    rw [List.getD_eq_getElem _ _ hkg]
                    exact List.getElem_idxOf hkg
                  have he' : (Expr.tgtEnds ws0 f).getD k ((0, 0), false) = e' := by
                    rw [List.getD_eq_getElem?_getD, hj]
                    rfl
                  have hmg : e.1.1 ∈ g.addresses := addr_of_srcEnds (ws0 := ws0) hS
                  have hmf : e'.1.1 ∈ f.addresses := by
                    refine addr_of_tgtEnds (ws0 := ws0) ?_
                    rw [← he', List.getD_eq_getElem _ _ (by simpa [Expr.tgtEnds] using hkf')]
                    exact List.getElem_mem _
                  have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hmg
                  simp only [endLift, hmf, hnf, ↓reduceIte, joinFactor, hjf, hjg, Option.isSome_none,
                    Bool.false_eq_true, hT, ← hk, AccTerm.eval]
                  have h2 := endLift_srcEnds T ws0 segs g hg hlenG hsegG h.2 ρ _ leaf fr hleafG hlet.2.1 hu.2 k hkg'
                  have h1 := endLift_tgtEnds T ws0 f hf hlenF h.1 ρ k hkf'
                  rw [he] at h2
                  rw [he'] at h1
                  rw [h1, hlet.2.2, ← h2, mul_inv_cancel_right]
                · simp [hS] at hj
  | .tensor f g, hnd, hlen, hseg, h, ρ, offV, leaf, fr, hleaf, hlet, hu, e, e', hj, hnot => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hleafF, hleafG⟩ := leafTw_tensor T hleaf
      have haddr : ∀ {x x' : (ℕ × ℕ) × Bool} {q : Recipe}, Expr.joinPartner ws0 listOne tsrc q x = some x' →
          x.1.1 ∈ q.addresses ∧ x'.1.1 ∈ q.addresses := by
        intro x x' q hx
        obtain ⟨h1, h2⟩ := Expr.joinPartner_mem ws0 listOne tsrc q hx
        obtain ⟨w1, hw1, hx1⟩ := List.mem_flatMap.mp h1
        obtain ⟨w2, hw2, hx2⟩ := List.mem_flatMap.mp h2
        exact ⟨((Expr.mem_posWord ws0).mp hx1).1 ▸ hw1, ((Expr.mem_posWord ws0).mp hx2).1 ▸ hw2⟩
      rw [Expr.joinPartner_tensor] at hj
      cases hjf : Expr.joinPartner ws0 listOne tsrc f e with
      | some x =>
          rw [hjf, Option.orElse_some] at hj
          obtain rfl := Option.some.inj hj
          obtain ⟨he, he'⟩ := haddr hjf
          simp only [endLift, he, he', ↓reduceIte, joinFactor, hjf, Option.isSome_some]
          exact endLift_join ws0 listOne tsrc segs f hf (fun a ha => hlen a (List.mem_append_left _ ha))
            (fun a ha => hseg a (List.mem_append_left _ ha)) h.1 _ offV leaf fr hleafF hlet.1 hu.1 e x hjf
            (fun c hc => hnot c (List.mem_append_left _ hc))
      | none =>
          rw [hjf, Option.orElse_none] at hj
          obtain ⟨he, he'⟩ := haddr hj
          have hnf : e.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he
          have hnf' : e'.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' he'
          simp only [endLift, hnf, hnf', ↓reduceIte, joinFactor, hjf, Option.isSome_none, Bool.false_eq_true]
          exact endLift_join ws0 listOne tsrc segs g hg (fun a ha => hlen a (List.mem_append_right _ ha))
            (fun a ha => hseg a (List.mem_append_right _ ha)) h.2 ρ _ leaf fr hleafG hlet.2 hu.2 e e' hj
            (fun c hc => hnot c (List.mem_append_right _ hc))

/-- **The two ends of a letter read forward are read at one lift**: a letter of a coupon or of an identity. -/
theorem endLift_letter_plain : ∀ (r : Recipe) (ρ : H) (x : ℕ × ℕ), endDual r (x, true) = false →
    endDual r (x, false) = false →
      endLift T X ws NT ra cutsAt r ρ (x, true) = endLift T X ws NT ra cutsAt r ρ (x, false)
  | .coupon _ _ _, _, _, _, _ => rfl
  | .identity _, _, _, _, _ => rfl
  | .cup _, _, _, _, h => by simp [endDual] at h
  | .cap _, _, _, h, _ => by simp [endDual] at h
  | .comp f g, ρ, x, h1, h2 => by
      by_cases hx : x.1 ∈ f.addresses
      · simp only [endDual, hx, ↓reduceIte] at h1 h2
        simp only [endLift, hx, ↓reduceIte]
        exact endLift_letter_plain f ρ x h1 h2
      · simp only [endDual, hx, ↓reduceIte] at h1 h2
        simp only [endLift, hx, ↓reduceIte]
        exact endLift_letter_plain g ρ x h1 h2
  | .tensor f g, ρ, x, h1, h2 => by
      by_cases hx : x.1 ∈ f.addresses
      · simp only [endDual, hx, ↓reduceIte] at h1 h2
        simp only [endLift, hx, ↓reduceIte]
        exact endLift_letter_plain f _ x h1 h2
      · simp only [endDual, hx, ↓reduceIte] at h1 h2
        simp only [endLift, hx, ↓reduceIte]
        exact endLift_letter_plain g ρ x h1 h2

/-- **The dual end of a letter of a cup or a cap is read at the lift after the letter read forward at its other end**
Lemma 14.24, under the mate law. -/
theorem endLift_letter_dual (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) :
    ∀ (r : Recipe) (ρ : H) (x : ℕ × ℕ) (b : Bool), x.1 ∈ r.addresses → (hx : x.2 < (ws.word (ra x.1)).length) →
      endDual r (x, b) = true → endDual r (x, !b) = false →
      endLift T X ws NT ra cutsAt r ρ (x, b) =
        T.σ (X.letterOf (ws.word (ra x.1))[x.2]) * endLift T X ws NT ra cutsAt r ρ (x, !b)
  | .coupon _ _ _, _, _, _, _, _, h, _ => by simp [endDual] at h
  | .identity _, _, _, _, _, _, h, _ => by simp [endDual] at h
  | .cup w, ρ, x, b, hm, hx, h1, _ => by
      have hw : x.1 = w := by simpa [Expr.addresses] using hm
      subst hw
      have hb : b = false := by simpa [endDual] using h1
      subst hb
      simp only [endLift, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have e : outLettersC X ws (.cup (ra x.1, false) : CExpr R₀.signature) =
          (ws.word (ra x.1) ++ WordNode.dualWord (ws.word (ra x.1))).map X.letterOf := by
        simp [outLettersC, portWordAt]
      rw [e]
      exact placeLift_cup_dual T hmate _ ρ hx
  | .cap w, ρ, x, b, hm, hx, h1, _ => by
      have hw : x.1 = w := by simpa [Expr.addresses] using hm
      subst hw
      have hb : b = true := by simpa [endDual] using h1
      subst hb
      simp only [endLift, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      have e : inLettersC X ws (.cap (ra x.1, false) : CExpr R₀.signature) =
          (WordNode.dualWord (ws.word (ra x.1)) ++ ws.word (ra x.1)).map X.letterOf := by
        simp [inLettersC, portWordAt]
      rw [e]
      exact placeLift_cap_dual T hmate _ ρ hx
  | .comp f g, ρ, x, b, hm, hx, h1, h2 => by
      by_cases hf : x.1 ∈ f.addresses
      · simp only [endDual, hf, ↓reduceIte] at h1 h2
        simp only [endLift, hf, ↓reduceIte]
        exact endLift_letter_dual hmate f ρ x b hf hx h1 h2
      · have hg : x.1 ∈ g.addresses := by
          rcases List.mem_append.mp hm with h | h
          · exact absurd h hf
          · exact h
        simp only [endDual, hf, ↓reduceIte] at h1 h2
        simp only [endLift, hf, ↓reduceIte]
        exact endLift_letter_dual hmate g ρ x b hg hx h1 h2
  | .tensor f g, ρ, x, b, hm, hx, h1, h2 => by
      by_cases hf : x.1 ∈ f.addresses
      · simp only [endDual, hf, ↓reduceIte] at h1 h2
        simp only [endLift, hf, ↓reduceIte]
        exact endLift_letter_dual hmate f _ x b hf hx h1 h2
      · have hg : x.1 ∈ g.addresses := by
          rcases List.mem_append.mp hm with h | h
          · exact absurd h hf
          · exact h
        simp only [endDual, hf, ↓reduceIte] at h1 h2
        simp only [endLift, hf, ↓reduceIte]
        exact endLift_letter_dual hmate g ρ x b hg hx h1 h2

end Ends

end SymPlGH.Record.Direct
