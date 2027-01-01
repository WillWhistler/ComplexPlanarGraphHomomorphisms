module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTabJoin
public import SymPlGH.Even.Direct.Route.RouteOwnerShape
public import SymPlGH.Even.Direct.TerminalRespell

/-!
# The tables of the owners of the route read their joined ends together

Section 14 and Lemma 14.37, at the typed datum (Section 13 and Lemma 14.37: at a turn the order is reversed and
the type change is inverted).

Two joined ends of a table are read together in both orders (`tabJoined_symm`). At a turn the lift moves across the
letter of the end (`tabJoined_flip_letter`). At the route the joined ends of a table of an owner have the keys of their
letters, one port or the port flipped (`letterKey_of_joins`), and the parts of the words from their places have
permutations matching across the join (`routeOwner_tabJoined_of_joins`), by the shapes of the tables of list `1`
(`routeOwner_tabJoined`): across a transport `X M → N′ X` the current `M` does not move the lifts; across an enlarged
leaf `Aᵛ Z A → Z` the rail `A` does not; at an enlarged strip `Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ` a letter of `Y` and its dual
letter are joined by the turn of the travelling word, the rails do not move the lifts and the dual word has the inverse
permutation (`wordPerm_strip_turn`). The other joins of the island cores join rails.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- **Joined ends of a table read together are read together in the other order.** -/
theorem tabJoined_symm {c : ℕ × ℕ × ℕ} {e e' : (ℕ × ℕ) × Bool} (h : TabJoined T X ws NT ra cutsAt P segs c e e') :
    TabJoined T X ws NT ra cutsAt P segs c e' e := by
  rcases h with ⟨hp, hl⟩ | ⟨h1, h2, hl⟩
  · exact Or.inl ⟨hp.symm, fun ρ => (hl ρ).symm⟩
  · refine Or.inr ⟨h1.symm, by rw [h2, Bool.not_not], fun ρ => ?_⟩
    rw [hl ρ]
    generalize endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ e = u
    generalize endPort ra segs (.coupon c.1 c.2.1 c.2.2) e = pe at h1 h2 ⊢
    generalize endPort ra segs (.coupon c.1 c.2.1 c.2.2) e' = pe' at h1 h2 ⊢
    obtain ⟨n, o⟩ := pe
    obtain ⟨n', o'⟩ := pe'
    simp only at h1 h2
    subst h1 h2
    cases o <;> simp

/-- **Joined ends at a flipped port are read together** when the permutations of the parts of their words from their
places differ by the letter of the first end, the letter of its segment. -/
theorem tabJoined_flip_letter (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    {c : ℕ × ℕ × ℕ} {e e' : (ℕ × ℕ) × Bool} (he : e.1.1 = c.2.1 ∨ e.1.1 = c.2.2)
    (he' : e'.1.1 = c.2.1 ∨ e'.1.1 = c.2.2)
    (h1 : (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e').1 = (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1)
    (h2 : (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e').2 = !(endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).2)
    {a : Letter} (hseg : segLetters X.letterOf P (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e) = [X.letterOf a])
    (hw : (wordPerm T.σ (((ws.word (ra e'.1.1)).map X.letterOf).drop e'.1.2))⁻¹ =
      T.σ (X.letterOf a) * (wordPerm T.σ (((ws.word (ra e.1.1)).map X.letterOf).drop e.1.2))⁻¹) :
    TabJoined T X ws NT ra cutsAt P segs c e e' := by
  refine tabJoined_flip he he' h1 h2 ?_
  rw [hw]
  congr 1
  generalize endPort ra segs (.coupon c.1 c.2.1 c.2.2) e = pe at hseg ⊢
  obtain ⟨n, o⟩ := pe
  have ht : segLetters X.letterOf P (n, true) = ((P.word n).map Prod.fst).map X.letterOf := by
    simp [segLetters, decoWordAt]
  cases o
  · have h : wordPerm T.σ (((P.word n).map Prod.fst).map X.letterOf) =
        (wordPerm T.σ (segLetters X.letterOf P (n, false)))⁻¹ :=
      wordPerm_segLetters_flip T X.letterOf P hmate (n, false)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h, hseg, inv_inv]
    simp
  · simp only [↓reduceIte]
    rw [← ht, hseg]
    simp

end Generic

/-- **The turn of the travelling word of a strip** (Lemma 14.37): in the word `Y Aᵛ Aᵛ A Yᵛ` with a leg of
permutation one, the part from the dual of a letter `y` of `Y` has the inverse permutation of the part from `y`
moved across `y`, under the mate law. -/
theorem wordPerm_strip_turn {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature)
    {G : Type} [Group G] {σ : Fin R₀.letters → G}
    (hmate : ∀ x, σ (X.letterOf (dualLetter x)) = (σ (X.letterOf x))⁻¹) {leg : Word}
    (hleg : wordPerm σ (leg.map X.letterOf) = 1) (A B : Word) (y : Letter) :
    (wordPerm σ ((((A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B))).map X.letterOf).drop
      (A.length + 1 + B.length + leg.length + B.length)))⁻¹ =
      σ (X.letterOf y) * (wordPerm σ ((((A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B))).map
        X.letterOf).drop A.length))⁻¹ := by
  have hdW : ∀ w : Word, wordPerm σ ((WordNode.dualWord w).map X.letterOf) = (wordPerm σ (w.map X.letterOf))⁻¹ := by
    intro w
    induction w with
    | nil => simp [WordNode.dualWord]
    | cons x w ih =>
        have hm : σ (X.letterOf (x.1, !x.2)) = (σ (X.letterOf x))⁻¹ := hmate x
        rw [dualWord_cons, List.map_append, wordPerm_append, ih]
        simp [hm, mul_inv_rev]
  have h1 : (A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B)) =
      (A ++ y :: B ++ leg ++ WordNode.dualWord B) ++ WordNode.dualWord (A ++ [y]) := by
    rw [show A ++ y :: B = (A ++ [y]) ++ B by simp, WordNode.dualWord_append]
    simp
  have hl1 : ((A ++ y :: B ++ leg ++ WordNode.dualWord B).map X.letterOf).length =
      A.length + 1 + B.length + leg.length + B.length := by
    simp [WordNode.dualWord]
    omega
  have h2 : (A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B)) =
      A ++ (y :: B ++ (leg ++ WordNode.dualWord (A ++ y :: B))) := by simp
  have e1 : (((A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B))).map X.letterOf).drop
      (A.length + 1 + B.length + leg.length + B.length) = (WordNode.dualWord (A ++ [y])).map X.letterOf := by
    rw [h1, List.map_append, List.drop_left' hl1]
  have e2 : (((A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B))).map X.letterOf).drop A.length =
      (y :: B ++ (leg ++ WordNode.dualWord (A ++ y :: B))).map X.letterOf := by
    rw [h2, List.map_append, List.drop_left' (List.length_map _)]
  rw [e1, e2]
  simp only [hdW, List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons, wordPerm_nil, hleg,
    one_mul, mul_one, mul_inv_rev, inv_inv]
  group

/-- The word of a strip with a letter `y` of its far word, split before the dual letter of `y`. -/
theorem stripWord_split (leg A B : Word) (y : Letter) :
    (A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B)) =
      (A ++ y :: B ++ leg ++ WordNode.dualWord B) ++ ((y.1, !y.2) :: WordNode.dualWord A) := by
  simp [WordNode.dualWord]

/-- The letter of the far word of a strip at its place. -/
theorem stripWord_getD (leg A B : Word) (y : Letter) :
    ((A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B))).getD A.length (0, false) = y := by
  simp [List.getD_eq_getElem?_getD]

/-- The dual letter of a letter of the far word of a strip at its place. -/
theorem stripWord_getD_dual (leg A B : Word) (y : Letter) :
    ((A ++ y :: B) ++ (leg ++ WordNode.dualWord (A ++ y :: B))).getD
      (A.length + 1 + B.length + leg.length + B.length) (0, false) = dualLetter y := by
  rw [stripWord_split, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [WordNode.dualWord]; omega)]
  have h : A.length + 1 + B.length + leg.length + B.length -
      (A ++ y :: B ++ leg ++ WordNode.dualWord B).length = 0 := by
    simp [WordNode.dualWord]
    omega
  rw [h]
  rfl

/-- A word with a place splits at the letter of the place. -/
theorem exists_split_at {w : Word} {j : ℕ} (hj : j < w.length) : ∃ A y B, w = A ++ y :: B ∧ A.length = j :=
  ⟨w.take j, w[j], w.drop (j + 1), by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop],
    by simp; omega⟩

/-- **A join of a table of a recipe is a join of the recipe.** -/
theorem Expr.joins_of_coupon (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    ∀ (r : Recipe) {c : ℕ × ℕ × ℕ}, c ∈ recipeTriples r → ∀ {x y : ℕ × ℕ} {φ : Bool},
      Expr.Joins ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) x y φ → Expr.Joins ws listOne tsrc r x y φ
  | .coupon l s t, c, hc, x, y, φ, h => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, c, hc, x, y, φ, h => by
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (Expr.joins_of_coupon ws listOne tsrc f hc h)
      · exact Or.inr (Or.inl (Expr.joins_of_coupon ws listOne tsrc g hc h))
  | .tensor f g, c, hc, x, y, φ, h => by
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (Expr.joins_of_coupon ws listOne tsrc f hc h)
      · exact Or.inr (Expr.joins_of_coupon ws listOne tsrc g hc h)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The joined ends of a table of an owner of the route are read together** (Lemma 14.37) when the parts of the
words from their places have matching permutations: one permutation across a continuation, the permutations moved
across the letter of the output end at a turn. The ends have the keys of their
letters, one port or the port flipped. -/
theorem routeOwner_tabJoined_of_joins {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {j : ℕ} {y : ℕ × ℕ} {φ : Bool}
    (hJ : Expr.Joins (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (.coupon c.1 c.2.1 c.2.2) (c.2.2, j) y φ)
    (hw : if φ then
        (wordPerm TL.σ ((((respellState p).1.1.word y.1).map (routeEx X).letterOf).drop y.2))⁻¹ =
          TL.σ ((routeEx X).letterOf (((respellState p).1.1.word c.2.2).getD j (0, false))) *
            (wordPerm TL.σ ((((respellState p).1.1.word c.2.2).map (routeEx X).letterOf).drop j))⁻¹
      else wordPerm TL.σ ((((respellState p).1.1.word y.1).map (routeEx X).letterOf).drop y.2) =
        wordPerm TL.σ ((((respellState p).1.1.word c.2.2).map (routeEx X).letterOf).drop j))
    (b b' : Bool) :
    TabJoined TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT ((routeDeco X p).raOf (respellState p))
      ((routeDeco X p).cutsAt (respellState p)) (routeDecoProg X p) ((routeDeco X p).segsAt (respellState p)) c
      ((c.2.2, j), b) (y, b') := by
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  -- the places of the joined letters
  have hpos : j < ((respellState p).1.1.word c.2.2).length ∧
      ((y.1 = c.2.1 ∧ y.2 < ((respellState p).1.1.word c.2.1).length) ∨
        (y.1 = c.2.2 ∧ y.2 < ((respellState p).1.1.word c.2.2).length)) := by
    obtain ⟨-, j', i, hj', hi, -, hx, hcase⟩ := hJ
    obtain rfl : j = j' := (Prod.mk.inj hx).2
    refine ⟨hj', ?_⟩
    split_ifs at hcase with hin
    · exact Or.inl ⟨by rw [hcase.1], by rw [hcase.1]; exact hin⟩
    · exact Or.inr ⟨by rw [hcase.1], by rw [hcase.1]; simp only; omega⟩
  obtain ⟨hj, hy⟩ := hpos
  have hya : y.1 ∈ r.addresses := by
    rcases hy with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  have hyl : y.2 < ((respellState p).1.1.word y.1).length := by
    rcases hy with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> exact h
  have hye : y.1 = c.2.1 ∨ y.1 = c.2.2 := by
    rcases hy with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  -- the ports of the ends are the keys of their letters
  have hport : ∀ z : ℕ × ℕ, z.1 ∈ r.addresses → z.2 < ((respellState p).1.1.word z.1).length → ∀ bz : Bool,
      endPort ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (.coupon c.1 c.2.1 c.2.2) (z, bz) =
      ((letterKey (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p) v r z).1,
        (letterKey (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p) v r z).2.1) := by
    intro z hz hzl bz
    have hseg := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hB.segs hv hr hz
    simp only [endPort, endDual, Bool.false_eq_true, ↓reduceIte]
    rw [show (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) z.1) = _ from hseg,
      getD_map_posWord _ _ _ _ hzl]
  have hK := letterKey_of_joins hB.segs hv hr (Expr.joins_of_coupon _ _ _ r hc hJ)
  have hWd : ∀ a ∈ r.addresses, (routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) a) =
      (respellState p).1.1.word a := fun a ha => routeDeco_word X hv hr ha
  cases φ
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw hK
    refine tabJoined_same (Or.inr rfl) hye ?_ ?_
    · rw [hport y hya hyl, hport (c.2.2, j) ht hj, hK]
    · show wordPerm TL.σ ((((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) y.1)).map
          (routeEx X).letterOf).drop y.2) = wordPerm TL.σ ((((routeDecoWords X p).word
            ((routeDeco X p).raOf (respellState p) c.2.2)).map (routeEx X).letterOf).drop j)
      rw [hWd _ hya, hWd _ ht]
      exact hw
  · simp only [↓reduceIte] at hw hK
    -- the segment of the output letter is the letter
    have hws : ∀ a, ((routeDecoProg X p).word a).map Prod.fst = (routeDecoWords X p).word a :=
      fun a => word_eraseDecorated _ a
    obtain ⟨hW, -, -⟩ := hL.owners v hv r hr
    obtain ⟨-, hRF, -, -⟩ := ownerSegsReaders_route X hT hprobes typed hlabels hLC
      (routeOccTarget_offRail X hT hprobes typed hlabels hshp) (fun _ _ _ _ _ _ => none) v hv r hr
    have hdeco := wordsOK_atom r hW
    have hone : ∀ s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2),
        (routeDecoProg X p).len s.1 = 1 :=
      fun s hs' => len_of_segWidth _ _ hws (hRF.one c.2.2 ht s hs')
    have hsp : (segDecoWord (routeDecoProg X p) ((routeDeco X p).segsAt (respellState p)
        ((routeDeco X p).raOf (respellState p) c.2.2))).map Prod.fst =
        (routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) c.2.2) := by
      rw [hdeco _ ht, hws]
    have hsl := segLetters_of_spelled (routeEx X).letterOf hone hsp (i := j) (by rw [hRF.len _ ht]; exact hj)
    have hpe : endPort ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (.coupon c.1 c.2.1 c.2.2) ((c.2.2, j), b) =
        ((((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).getD j
          (0, false, false, 0)).1, (((routeDeco X p).segsAt (respellState p)
            ((routeDeco X p).raOf (respellState p) c.2.2)).getD j (0, false, false, 0)).2.1) := by
      simp only [endPort, endDual, Bool.false_eq_true, ↓reduceIte]
    refine tabJoined_flip_letter hmate (Or.inr rfl) hye ?_ ?_ (by rw [hpe]; exact hsl) ?_
    · rw [hport y hya hyl, hport (c.2.2, j) ht hj, hK]
    · rw [hport y hya hyl, hport (c.2.2, j) ht hj, hK, Bool.not_not]
    · show (wordPerm TL.σ ((((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) y.1)).map
          (routeEx X).letterOf).drop y.2))⁻¹ = _ * (wordPerm TL.σ ((((routeDecoWords X p).word
            ((routeDeco X p).raOf (respellState p) c.2.2)).map (routeEx X).letterOf).drop j))⁻¹
      rw [hWd _ hya, hWd _ ht]
      exact hw

/-- The places of two joined letters of a table: the output and an input or an output. -/
theorem Expr.joins_coupon_places {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {c : ℕ × ℕ × ℕ} {x y : ℕ × ℕ} {φ : Bool} (h : Expr.Joins ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) x y φ) :
    x.1 = c.2.2 ∧ (y.1 = c.2.1 ∨ y.1 = c.2.2) := by
  obtain ⟨-, j, i, -, -, -, rfl, hcase⟩ := h
  refine ⟨rfl, ?_⟩
  split_ifs at hcase
  · exact Or.inl (by rw [hcase.1])
  · exact Or.inr (by rw [hcase.1])

/-- **The tables of an owner of the route read their joined ends off the rails together** (Lemma 14.37), the premise
`htab` of `elimInv_routeOwner`, when the currents and the rails do not move the lifts: a transport `X M → N′ X`
continues `X` past the current `M`; an enlarged leaf `Aᵛ Z A → Z` continues `Z` past the rail `A`; an enlarged strip
`Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ` turns the letters of `Y` into their duals across its leg of rails and continues its leg;
every other table of list `1` writes rails. -/
theorem routeOwner_tabJoined {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (.coupon c.1 c.2.1 c.2.2) e = some e' →
        routeRail X (((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) e.1.1)).getD e.1.2
          (0, false)) = false →
        TabJoined TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) (routeDecoProg X p) ((routeDeco X p).segsAt (respellState p))
          c e e' := by
  intro c hc e e' hj hoff
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hnd := routeCoreNodup X (routeTyping X)
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  have hlet : ∀ z : ℕ × ℕ, (z.1 = c.2.1 ∨ z.1 = c.2.2) →
      ((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) z.1)).getD z.2 (0, false) =
        Expr.letterOf (respellState p).1.1 z := by
    intro z hz
    have hza : z.1 ∈ r.addresses := by rcases hz with e | e <;> rw [e] <;> assumption
    rw [routeDeco_word X hv hr hza]
    rfl
  -- joined letters are rails together
  have hrj : ∀ x y φ, Expr.Joins (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (.coupon c.1 c.2.1 c.2.2) x y φ →
      routeRail X (Expr.letterOf (respellState p).1.1 x) = routeRail X (Expr.letterOf (respellState p).1.1 y) := by
    intro x y φ hJ
    obtain ⟨hLT, -, -⟩ := ownerLab_spec hB.segs hv hr
    have hl := (Expr.labLetter_of_joins _ _ _ _ r hLT (hB.segs.words v hv r hr).1 (hB.segs.tables v hv r hr) x y φ
      (Expr.joins_of_coupon _ _ _ r hc hJ)).2
    rw [hl]
    cases φ <;> simp [letterFlip, routeRail_dualLetter]
  have key : ∀ x y φ, Expr.Joins (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (.coupon c.1 c.2.1 c.2.2) x y φ → routeRail X (Expr.letterOf (respellState p).1.1 x) = false → ∀ b b',
      TabJoined TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) (routeDecoProg X p) ((routeDeco X p).segsAt (respellState p))
        c (x, b) (y, b') := by
    intro x y φ hJ hrl b b'
    have hJ' := hJ
    have hry := hrl
    rw [hrj _ _ _ hJ] at hry
    obtain ⟨hl, j, i, hj, hi, hsrc, rfl, hcase⟩ := hJ
    refine routeOwner_tabJoined_of_joins X hT hprobes typed hlabels hLC hshp TL hmate hv hr hc hJ' ?_ b b'
    have hL : c.1 ∈ routeCoreListOne (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
        (routeTable X (routeTyping X)).islandLabel := of_decide_eq_true hl
    by_cases htl : c.1 = (routeTable X (routeTyping X)).transportLabel
    · -- a transport `X M → N′ X`
      obtain ⟨Xw, M, -, hM, h1, h2⟩ := (typed'.2.2.2 v hv r hr c hc).1 htl
      simp only [letterSrcAt, tableSrcAt, htl, ↓reduceIte] at hsrc
      have hj0 : j ≠ 0 := fun h => by simp [h] at hsrc
      simp only [hj0, ↓reduceIte, Option.some.injEq] at hsrc
      subst hsrc
      rw [h2] at hj
      simp only [List.length_cons] at hj
      have hin : j - 1 < ((respellState p).1.1.word c.2.1).length := by
        rw [h1]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [hin, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h1, h2]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, List.map_cons, List.drop_succ_cons, List.map_append]
      rw [List.drop_append_of_le_length (by simp only [List.length_map]; omega), wordPerm_append]
      simp [hcur M hM]
    by_cases hsl : ∃ s', routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel c.1 =
        some (.sl s')
    · -- an enlarged strip `Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ`
      obtain ⟨s', hk⟩ := hsl
      obtain ⟨-, -, -, hisl, -⟩ := typed'.2.2.2 v hv r hr c hc
      obtain ⟨s'', hs''⟩ := mem_islandLabels_of_routeCoreOf _ hk
      obtain ⟨Y, -, hY⟩ := coreShapeAt_of_coreShapeOf
        (types := routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
          (routeKeyData X (routeTyping X)).extraTypes) hnd hk (hisl s'' hs'')
      simp only [Prod.mk.injEq, IslandShape.source, IslandShape.target] at hY
      obtain ⟨hY1, hY2⟩ := hY
      have hleg : wordPerm TL.σ ((enlargedLegWord ((routeTable X (routeTyping X)).L.strand s')).map
          (routeEx X).letterOf) = 1 := by
        simp [enlargedLegWord, hstrand]
      have hn : ((respellState p).1.1.word c.2.1).length = 3 := by rw [hY1]; rfl
      have hm : ((respellState p).1.1.word c.2.2).length = Y.length + (3 + Y.length) := by
        rw [hY2]
        simp [enlargedLegWord, length_dualWord]
        omega
      rw [letterSrcAt_sl htl hk, hn, hm] at hsrc
      rw [hn] at hcase hi
      rw [hm] at hj hi
      unfold slLetterSrc at hsrc
      have hk2 : (Y.length + (3 + Y.length) - 3) / 2 = Y.length := by omega
      rw [hk2] at hsrc
      split_ifs at hsrc with h1 h2
      · -- a letter of `Y`, turned into its dual
        simp only [Option.some.injEq] at hsrc
        subst hsrc
        have hin : ¬ 3 + (Y.length + (3 + Y.length) - 1 - j) < 3 := by omega
        simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [↓reduceIte]
        obtain ⟨A, y0, B, rfl, hA⟩ := exists_split_at h1
        subst hA
        rw [hY2]
        have hidx : 3 + ((A ++ y0 :: B).length + (3 + (A ++ y0 :: B).length) - 1 - A.length) - 3 =
            A.length + 1 + B.length + (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s')).length +
              B.length := by
          simp [enlargedLegWord]
          omega
        simp only [hidx]
        rw [stripWord_getD]
        exact wordPerm_strip_turn (routeEx X) hmate hleg A B y0
      · -- the leg: rails
        exfalso
        simp only [Option.some.injEq] at hsrc
        subst hsrc
        have hin : j - Y.length < 3 := by omega
        simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        have hrail : routeRail X (Expr.letterOf (respellState p).1.1 (c.2.1, j - Y.length)) = true :=
          (stripSource_of_shaped (routeTable X (routeTyping X))
          (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
            (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 hnd (routeRail_strandLetter X) hv hr hc
            hk).2 (j - Y.length) (by rw [hn]; exact hin)
        rw [hrail] at hry
        exact absurd hry (by simp)
      · -- the dual of a letter of `Y`, turned into the letter
        simp only [Option.some.injEq] at hsrc
        subst hsrc
        have hin : ¬ 3 + (Y.length + (3 + Y.length) - 1 - j) < 3 := by omega
        simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [↓reduceIte]
        have hjj : Y.length + (3 + Y.length) - 1 - j < Y.length := by omega
        obtain ⟨A, y0, B, rfl, hA⟩ := exists_split_at hjj
        rw [hY2]
        have hidx : 3 + ((A ++ y0 :: B).length + (3 + (A ++ y0 :: B).length) - 1 - j) - 3 = A.length := by omega
        have hjv : j = A.length + 1 + B.length + (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s')).length +
            B.length := by
          have e : (A ++ y0 :: B).length = A.length + 1 + B.length := by simp; omega
          have hl3 : (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s')).length = 3 := rfl
          rw [e] at hA hj
          rw [hl3]
          omega
        simp only [hidx]
        rw [hjv]
        rw [stripWord_getD_dual, hmate, wordPerm_strip_turn (routeEx X) hmate hleg A B y0]
        group
    by_cases hdl : ∃ s', routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel c.1 =
        some (.dl s')
    · -- an enlarged leaf `Aᵛ Z A → Z`
      obtain ⟨s', hk⟩ := hdl
      obtain ⟨-, -, -, hisl, -⟩ := typed'.2.2.2 v hv r hr c hc
      obtain ⟨s'', hs''⟩ := mem_islandLabels_of_routeCoreOf _ hk
      obtain ⟨Z, -, hZ⟩ := coreShapeAt_of_coreShapeOf
        (types := routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
          (routeKeyData X (routeTyping X)).extraTypes) hnd hk (hisl s'' hs'')
      simp only [Prod.mk.injEq, IslandShape.source, IslandShape.target] at hZ
      obtain ⟨hZ1, hZ2⟩ := hZ
      rw [letterSrcAt_of_ne_sl (fun s e => hsl ⟨s, e⟩)] at hsrc
      simp only [tableSrcAt, htl, hk, ↓reduceIte, Option.some.injEq] at hsrc
      subst hsrc
      rw [hZ2] at hj
      have hin : j + 1 < ((respellState p).1.1.word c.2.1).length := by
        rw [hZ1]
        simp only [List.length_append, List.length_cons, List.length_nil, List.singleton_append]
        omega
      simp only [hin, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hZ1, hZ2]
      simp only [List.singleton_append, List.map_cons, List.drop_succ_cons, List.map_append]
      rw [List.drop_append_of_le_length (by simp only [List.length_map]; omega), wordPerm_append]
      simp [hstrand]
    -- every other table writes rails
    exfalso
    have hrail : routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, j)) = true :=
      target_rail_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h) hnd (routeRail_strandLetter X)
      hv hr hc hL htl (fun b e => hsl ⟨b, e⟩) (fun b e => hdl ⟨b, e⟩) j hj
    rw [hrail] at hrl
    exact absurd hrl (by simp)
  obtain ⟨φ, hJ, -⟩ := Expr.joinPartner_joins _ _ _ (.coupon c.1 c.2.1 c.2.2) hj
  rcases hJ with hJ | hJ
  · rw [hlet e.1 (Or.inr (Expr.joins_coupon_places hJ).1)] at hoff
    exact key e.1 e'.1 φ hJ hoff e.2 e'.2
  · rw [hlet e.1 (Expr.joins_coupon_places hJ).2] at hoff
    exact tabJoined_symm (key e'.1 e.1 φ hJ (by rw [hrj _ _ _ hJ]; exact hoff) e'.2 e.2)

end Route

end SymPlGH.Record.Direct
