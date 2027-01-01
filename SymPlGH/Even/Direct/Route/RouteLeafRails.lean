module

public import SymPlGH.Even.Direct.Route.RouteNodeTurns
public import SymPlGH.Even.Direct.Route.RouteIslandLeaves
public import SymPlGH.Even.Direct.OwnerLiveRoute

/-!
# The letters of the leaves of the owners of the route are off the rails

Lemma 14.37 (the leaves are words of old legs between the rails; the decoder
state is capped with its leg).

Every leaf coupon of a recipe whose leaves follow decoder steps sits in a typed enlarged leaf
(`exists_leafPatternE_typed`): its output word is a prefix of the output word of the decoder, followed there by the
leg and a word `e`, and its input word is the leg, its output word, `e` and the identity beside it
(`leafPatternE_words`). The output letters of a decoder off its leg are off the rails, and the output word of a decoder
of the route ends with a strand letter entering its letter (`routeDecoderType_last`). So at a leaf whose entry
surrounds its output word by the two rail letters of its strand, the letters of its output word are output letters of
the decoder off its leg, off the rails (`routeLeafRails_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pattern

variable {decL leafL : ℕ → Bool} {ws : WordProgram}

/-- **Every leaf coupon of a typed recipe whose leaves follow decoder steps sits in a typed enlarged leaf**, its
decoder a coupon of the recipe. -/
theorem exists_leafPatternE_typed :
    ∀ r : Expr, LeafPatternOf decL leafL r → r.Typed ws → ∀ c ∈ recipeTriples r, leafL c.1 = true →
      ∃ d st dec x dw e, (dec, x, dw) ∈ recipeTriples r ∧ decL dec = true ∧
        (leafPatternE d st dec x dw c.2.2 c.1 c.2.1 e).Typed ws
  | .coupon l s t, h, _, c, hc, hl => by
      rw [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact absurd hl (by simp [show leafL l = false from h])
  | .identity _, _, _, c, hc, _ => absurd hc List.not_mem_nil
  | .cup _, _, _, c, hc, _ => absurd hc List.not_mem_nil
  | .cap _, _, _, c, hc, _ => absurd hc List.not_mem_nil
  | .comp f g, h, ht, c, hc, hl => by
      rcases h with ⟨hf, hg⟩ | ⟨d, st, dec, x, dw, inp, l, y, e, hdec, hdl, he⟩
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨d, st, dec, x, dw, e, h1, h2, h3⟩ := exists_leafPatternE_typed f hf ht.1 c hc hl
          exact ⟨d, st, dec, x, dw, e, List.mem_append_left _ h1, h2, h3⟩
        · obtain ⟨d, st, dec, x, dw, e, h1, h2, h3⟩ := exists_leafPatternE_typed g hg ht.2.1 c hc hl
          exact ⟨d, st, dec, x, dw, e, List.mem_append_right _ h1, h2, h3⟩
      · have hc' : c ∈ recipeTriples (leafPatternE d st dec x dw inp l y e) := he ▸ hc
        have ht' : (leafPatternE d st dec x dw inp l y e).Typed ws := he ▸ ht
        simp only [leafPatternE, recipeTriples, List.nil_append, List.append_nil, List.cons_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl
        · exact absurd hl (by simp [hdl])
        · refine ⟨d, st, dec, x, dw, e, he ▸ ?_, hdec, ht'⟩
          simp [leafPatternE, recipeTriples]
  | .tensor f g, h, ht, c, hc, hl => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨d, st, dec, x, dw, e, h1, h2, h3⟩ := exists_leafPatternE_typed f h.1 ht.1 c hc hl
        exact ⟨d, st, dec, x, dw, e, List.mem_append_left _ h1, h2, h3⟩
      · obtain ⟨d, st, dec, x, dw, e, h1, h2, h3⟩ := exists_leafPatternE_typed g h.2 ht.2 c hc hl
        exact ⟨d, st, dec, x, dw, e, List.mem_append_right _ h1, h2, h3⟩

/-- **The words of a typed enlarged leaf**: the input word of the leaf is the leg, its output word, the word `e` and
the identity beside them; the output word of the leaf is a prefix of the output word of the decoder, longer by the leg
and `e`. -/
theorem leafPatternE_words {d st dec x dw inp l y e : ℕ} (h : (leafPatternE d st dec x dw inp l y e).Typed ws) :
    ws.word y = ws.word d ++ (ws.word inp ++ ws.word e) ++ ws.word st ∧ ws.word inp <+: ws.word dw ∧
      (ws.word dw).length = (ws.word inp).length + (ws.word d).length + (ws.word e).length := by
  obtain ⟨⟨-, ⟨⟨-, -, hj⟩, -⟩⟩, -, hy⟩ := h
  simp only [Expr.tgt, Expr.src, List.nil_append] at hj hy
  have hlen := congrArg List.length hj
  simp only [List.length_append, length_dualWord] at hlen
  have hpre : ws.word inp <+: ws.word dw ++ ws.word d := by
    rw [hj]
    exact List.prefix_append _ _
  refine ⟨by rw [← hy]; simp only [List.append_assoc],
    List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) ?_, ?_⟩
  · omega
  · omega

/-- **The letters of a leaf off the rails, on words**: a word `Z` surrounded by the two rail letters of a strand,
written as `D ++ (Z ++ E) ++ St`, a prefix of a word `Dw` longer by `D` and `E`, whose last letter enters its letter and
whose letters before the last are off the rails, has its letters off the rails. -/
theorem leafRails_words {rail : Letter → Bool} {Z D E St Dw : Word} {A : ℕ}
    (hy : [(A, true)] ++ (Z ++ [(A, false)]) = D ++ (Z ++ E) ++ St) (hpre : Z <+: Dw)
    (hlen : Dw.length = Z.length + D.length + E.length) (hlast : ∀ y, Dw.getLast? = some y → y.2 = false)
    (hoff : ∀ j < Dw.length - 1, rail (Dw.getD j (0, false)) = false) :
    ∀ j < Z.length, rail (Z.getD j (0, false)) = false := by
  intro j hj
  obtain ⟨T', rfl⟩ := hpre
  have hget : Z.getD j (0, false) = (Z ++ T').getD j (0, false) := (List.getD_append _ _ _ _ hj).symm
  by_cases hDE : D.length + E.length = 0
  · exfalso
    have hD : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hE : E = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hT : T' = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hD hE hT
    simp only [List.nil_append, List.append_nil, List.cons_append] at hy hlast
    have key : ∀ i, i < Z.length → Z[i]? = some (A, true) := by
      intro i
      induction i with
      | zero =>
          intro h0
          have := congrArg (fun L => L[0]?) hy
          simp only [List.getElem?_cons_zero] at this
          rw [List.getElem?_append_left h0] at this
          exact this.symm
      | succ i ih =>
          intro hi
          have := congrArg (fun L => L[i + 1]?) hy
          simp only [List.getElem?_cons_succ] at this
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left hi] at this
          rw [← this, ih (by omega)]
    have hne : Z ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hl := hlast _ (by
      rw [List.getLast?_eq_getElem?]
      exact key _ (by omega))
    simp at hl
  · rw [hget]
    exact hoff j (by simp only [List.length_append] at hlen ⊢; omega)

end Pattern

section Respell

/-- **A respelling holds a copy of every coupon of the recipe it respells.** -/
theorem respellRel_triples {ws ws' : WordProgram} :
    ∀ {r r' : Expr}, Expr.RespellRel ws ws' r r' → ∀ c ∈ recipeTriples r, ∃ c' ∈ recipeTriples r',
      c'.1 = c.1 ∧ CopyRel ws ws' c.2.1 c'.2.1 ∧ CopyRel ws ws' c.2.2 c'.2.2
  | .coupon l s t, .coupon l' s' t', h, c, hc => by
      rw [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact ⟨(l', s', t'), List.mem_singleton_self _, h.1.symm, h.2.1, h.2.2⟩
  | .comp f g, .comp f' g', h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c', h1, h2⟩ := respellRel_triples h.1 c hc
        exact ⟨c', List.mem_append_left _ h1, h2⟩
      · obtain ⟨c', h1, h2⟩ := respellRel_triples h.2 c hc
        exact ⟨c', List.mem_append_right _ h1, h2⟩
  | .tensor f g, .tensor f' g', h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c', h1, h2⟩ := respellRel_triples h.1 c hc
        exact ⟨c', List.mem_append_left _ h1, h2⟩
      · obtain ⟨c', h1, h2⟩ := respellRel_triples h.2 c hc
        exact ⟨c', List.mem_append_right _ h1, h2⟩
  | .identity _, _, _, c, hc => absurd hc List.not_mem_nil
  | .cup _, _, _, c, hc => absurd hc List.not_mem_nil
  | .cap _, _, _, c, hc => absurd hc List.not_mem_nil
  | .coupon _ _ _, .identity _, h, _, _ | .coupon _ _ _, .cup _, h, _, _ | .coupon _ _ _, .cap _, h, _, _
  | .coupon _ _ _, .comp _ _, h, _, _ | .coupon _ _ _, .tensor _ _, h, _, _ => h.elim
  | .comp _ _, .coupon _ _ _, h, _, _ | .comp _ _, .identity _, h, _, _ | .comp _ _, .cup _, h, _, _
  | .comp _ _, .cap _, h, _, _ | .comp _ _, .tensor _ _, h, _, _ => h.elim
  | .tensor _ _, .coupon _ _ _, h, _, _ | .tensor _ _, .identity _, h, _, _ | .tensor _ _, .cup _, h, _, _
  | .tensor _ _, .cap _, h, _, _ | .tensor _ _, .comp _ _, h, _, _ => h.elim

/-- **Every coupon of a respelling is a copy of a coupon of the recipe it respells.** -/
theorem respellRel_triples_back {ws ws' : WordProgram} :
    ∀ {r r' : Expr}, Expr.RespellRel ws ws' r r' → ∀ c' ∈ recipeTriples r', ∃ c ∈ recipeTriples r,
      c'.1 = c.1 ∧ CopyRel ws ws' c.2.1 c'.2.1 ∧ CopyRel ws ws' c.2.2 c'.2.2 :=
  fun {r r'} h => SymPlGH.Record.Direct.Expr.RespellRel.triples_copy r r' h

end Respell

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The type of a decoder ends with a strand letter entering its letter** (Section 14). -/
theorem routeDecoderType_last {s : Bool} {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).decoders s) {u v : Word}
    (ht : (u, v) ∈ (routeTyping X).types l) : ∀ y, v.getLast? = some y → y.2 = false := by
  have hold : l ∉ (routeTable X (routeTyping X)).oldLabels :=
    ((routeTable X (routeTyping X)).decodersApart s l hl).1
  have ht' : (u, v) ∈ routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes l := ht
  unfold routeTypes at ht'
  rw [ite_eq_right hold] at ht'
  change (u, v) ∈ ([] ++ decoderTypesAt (routeTable X (routeTyping₀ X)) (routeTableInputs X).decoderTypes l) ++
    closureTypes (routeTable X (routeTyping₀ X)) (routeTable X (routeTyping₀ X)).islandLabel
      (routeChartTypes X (routeTyping₀ X)) l at ht'
  intro y hy
  rcases List.mem_append.mp ht' with ht' | ht'
  · rw [List.nil_append, decoderTypesAt_of_mem (T := routeTable X (routeTyping₀ X)) hl] at ht'
    unfold EvenTableInputs.decoderTypes at ht'
    split at ht'
    · rw [List.mem_singleton, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      rw [List.getLast?_concat] at hy
      cases hy
      rfl
    · rw [List.mem_singleton, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      cases hy
      rfl
    · rw [List.mem_singleton, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      cases hy
      rfl
    · exact absurd ht' List.not_mem_nil
  · exfalso
    unfold closureTypes at ht'
    obtain ⟨s', -, ht'⟩ := List.mem_flatMap.mp ht'
    obtain ⟨ch, -, ht'⟩ := List.mem_flatMap.mp ht'
    split_ifs at ht' with he
    · have hd : (routeTable X (routeTyping X)).islandLabel (.cl ((routeTable X (routeTyping X)).L.strand s') 0 ch) ∈
          (routeTable X (routeTyping X)).decoders s := he ▸ hl
      exact (((routeTable X (routeTyping X)).islandLabel_apart _).2.2.2.2.2.2 s).2.1 hd
    · exact List.not_mem_nil ht'

/-- **The output letters of a leaf with an entry of an owner of the respelled state are off the rails** (Lemma 14.37):
at a state with the shapes of the route, typed owners and route-typed occurrences, a leaf whose input word is its
output word between the two rail letters of its strand, in an owner whose decoders have their outputs off the rails
but at their legs. -/
theorem routeLeafRails_respell {p : MacroState} (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hshapes : routeShapes X p)
    (hty : p.1.OwnersTyped) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Expr} (hr : v.1 = .inr r)
    (hoffR : ∀ c' ∈ recipeTriples r, (routeTableSide X).NT.listOne c'.1 = false →
      ∀ j < ((respellState p).1.1.word c'.2.2).length - 1,
        routeRail X (Expr.letterOf (respellState p).1.1 (c'.2.2, j)) = false)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {s : Bool}
    (hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel c.1 = some (.dl s))
    (hin : (respellState p).1.1.word c.2.1 = [((routeTable X (routeTyping X)).L.strand s, true)] ++
      ((respellState p).1.1.word c.2.2 ++ [((routeTable X (routeTyping X)).L.strand s, false)])) :
    ∀ j < ((respellState p).1.1.word c.2.2).length,
      routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, j)) = false := by
  obtain ⟨v₀, hv₀, -, ⟨l, hl, hvv⟩ | ⟨r₀, r'', hr₀, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v hv
  · rw [hvv, hl] at hr
    exact absurd hr Sum.inl_ne_inr
  rw [hr''] at hr
  obtain rfl := Sum.inr.inj hr
  obtain ⟨c₀, hc₀, e1, hs, ht⟩ := respellRel_triples_back hrel c hc
  have hLP := routeLeafPattern X (hshapes v₀ hv₀ r₀ hr₀).1
  have hleafL : coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      c₀.1 = true := by
    simp [coreLeafL, ← e1, hk]
  obtain ⟨d, st, dec, x, dw, e, hdec, hdecL, hpat⟩ :=
    exists_leafPatternE_typed r₀ hLP (hty v₀ hv₀ r₀ hr₀).1 c₀ hc₀ hleafL
  obtain ⟨hy, hpre, hlen⟩ := leafPatternE_words hpat
  obtain ⟨s', hs'⟩ : ∃ s', dec ∈ (routeTable X (routeTyping X)).decoders s' := by
    rcases List.mem_append.mp (of_decide_eq_true hdecL) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hl1 : (routeTyping X).listOne dec = false :=
    routeTyping_listOne X (Or.inr (routeKeyData_decoders X s' dec hs'))
  have hlast := routeDecoderType_last X hs' (typed.1 _ (mem_macroTypedCoupons_recipe hv₀ hr₀ hdec) hl1)
  obtain ⟨c₁, hc₁, f1, -, f3⟩ := respellRel_triples hrel (dec, x, dw) hdec
  have hl0 : (routeTableSide X).NT.listOne c₁.1 = false := by
    rw [f1]
    exact (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_decoder (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) _ (fun s h => ((routeTable X (routeTyping X)).transportApart.2.2.2.2 s).2 h)
      hs'
  have hoff : ∀ j < (p.1.1.word dw).length - 1, routeRail X ((p.1.1.word dw).getD j (0, false)) = false := by
    intro j hj
    have := hoffR c₁ hc₁ hl0 j (by rw [CopyRel.word f3]; exact hj)
    simpa [Expr.letterOf, CopyRel.word f3] using this
  have hZ := leafRails_words (rail := routeRail X) (by rw [← hy, ← CopyRel.word hs, ← CopyRel.word ht]; exact hin.symm)
    hpre hlen hlast hoff
  intro j hj
  rw [CopyRel.word ht] at hj
  simpa [Expr.letterOf, CopyRel.word ht] using hZ j hj

end Route

end SymPlGH.Record.Direct
