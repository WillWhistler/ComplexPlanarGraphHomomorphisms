module

public import SymPlGH.Even.Direct.Route.RouteCopyFree
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.TerminalRespell

/-!
# The tables of the owners of the route are transports or island core coupons

See Section 14 (COPY, the strips and the charts are coupons of the physical drawing) and
Lemmas 14.20, 14.22, 14.23 and 14.37.

No owner recipe of a shape of the route holds, at list `1`, a coupon whose label is barred (`routeRecipeShape_badFree`)
when no island label, decoder, old label, transport, adjoint product or vacuum of a current is barred: the shapes are
built from these. At the route the barred labels are COPY, the strips and the charts; every other label of list `1` is
the transport or a label of an island core (`route_tableKind_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Shapes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}

/-- **No owner recipe of a shape of the route holds a barred coupon of list `1`** (Theorem 14.1 and
Lemmas 14.22, 14.23 and 14.37): when no island label, decoder, old label, transport, adjoint product
or vacuum of a current
is barred. -/
theorem routeRecipeShape_badFree (bad : ℕ → Bool) (hisl : ∀ sh, bad (T.islandLabel sh) = false)
    (hdec : ∀ s, ∀ l ∈ T.decoders s, bad l = false) (hold : ∀ l ∈ T.oldLabels, bad l = false)
    (htl : bad T.transportLabel = false) (hpa : ∀ L R, bad (X.productAdjoint L R) = false)
    (hvo : ∀ N, bad (X.vacuumOf N) = false) {r : Expr} (h : RouteRecipeShape T X listOne decoder r) :
    ∀ c ∈ recipeTriples r, listOne c.1 = true → bad c.1 = false := by
  have hne : ∀ l, bad l = false → (listOne l && bad l) = false := fun l hl => by simp [hl]
  have hzero : ∀ l, listOne l = false → (listOne l && bad l) = false := fun l hl => by simp [hl]
  have key : LeafPatternOf (fun _ => false) (fun l => listOne l && bad l) r := by
    induction h with
    | occTree hocc =>
        rename_i r'
        exact leafPatternOf_of_free r' fun c hc => hzero _ (occTreeShape_listOne r' hocc c hc)
    | island s e ω src tgt ta ea ws ad N chartL gs hω hgs =>
        refine leafPatternOf_comp (leafPatternOf_islandVacua s (hzero _ hω))
          (leafPatternOf_of_free _ fun c hc => hne _ ?_)
        have hl : c.1 ∈ (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs).labels := by
          rw [← recipeTriples_fst]
          exact List.mem_map_of_mem hc
        rcases islandJE_labels ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs c.1 hl with
          h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨g, hg, h⟩
        · rw [h]; exact hisl _
        · rw [h]; exact hisl _
        · rw [h]; exact hisl _
        · rw [h]; exact hisl _
        · rw [h]; exact hisl _
        · rw [h]; exact hdec s _ (hgs g hg)
    | junction e₀ w => exact leafPatternOf_comp (leafPatternOf_tensor trivial trivial) trivial
    | unglueLast _ hκ ih =>
        rcases ih with ⟨⟨hb, -⟩, hJ⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, -⟩
        · exact leafPatternOf_comp (leafPatternOf_tensor hb trivial)
            (leafPatternOf_tensor hJ (leafPatternOf_cupSnake (hne _ (hold _ hκ))))
        · exact absurd hd Bool.false_ne_true
    | unglueFirst _ hκ ih =>
        rcases ih with ⟨⟨-, ha⟩, hJ⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, -⟩
        · exact leafPatternOf_comp (leafPatternOf_tensor trivial ha)
            (leafPatternOf_tensor (leafPatternOf_cupSnake (hne _ (hold _ hκ))) hJ)
        · exact absurd hd Bool.false_ne_true
    | fused m O IO Bd hcoup _ _ _ _ ih =>
        exact ReplayTable.FoldedExtraction.leafPatternOf_fusedOwner (hne _ htl) (fun L R => hne _ (hpa L R))
          (fun N => hne _ (hvo N)) m O IO Bd (fun v hv l hl => hzero _ (hcoup v hv l hl)) ih
  intro c hc hL
  have := triples_of_leafPatternOf_none r key c hc
  rw [hL] at this
  simpa using this

end Shapes

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The barred labels of the route: COPY, the strips and the charts. -/
abbrev routeBarred (l : ℕ) : Bool :=
  decide (l = (routeTable X (routeTyping X)).L.copy ∨ l = (routeTable X (routeTyping X)).strip false ∨
    l = (routeTable X (routeTyping X)).strip true ∨ l ∈ (routeTable X (routeTyping X)).charts false ∨
    l ∈ (routeTable X (routeTyping X)).charts true)

/-- An old label of the route is not barred. -/
theorem routeBarred_old {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).oldLabels) : routeBarred X l = false := by
  have h1 := (routeTable X (routeTyping X)).physicalLabels.1
  have h2 := fun s => ((routeTable X (routeTyping X)).stripDistinct.2 s).2.2.2
  have h3 := fun s l (h : l ∈ (routeTable X (routeTyping X)).charts s) =>
    ((routeTable X (routeTyping X)).chartsApart s l h).1
  simp only [routeBarred, decide_eq_false_iff_not]
  rintro (rfl | rfl | rfl | h | h)
  · exact h1 hl
  · exact h2 false hl
  · exact h2 true hl
  · exact h3 false l h hl
  · exact h3 true l h hl

/-- A vacuum of a current of the route is an old label or the host passage. -/
theorem routeVacuumOf_cases (N : ℕ) : (routeExtraction X).vacuumOf N ∈ (routeTable X (routeTyping X)).oldLabels ∨
    (routeExtraction X).vacuumOf N = (routeTable X (routeTyping X)).hostPass := by
  show (routeTableInputs X).foldVacuumOf N ∈ _ ∨ (routeTableInputs X).foldVacuumOf N = _
  unfold EvenTableInputs.foldVacuumOf
  split
  · exact Or.inl ((TableLabel.mem_numbersWhere _ _).mpr ⟨_, rfl, rfl⟩)
  · exact Or.inr rfl

/-- **Every table of an owner of the respelled state of the route is the transport or an island core coupon**
(Theorem 14.1 and Lemmas 14.22, 14.23 and 14.37), at a state whose owners have the shapes of the route. -/
theorem route_tableKind_respell {p : MacroState} (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length)
    (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → c.1 = (routeTable X (routeTyping X)).transportLabel ∨
        ∃ k, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel c.1 = some k := by
  intro v' hv' r' hr' c' hc' hL
  obtain ⟨v, hv, r, hr, c, hc, e1, -⟩ := respell_triple hwf hv' hr' hc'
  rw [e1] at hL ⊢
  set Tb := routeTable X (routeTyping X) with hTb
  have hfree := routeRecipeShape_badFree (routeBarred X)
    (fun sh => by
      have h := Tb.islandLabel_apart sh
      simp only [routeBarred, decide_eq_false_iff_not]
      rintro (e | e | e | e | e)
      exacts [h.2.1 e, ((h.2.2.2.2.2.2 false).1 e), ((h.2.2.2.2.2.2 true).1 e), (h.2.2.2.2.2.2 false).2.2 e,
        (h.2.2.2.2.2.2 true).2.2 e])
    (fun s l hl => by
      have h := Tb.decodersApart s l hl
      simp only [routeBarred, decide_eq_false_iff_not]
      rintro (e | e | e | e | e)
      exacts [h.2.1 e, h.2.2.2.2.1 e, h.2.2.2.2.2 e, ((Tb.chartsApart false l e).2.2.2.2.1 s).2 hl,
        ((Tb.chartsApart true l e).2.2.2.2.1 s).2 hl])
    (fun l hl => routeBarred_old X hl)
    (by
      simp only [routeBarred, decide_eq_false_iff_not]
      rintro (e | e | e | e | e)
      exacts [Tb.transportApart.2.1 e, (Tb.transportApart.2.2.2.2 false).1 e, (Tb.transportApart.2.2.2.2 true).1 e,
        (Tb.chartsApart false _ e).2.2.2.2.2 rfl, (Tb.chartsApart true _ e).2.2.2.2.2 rfl])
    (fun L R => routeBarred_old X ((routeExtraction X).productAdjointOld L R).1)
    (fun N => by
      rcases routeVacuumOf_cases X N with h | h
      · exact routeBarred_old X h
      · rw [h]
        have hp := Tb.hostPassApart
        simp only [routeBarred, decide_eq_false_iff_not]
        rintro (e | e | e | e | e)
        exacts [hp.2.1 e, (hp.2.2.2.2.2 false).1 e, (hp.2.2.2.2.2 true).1 e, (hp.2.2.2.2.2 false).2.2 e,
          (hp.2.2.2.2.2 true).2.2 e])
    (hs v hv r hr).1 c hc hL
  have hm : c.1 ∈ routeCoreListOne Tb Tb.transportLabel Tb.islandLabel := of_decide_eq_true hL
  rcases List.mem_append.mp hm with hm | hm
  · simp only [routeListOne, List.cons_append, List.mem_cons, List.mem_append, List.nil_append] at hm
    simp only [routeBarred, decide_eq_false_iff_not] at hfree
    rcases hm with e | e | e | e | e | e
    · exact absurd (Or.inr (Or.inl e)) hfree
    · exact absurd (Or.inr (Or.inr (Or.inl e))) hfree
    · exact absurd (Or.inl e) hfree
    · exact Or.inl e
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl e)))) hfree
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr e)))) hfree
  · obtain ⟨⟨l, k⟩, hlk, he⟩ := List.mem_map.mp hm
    simp only at he
    subst he
    exact Or.inr ⟨k, coreKindAt_of_mem (routeCoreNodup X (routeTyping X)) hlk⟩

end Route

end SymPlGH.Record.Direct
