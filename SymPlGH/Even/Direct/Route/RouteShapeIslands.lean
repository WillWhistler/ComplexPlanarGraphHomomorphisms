module

public import SymPlGH.Even.Direct.ShapeIslandCores
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteIslandLabels

/-!
# The island cores of the owners of the route

Lemma 14.37 (the island cores; at the root of the tree the enlarged disk is the row `u`) and Theorem 14.1 (the
island coupons are physical, the old labels and the currents are old).

At the route the labels of the island cores fall into the classes read by the probe evaluator, by their kinds
(`routeCoreOf`): the closure, local, strip and leaf labels are of list `1`, none of them is an old label, the transport
label or a decoder, the classes are disjoint, and the labels of the island shapes on the strand of a shore are of their
classes (`routeIslandLabelFacts`). So every owner recipe of a state with the shapes of the route has, at each of its
islands, an island core for every decoder test that admits the decoders of the shores at the coupons of the recipe
(`routeIslandsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The kinds of the island core labels of the route**: the kind of each label of the island core coupons read by the
table of the route. -/
abbrev routeIslandKinds : ℕ → Option CoreKind :=
  routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **A label with a kind of island core at the route is of list `1` and the label of an island shape.** -/
theorem routeCoreOf_some {l : ℕ} {k : CoreKind}
    (h : routeIslandKinds X l = some k) :
    (routeTableSide X).NT.listOne l = true ∧ ∃ sh, l = (routeTable X (routeTyping X)).islandLabel sh := by
  obtain ⟨rfl, hk⟩ := routeCoreOf_mem h
  refine ⟨(routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) _ _ hk, ?_⟩
  cases k with
  | cl s ch => exact ⟨.cl ((routeTable X (routeTyping X)).L.strand s) 0 ch, rfl⟩
  | cu s => exact ⟨.cu ((routeTable X (routeTyping X)).L.strand s), rfl⟩
  | dp s => exact ⟨.dp ((routeTable X (routeTyping X)).L.strand s), rfl⟩
  | sl s => exact ⟨.sl ((routeTable X (routeTyping X)).L.strand s) [], rfl⟩
  | dl s => exact ⟨.dl ((routeTable X (routeTyping X)).L.strand s) [], rfl⟩

/-- A closure label of the route has a kind of island core. -/
theorem routeCoreOf_of_close {l : ℕ}
    (h : coreCloseL (routeIslandKinds X) l = true) :
    ∃ k, routeIslandKinds X l = some k := by
  unfold coreCloseL at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- A label that is no island label is no closure label at the route. -/
theorem routeClose_false {l : ℕ} (hl : ∀ sh, l ≠ (routeTable X (routeTyping X)).islandLabel sh) :
    coreCloseL (routeIslandKinds X) l = false := by
  cases h : coreCloseL (routeIslandKinds X) l
  · rfl
  · obtain ⟨k, hk⟩ := routeCoreOf_of_close X h
    obtain ⟨sh, rfl⟩ := (routeCoreOf_some X hk).2
    exact absurd rfl (hl sh)

/-- A label of a kind of island core at the route is its own kind. -/
theorem routeCoreOf_label_kind {k : CoreKind} (hk : k ∈ coreKinds (routeTable X (routeTyping X))) :
    routeIslandKinds X
      (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) = some k :=
  routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) hk

/-- **The labels of the island cores of the route** (Lemma 14.37): the closure labels are of list `1`, none of them is
an old label, the transport label or a decoder, the local, strip and leaf labels are no closure labels, and the labels
of the island shapes on the strand of a shore are closure (at a chart of the shore), local, strip and leaf labels. -/
theorem routeIslandLabelFacts :
    IslandLabelFacts (routeTable X (routeTyping X))
      (coreCloseL (routeIslandKinds X))
      (coreLocalL (routeIslandKinds X))
      (coreStripL (routeIslandKinds X))
      (coreLeafL (routeIslandKinds X))
      (routeTableSide X).NT.listOne where
  one l h := by
    obtain ⟨k, hk⟩ := routeCoreOf_of_close X h
    exact (routeCoreOf_some X hk).1
  old l hl := routeClose_false X fun sh e =>
    ((routeTable X (routeTyping X)).islandLabel_apart sh).1 (e ▸ hl)
  tr := routeClose_false X fun sh e => ((routeTable X (routeTyping X)).islandLabel_apart sh).2.2.2.2.1 e.symm
  dec s d hd := routeClose_false X fun sh e =>
    (((routeTable X (routeTyping X)).islandLabel_apart sh).2.2.2.2.2.2 s).2.1 (e ▸ hd)
  loc l h := by
    unfold coreLocalL at h
    unfold coreCloseL
    split at h <;> simp_all
  str l h := (coreStrip_disj _ l h).1
  leaf l h := by
    have := (coreLeaf_disj _ l h).1
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  cl s ch hch N := by
    show coreCloseL _ (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.cl s ch)) =
      true
    unfold coreCloseL
    rw [routeCoreOf_label_kind X (mem_coreKinds (Or.inr ⟨ch, hch, rfl⟩))]
  cu s := by
    show coreLocalL _ (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.cu s)) =
      true
    unfold coreLocalL
    rw [routeCoreOf_label_kind X (mem_coreKinds (Or.inl (Or.inl rfl)))]
  dp s := by
    show coreLocalL _ (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.dp s)) =
      true
    unfold coreLocalL
    rw [routeCoreOf_label_kind X (mem_coreKinds (Or.inl (Or.inr (Or.inl rfl))))]
  sl s _ := by
    show coreStripL _ (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.sl s)) =
      true
    unfold coreStripL
    rw [routeCoreOf_label_kind X (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))]
  dl s _ := by
    show coreLeafL _ (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.dl s)) =
      true
    unfold coreLeafL
    rw [routeCoreOf_label_kind X (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))]

/-- **Every owner recipe of a state with the shapes of the route has, at each of its islands, an island core** for every
decoder test admitting the decoders of the shores at the coupons of the recipe (Lemma 14.37): the island test and
the classes of the labels are those of the kinds of the island cores of the route. -/
theorem routeIslandsR {p : MacroState} (hs : routeShapes X p) {decOK : ℕ → ℕ → ℕ → Prop}
    (hdec : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ (routeTable X (routeTyping X)).decoders false ++ (routeTable X (routeTyping X)).decoders true →
        decOK c.1 c.2.1 c.2.2) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      Expr.IslandsR (coreCloseL (routeIslandKinds X))
        (IslandCoreR (coreCloseL (routeIslandKinds X))
          (coreLocalL (routeIslandKinds X))
          (coreStripL (routeIslandKinds X))
          (coreLeafL (routeIslandKinds X)) decOK) r :=
  fun v hv r hr => RouteRecipeShape.islandsR_dec (routeIslandLabelFacts X) (hs v hv r hr).1 (hdec v hv r hr)

end Route

end SymPlGH.Record.Direct
