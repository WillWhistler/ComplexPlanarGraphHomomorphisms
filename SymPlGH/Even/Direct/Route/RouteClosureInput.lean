module

public import SymPlGH.Even.Direct.Route.RouteNodeTurns
public import SymPlGH.Even.Direct.Route.RouteShapeIslands

/-!
# The island cores of the route expand with one input letter

Lemma 14.37 (the closure of the chart `[Nᵛ] → [Aᵛ, A]`), Lemma 14.22.

A composite passing the island test expands with one input letter when every entry of the table at a closure label
has one input letter (`expandVars_input_island`): its input is that of its closure coupon. At the route every type of
a closure label is the closure of a chart type, from one letter to the two rails (`routeClosure_types_input`), so
every entry of the table of the route at a closure label has one input letter (`routeTable_close_input`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram} {closeL : ℕ → Bool}

/-- **A composite passing the island test expands with one input letter** when every entry of the table at a closure
label has one input letter: the input of the composite is that of its closure coupon. -/
theorem expandVars_input_island (htab : ∀ l u v e, closeL l = true → X.table l u v = some e → u.length = 1)
    {c : CExpr S} (hc : isIslandC closeL c = true) {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) : E.1.length = 1 := by
  cases c with
  | comp f g =>
      cases f with
      | table l s t =>
          obtain ⟨u, v, w, e, e', pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE
          simp only [CExpr.expandVars] at hf
          obtain ⟨e₀, h₀, he⟩ := Option.map_eq_some_iff.mp hf
          have hu : (portWordAt ws s).map X.letterOf = u := congrArg (fun z => z.1.1) he
          show u.length = 1
          rw [← hu, List.length_map]
          exact htab l _ _ e₀ hc h₀
      | _ => simp [isIslandC] at hc
  | _ => simp [isIslandC] at hc

end Generic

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

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **Every type of a closure label of the route has one input letter** (Lemma 14.37): a closure label is no old label
and no decoder, so its types are the closures of the chart types, from the dual of the current to the two rails. -/
theorem routeClosure_types_input {l : ℕ} (hl : coreCloseL (routeIslandKinds X) l = true) {t : Word × Word}
    (ht : t ∈ routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes l) : t.1.length = 1 := by
  have hold : l ∉ (routeTable X (routeTyping X)).oldLabels := fun h => by
    rw [(routeIslandLabelFacts X).old l h] at hl
    cases hl
  have hdec : l ∉ decoderLabels (routeTable X (routeTyping X)) := fun h => by
    rcases List.mem_append.mp h with h | h
    · rw [(routeIslandLabelFacts X).dec false l h] at hl
      cases hl
    · rw [(routeIslandLabelFacts X).dec true l h] at hl
      cases hl
  simp only [routeTypes, hold, ↓reduceIte] at ht
  change t ∈ ([] ++ decoderTypesAt (routeTable X (routeTyping X)) (routeTableInputs X).decoderTypes l) ++
    closureTypes (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
      (routeChartTypes X (routeTyping X)) l at ht
  simp only [decoderTypesAt, hdec, ↓reduceIte, List.nil_append] at ht
  unfold closureTypes at ht
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨ch, -, hch⟩ := List.mem_flatMap.mp hs
  split at hch
  · obtain ⟨t₀, -, h₀⟩ := List.mem_filterMap.mp hch
    unfold closureType at h₀
    split at h₀
    · cases h₀
      rfl
    · cases h₀
  · cases hch

/-- **Every entry of the table of the route at a closure label has one input letter** (Lemma 14.37): it is the coupon of
the catalogue at a closure type of the label. -/
theorem routeTable_close_input {l : ℕ} {u v : Word}
    {e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (v.map (routeEx X).letterOf)}
    (hl : coreCloseL (routeIslandKinds X) l = true) (he : (routeTableSide X).table l u v = some e) : u.length = 1 := by
  have hl' := hl
  unfold coreCloseL at hl'
  split at hl'
  · rename_i s ch hk
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some (h := hk)] at he
    simp only [RouteCoupons.coreAt] at he
    unfold RouteCoupons.clAtOf at he
    split_ifs at he with hkey
    obtain ⟨rfl, -⟩ := routeCoreOf_mem hk
    exact routeClosure_types_input X hl ((mem_keys_occ (routeKeyData X (routeTyping X))).mp hkey.1).2
  · cases hl'

end Route

end SymPlGH.Record.Direct
