module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeaves

/-!
# The crossings of the private expression pass the letters they continue (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

A table **passes the letters it continues** (`CrossLetters`) when every letter of its target that it passes stands in
its source at the place it continues, as the same letter. A table of `D⁺` passes the letter `j + 1` of its target
`A' Y` from the letter `j` of its source `Y A` (`plusCrossLetters`); a leaf of an island core passes the letter `j` of
its target `Z` from the letter `j + 1` of its source `[Aᵛ] Z [A]`; so the tables of the private expression pass the
letters they continue (`privCrossLetters`, `privCrossLetters_kit`), leaf by leaf (`crossLetters_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The tables of an expression pass the letters they continue**: a letter of the target of a table that it passes
is the letter of its source that it continues. -/
def CrossLetters : CExpr S → Prop
  | .table l s t => ∀ j < (portWordAt ws t).length, passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?
  | .comp f g => CrossLetters f ∧ CrossLetters g
  | .tensor f g => CrossLetters f ∧ CrossLetters g
  | _ => True

/-- **The tables among the leaves pass the letters they continue.** -/
theorem crossLetters_leaves : ∀ (c : CExpr S) (o : ℕ), CrossLetters ws passes c →
    ∀ o' l s t j, (o', CExpr.table l s t) ∈ leavesFrom c o → j < (portWordAt ws t).length → passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?
  | .comp f g, o, h, o', l, s, t, j, hm, hj, hp => by
      rcases List.mem_append.mp hm with hm | hm
      · exact crossLetters_leaves f o h.1 o' l s t j hm hj hp
      · exact crossLetters_leaves g _ h.2 o' l s t j hm hj hp
  | .tensor f g, o, h, o', l, s, t, j, hm, hj, hp => by
      rcases List.mem_append.mp hm with hm | hm
      · exact crossLetters_leaves f o h.1 o' l s t j hm hj hp
      · exact crossLetters_leaves g _ h.2 o' l s t j hm hj hp
  | .table l₀ s₀ t₀, o, h, o', l, s, t, j, hm, hj, hp => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨-, rfl, rfl, rfl⟩ := hm
      exact h j hj hp
  | .occ _, _, _, _, _, _, _, _, hm, _, _ | .read _, _, _, _, _, _, _, _, hm, _, _
  | .select _, _, _, _, _, _, _, _, hm, _, _ | .identity _, _, _, _, _, _, _, _, hm, _, _
  | .cup _, _, _, _, _, _, _, _, hm, _, _ | .cap _, _, _, _, _, _, _, _, hm, _, _ => by
      simp [leavesFrom] at hm

end Generic

section Private

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusEvalTableT X R ex isl)

/-- **The tables of `D⁺` pass the letters they continue**: the letter `j + 1` of the target `A' Y` of a table is the
letter `j` of its source `Y A`. -/
theorem plusCrossLetters (ws : WordProgram) : ∀ (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) → CrossLetters ws (plusPasses ws) c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table l s t, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      have he' : plusTableT X R ex l (portWordAt ws s) (portWordAt ws t) = some e := he
      obtain ⟨Y, A, A', hu, hv⟩ : ∃ (Y : Word) (A A' : Letter), portWordAt ws s = Y ++ [A] ∧
          portWordAt ws t = A' :: Y := by
        rcases (plusTableT_cases X R ex he').2 with hc | ⟨-, ht⟩
        · obtain ⟨s', Y, hu, hv, -⟩ := crossTable_shape X R ex hc
          exact ⟨Y, _, _, hu, hv⟩
        · obtain ⟨Y, N, hu, hv, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
          exact ⟨Y, _, _, hu, hv⟩
      intro j hj hp
      obtain ⟨hj0, hc⟩ := hp
      rw [hc]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hv] at hj ⊢
      rw [hu, Nat.add_sub_cancel]
      simp only [List.length_cons] at hj
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨plusCrossLetters ws f hf, plusCrossLetters ws g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨plusCrossLetters ws f hf, plusCrossLetters ws g hg⟩

/-- **The tables of the private expression pass the letters they continue**, when its leaf tables do. -/
theorem privCrossLetters (ws : WordProgram) (leafL : ℕ → Bool) (hleafTr : leafL (plusTrLabel X R) = false)
    (hleaf : ∀ (l : ℕ) (s t : ℕ × Bool)
      (e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusLo X R ex)) ((portWordAt ws t).map (plusLo X R
          ex))),
      leafL l = true → (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e →
      CrossLetters ws (privPasses X R leafL ws) (.table l s t : CExpr (plusRD X R ex).signature)) :
    ∀ (c : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v}
    {ps : List ℕ}, CExpr.expandVars (𝐗) ws c = some (E, ps) → CrossLetters ws (privPasses X R leafL ws) c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table l s t, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      by_cases hl : l = plusTrLabel X R
      · subst hl
        have he' : (plusX X R ex).table (plusTrLabel X R) (portWordAt ws s) (portWordAt ws t) = some e := by
          rw [← privTable_tr (X := X) (R := R) (ex := ex) (rail := rail) (isl := isl)]; exact he
        have hE : CExpr.expandVars (plusX X R ex) ws (.table (plusTrLabel X R) s t) = some (⟨_, _, e⟩, []) := by
          simp only [CExpr.expandVars, he']
          rfl
        have H := plusCrossLetters X R ex ws (.table (plusTrLabel X R) s t) hE
        intro j hj hp
        rcases hp with hp | hp
        · exact H j hj hp.2
        · rw [hleafTr] at hp
          exact absurd hp.1 Bool.false_ne_true
      · cases hlf : leafL l with
        | false =>
            intro _ _ hp
            rcases hp with hp | hp
            · exact absurd hp.1 hl
            · rw [hlf] at hp
              exact absurd hp.1 Bool.false_ne_true
        | true => exact hleaf l s t e hlf he
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨privCrossLetters ws leafL hleafTr hleaf f hf, privCrossLetters ws leafL hleafTr hleaf g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨privCrossLetters ws leafL hleafTr hleaf f hf, privCrossLetters ws leafL hleafTr hleaf g hg⟩

end Private

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {B : KitBlocks X} {V : KitBanks B}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)

/-- **The tables of the private expression at the kit pass the letters they continue** (`CrossLetters`): a leaf
passes the letter `j` of its target from the letter `j + 1` of its source `[Aᵛ] Z [A]`, the same letter. -/
theorem privCrossLetters_kit (rail : Letter → Bool) (ws : WordProgram) (c : CExpr (plusRD X (𝐑) (𝐱)).signature)
    {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) :
    CrossLetters ws (privPasses X (𝐑) (coreLeafL (𝐤)) ws) c := by
  refine privCrossLetters (isl := kitIslandTableI X B V) X (𝐑) (𝐱) rail ws (coreLeafL (𝐤)) coreLeafL_trLabel
    (fun l s t e hlf he => ?_) c hE
  intro j hj hp
  rcases hp with hp | ⟨-, -, hcont⟩
  · exact absurd hp.1 (coreLeafL_ne_trLabel l hlf)
  · obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hlf
    have hsrc := plusIslandTableI_leaf_source hsh (show plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) =
      some e from he)
    rw [hcont, hsrc]
    refine ⟨by simp; omega, ?_⟩
    rw [List.singleton_append, List.getElem?_cons_succ, List.getElem?_append_left hj]

/-- **A crossing of the private expression at the kit passes a letter equal to the source letter it continues**,
leaf by leaf. -/
theorem privCross_kit (rail : Letter → Bool) (ws : WordProgram) (c : CExpr (plusRD X (𝐑) (𝐱)).signature)
    {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) :
    ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      privPasses X (𝐑) (coreLeafL (𝐤)) ws l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]? :=
  crossLetters_leaves ws _ c 0 (privCrossLetters_kit rail ws c hE)

end Kit

end SymPlGH.Paper.Section14Record
