module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCoordCarriers

/-!
# The strip tables of the evaluation expression at the kit (Section 14.10, Lemma 14.47;
Lemma 14.37)

A strip entry of the island table of `D⁺` has its far word of old letters (`plusIslandTableI_stripOld`, from the
strip entry of the route). So at every strip table of an expression with an expansion over the island table of `D⁺`
the turn slots are those of a strip (`privStripTurns`) and the far letters of its target and their duals are no
colours of `D⁺` (`kit_stripTables`): the outer letters `Y` and `Yᵛ` of the target `Y Q Yᵛ` are unsummed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)

/-- **The words of a strip entry of the island table of `D⁺`, with its far word of old letters**: its
source is the enlarged leg of the strand of its side, its target the far word, the enlarged leg and the dual of the
far word, and the far word is a word of old letters of the route. -/
theorem plusIslandTableI_stripOld {l : ℕ} {s : Bool} (hs : (𝐤) l = some (.sl s)) {u v : Word}
    {e' : OExpr (plusRD X (𝐑) (𝐱)).signature (u.map (plusLo X (𝐑) (𝐱))) (v.map (plusLo X (𝐑) (𝐱)))}
    (he : plusIslandTableI X B V l u v = some e') :
    (u = enlargedLegWord ((𝕋).L.strand s) ∧
      v = RouteCoupons.farWordOf v ++ (enlargedLegWord ((𝕋).L.strand s) ++
        WordNode.dualWord (RouteCoupons.farWordOf v))) ∧
    ∀ y ∈ RouteCoupons.farWordOf v, y.1 ∈ (𝕋).oldLetters := by
  have hl : plusStripL X l = true := by
    unfold plusStripL coreStripL
    rw [hs]
  rw [plusIslandTableI_strip X B V hl u v] at he
  obtain ⟨e₀, he₀⟩ := plusIslandOf_some_inv X (𝐑) (𝐱) he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hs] at he₀
  simp only [RouteCoupons.coreAt] at he₀
  split_ifs at he₀ with h
  obtain ⟨e'', he'', -⟩ := Option.map_eq_some_iff.mp he₀
  exact ⟨h, slAtOf_old he''⟩

/-- **The strip tables of an expression over the island table of `D⁺`** (Lemma 14.47): at every strip table
of an expression with an expansion, the turn slots carried are those of a strip, and every letter of its target off
the middle (a far letter or the dual of one) is no colour of `D⁺`. -/
theorem kit_stripTables (rail : Letter → Bool) (ws : WordProgram) {c : CExpr (plusRD X (𝐑) (𝐱)).signature}
    (hE : (CExpr.expandVars (𝐗) ws c).isSome) :
    ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool), (p, CExpr.table l s₁ t₁) ∈ leavesFrom c 0 → coreStripL (𝐤) l = true →
      privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws l s₁ t₁ = privStripTurns ws s₁ t₁ ∧
      ∀ j (hj : j < (portWordAt ws t₁).length),
        (j < ((portWordAt ws t₁).length - (portWordAt ws s₁).length) / 2 ∨
          ((portWordAt ws t₁).length - (portWordAt ws s₁).length) / 2 + (portWordAt ws s₁).length ≤ j) →
        plusSm X (𝐑) (𝐱) ((𝐗).letterOf ((portWordAt ws t₁)[j]'hj)) = false := by
  intro p l s₁ t₁ hp hsl
  have hEe := expands_of_mem_leavesFrom (𝐗) ws c 0 hE _ hp
  simp only [CExpr.expandVars, Option.isSome_map] at hEe
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
  have he'' : plusIslandTableI X B V l (portWordAt ws s₁) (portWordAt ws t₁) = some e' := he'
  have htr := plusStripL_ne_trLabel X l hsl
  refine ⟨by simp [privTabTurns, htr, hsl], ?_⟩
  obtain ⟨sb, hsb⟩ := plusStripL_label X hsl
  obtain ⟨⟨hu, hv⟩, hold⟩ := plusIslandTableI_stripOld X B V hsb he''
  set Y := RouteCoupons.farWordOf (portWordAt ws t₁) with hY
  set U := portWordAt ws s₁ with hU
  set W := portWordAt ws t₁ with hW
  have hlenW : W.length = Y.length + (U.length + Y.length) := by
    have h := congrArg List.length hv
    rw [← hu] at h
    simpa [WordNode.dualWord] using h
  have hm : (W.length - U.length) / 2 = Y.length := by omega
  intro j hj hjr
  rw [hm] at hjr
  have hget : W[j]? = (Y ++ (U ++ WordNode.dualWord Y))[j]? := by
    rw [hu]; exact congrArg (fun w => w[j]?) hv
  rw [List.getElem?_eq_getElem hj] at hget
  rcases hjr with hjr | hjr
  · rw [List.getElem?_append_left hjr] at hget
    have hy : W[j] = Y[j] := Option.some.inj (hget.trans (List.getElem?_eq_getElem hjr))
    show plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) W[j]) = false
    rw [hy]
    exact plusSm_old X (𝐑) (𝐱) (hold _ (List.getElem_mem hjr))
  · have h1 : ¬ j < Y.length := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at hget
    have hk : j - Y.length - U.length < Y.length := by omega
    have hi : Y.length - 1 - (j - Y.length - U.length) < Y.length := by omega
    unfold WordNode.dualWord at hget
    rw [List.getElem?_map, List.getElem?_reverse hk, List.getElem?_eq_getElem hi, Option.map_some] at hget
    have hy := Option.some.inj hget
    show plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) W[j]) = false
    rw [hy]
    have hdl := plusSm_dual X (𝐑) (𝐱) Y[Y.length - 1 - (j - Y.length - U.length)]
    exact (hdl.trans (plusSm_old X (𝐑) (𝐱) (hold _ (List.getElem_mem hi)))) ▸ rfl

/-- **The strip tables of an expression over the island table of `D⁺`, at the strip labels off the transport label**:
`kit_stripTables` for a strip test `l ≠ trL ∧ coreStripL l`. -/
theorem kit_stripTablesL (rail : Letter → Bool) (ws : WordProgram) {c : CExpr (plusRD X (𝐑) (𝐱)).signature}
    (hE : (CExpr.expandVars (𝐗) ws c).isSome) (trL : ℕ) :
    ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool), (p, CExpr.table l s₁ t₁) ∈ leavesFrom c 0 →
      (l != trL && coreStripL (𝐤) l) = true →
      privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws l s₁ t₁ = privStripTurns ws s₁ t₁ ∧
      ∀ j (hj : j < (portWordAt ws t₁).length),
        (j < ((portWordAt ws t₁).length - (portWordAt ws s₁).length) / 2 ∨
          ((portWordAt ws t₁).length - (portWordAt ws s₁).length) / 2 + (portWordAt ws s₁).length ≤ j) →
        plusSm X (𝐑) (𝐱) ((𝐗).letterOf ((portWordAt ws t₁)[j]'hj)) = false :=
  fun p l s₁ t₁ hp hl => kit_stripTables X B V rail ws hE p l s₁ t₁ hp (by
    simp only [Bool.and_eq_true] at hl; exact hl.2)

end Kit

end SymPlGH.Paper.Section14Record
