module

public import SymPlGH.Even.Direct.Route.RouteCopyFree
public import SymPlGH.Even.Direct.Route.RouteLiftTables
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.DerivedExprTables
public import SymPlGH.Even.Direct.Route.RouteIslandLeaves
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions

/-!
# The table nodes of the compiled expression of the decorated replay are kept entries off COPY

Theorem 14.1 and Lemmas 14.34 and 14.37.

The table nodes of the compiled expression of the derived decorated replay are the coupons of list `1` of its owners
at the copies of their words (`tablesAll_compressReplayC_owners`, `words_derivedRa`). So every table node reads a
kept entry off COPY, a leaf on one of the words of the leaves and a label other than COPY, when the coupons of the
owners do (`tablesAll_keptOffCopy_derived`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Derived

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (dd : MacroState → RecipeDatum)

/-- **Every table node of the compiled expression of the derived decorated replay reads a kept entry off COPY**
(Lemmas 14.34 and 14.37): when the coupon nodes are of list `0`, the caps have no table, every leaf
coupon of an owner has its output word among the words `Zs` and no coupon of list `1` of an owner is labelled `copyL`.
-/
theorem tablesAll_keptOffCopy_derived (p : MacroState)
    (hcap : ∀ w, (decoCapOf NT (derivedDeco NT dd) p w).TableFree)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) (leafL : ℕ → Bool) (Zs : List Word)
    (copyL : ℕ)
    (hleaf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, leafL c.1 = true → p.1.1.word c.2.2 ∈ Zs)
    (hcopy : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → c.1 ≠ copyL) :
    (compressReplayC X NT T (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
        (decoCapOf NT (derivedDeco NT dd)) p).TablesAll fun l _ t =>
      (leafL l = true → portWordAt (compressWords (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf p) t ∈ Zs) ∧
        l ≠ copyL := by
  refine tablesAll_compressReplayC_owners X NT T (derivedDeco NT dd) p hcap hcoupon fun v hv r hr c hc hL => ?_
  refine ⟨fun hl => ?_, hcopy v hv r hr c hc hL⟩
  have ha : c.2.2 ∈ recipeAddrs p := by
    unfold recipeAddrs
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨v, hv, by rw [hr]; exact (recipeTriples_addresses r c hc).2⟩
  show (compressWords (derivedProg dd) wrapperAddr p).word (derivedRa dd p c.2.2) ∈ Zs
  rw [words_derivedRa dd p ha]
  exact hleaf v hv r hr c hc hl

end Derived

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

/-- **No vacuum of a current of the route is COPY**: the vacuum of a bank current is a label of the table, numbered
from `6`, and off the bank currents the vacuum is the host passage label. -/
theorem route_vacuumOf_ne_copy (N : ℕ) :
    ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl).vacuumOf N ≠
      (routeTable X (routeTyping X)).L.copy := by
  show (routeTableInputs X).foldVacuumOf N ≠ 0
  unfold EvenTableInputs.foldVacuumOf
  split
  · simp [EvenTableInputs.labelNumber, TableLabel.number]
  · have := (routeTableInputs X).six_le_hostPassLabel
    omega

/-- **No coupon of list `1` of an owner of the respelled state of the route is COPY** (Theorem 14.1
and Lemma 14.37), at a
state whose owners have the shapes of the route. -/
theorem route_copyFree_respell {p : MacroState} {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ} (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length)
    (shapes : RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → c.1 ≠ (routeTable X (routeTyping X)).L.copy := by
  intro v' hv' r' hr' c' hc' hL
  obtain ⟨v, hv, r, hr, c, hc, e1, -⟩ := respell_triple hwf hv' hr' hc'
  rw [e1] at hL ⊢
  exact routeRecipeShape_copyFree (routeTable X (routeTyping X)).transportApart.2.1
    (fun L R h => (routeTable X (routeTyping X)).physicalLabels.1
      (h ▸ (((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X)
        rfl).productAdjointOld L R).1))
    (route_vacuumOf_ne_copy X) (shapes v hv r hr).1 c hc hL

/-- **Every table node of the compiled expression of the route is a kept entry off COPY**
(Theorem 14.1 and Lemmas 14.34 and 14.37): at the respelled terminal state whose owners are
route-typed and have the shapes of the
route, every leaf node reads one of the words of the leaves of the route and no table node is COPY. -/
theorem routeTables_keptOffCopy {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (shapes : RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl p) :
    (compressReplayC ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)).TablesAll fun l _ t =>
      (coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = true →
        portWordAt (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) t ∈
          routeLeafWords X) ∧ l ≠ (routeTable X (routeTyping X)).L.copy := by
  have hwf := hT.wellFormed.recipes
  refine tablesAll_keptOffCopy_derived _ (routeTableSide X).NT _ (fun _ => routeRecipeDatum X p) (respellState p)
    (fun _ => tableFree_cutCap _ _ _) (routeDeco_coupon X hT) _ (routeLeafWords X) _ ?_
    (route_copyFree_respell X hwf shapes)
  refine leafWords_respellState hwf ?_
  refine leafWords_of_pattern (decL := fun l => decide (l ∈ (routeTable X (routeTyping X)).decoders false ++
    (routeTable X (routeTyping X)).decoders true)) typed.1 typed.2.2.1 (fun dec hdec => ⟨of_decide_eq_true hdec, ?_⟩)
    (fun v hv r hr => routeLeafPattern X (shapes v hv r hr).1)
  obtain ⟨s, hs⟩ : ∃ s, dec ∈ (routeTable X (routeTyping X)).decoders s := by
    rcases List.mem_append.mp (of_decide_eq_true hdec) with hd | hd
    · exact ⟨false, hd⟩
    · exact ⟨true, hd⟩
  exact routeTyping_listOne X (Or.inr (routeKeyData_decoders X s dec hs))

end Route

end SymPlGH.Record.Direct
