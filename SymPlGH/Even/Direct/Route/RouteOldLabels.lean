module

public import SymPlGH.Even.Direct.Route.RouteTableSide

/-!
# The old labels and the rails of the route

Section 14 and Lemma 14.37. At the route no old label is of
list `1` (`routeListOne_old`): the labels of list `1` are the strips, COPY, the transport, the charts and the labels of
the island cores, none of them old. The rails of the route read the letter only, not its orientation, so a letter and
its dual are rails together (`routeRail_dualLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **No old label is of list `1` at the route** (for Lemma 14.13): the labels of list `1` are the strips, COPY,
the transport, the charts and the labels of the island cores, and none of them is old. -/
theorem routeListOne_old : ∀ l ∈ (routeTable X (routeTyping X)).oldLabels, (routeTableSide X).NT.listOne l = false :=
  fun _ hold => (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_old (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) _ _ (routeTable X (routeTyping X)).transportApart.1
    (fun _ hk => coreLabel_islandLabel_not_old hk) hold

/-- **A letter and its dual are rails of the route together** (Theorem 14.1): the rails read the letter only. -/
theorem routeRail_dualLetter (a : Letter) : routeRail X (dualLetter a) = routeRail X a := rfl

end Route

end SymPlGH.Record.Direct
