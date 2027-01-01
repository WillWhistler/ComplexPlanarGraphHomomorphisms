module

public import SymPlGH.Even.Direct.Route.RouteTablesKept
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld

/-!
# The table nodes of the compiled replay of the route are kept entries off COPY of the island cores on old leaves

Theorem 14.1 and Lemmas 14.34 and 14.37.

At a terminal route-typed state whose owners have the shapes of the route, every table node of the compiled
expression of the decorated replay at the respelled state reads a label other than COPY and, at a leaf label, a word
of old letters among the words of the decoders (`routeTables_keptOffCopyOld`): `tablesAll_keptOffCopy_derived` with the
leaves on old letters (`routeLeafWord_old`). So at the data of the island cores of the route on the words of the leaves
on old letters (`routeIslandCReplayOld`) every table node of the replay of a final state reads a kept entry off COPY
(`routeReplay_kept`), the hypothesis `hkept` of `anchoredCL_routeLift` and `strandCompatibleCL_routeLift`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- **The table nodes of the compiled replay of the route read labels off COPY and leaves on old letters**
(Theorem 14.1 and Lemmas 14.34 and 14.37): `routeTables_keptOffCopy` at the words of the leaves on old letters,
the leaves of the owners of a route-typed state lying on old letters (`routeLeafWord_old`). -/
theorem routeTables_keptOffCopyOld {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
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
          routeOldLeafWords X) ∧ l ≠ (routeTable X (routeTyping X)).L.copy := by
  have hwf := hT.wellFormed.recipes
  refine tablesAll_keptOffCopy_derived _ (routeTableSide X).NT _ (fun _ => routeRecipeDatum X p) (respellState p)
    (fun _ => tableFree_cutCap _ _ _) (routeDeco_coupon X hT) _ (routeOldLeafWords X) _ ?_
    (route_copyFree_respell X hwf shapes)
  refine leafWords_respellState hwf ?_
  intro v hv r hr c hc hl
  have hw := leafWords_of_pattern (decL := fun l => decide (l ∈ (routeTable X (routeTyping X)).decoders false ++
    (routeTable X (routeTyping X)).decoders true)) typed.1 typed.2.2.1 (fun dec hdec => ⟨of_decide_eq_true hdec, ?_⟩)
    (fun v hv r hr => routeLeafPattern X (shapes v hv r hr).1) v hv r hr c hc hl
  · refine List.mem_filter.mpr ⟨hw, List.all_eq_true.mpr fun y hy => decide_eq_true ?_⟩
    exact routeLeafWord_old X typed v hv r hr c hc hl y hy
  · obtain ⟨s, hs⟩ : ∃ s, dec ∈ (routeTable X (routeTyping X)).decoders s := by
      rcases List.mem_append.mp (of_decide_eq_true hdec) with hd | hd
      · exact ⟨false, hd⟩
      · exact ⟨true, hd⟩
    exact routeTyping_listOne X (Or.inr (routeKeyData_decoders X s dec hs))

/-- **Every table node of the replay of a final state reads a kept entry off COPY of the island cores on old leaves**
(Lemmas 14.34 and 14.37): the hypothesis `hkept` of `anchoredCL_routeLift` at `routeIslandCReplayOld`. -/
theorem routeReplay_kept
    {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1)
    (M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) laws)
    (hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a →
        lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true)
    {ι : Type} (final : ι → MacroState) {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (shapes : ∀ x, RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (x : ι) (hT : TerminalState (routeTable X (routeTyping X)) (final x)) :
    (compressReplayC ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
        (routeDeco X (final x)).raOf (decoCapOf (routeTableSide X).NT (routeDeco X (final x)))
        (respellState (final x))).TablesAll fun l s t =>
      (routeIslandCReplayOld X hB1 M hlineOld final hwf typed shapes).Keep l
        (portWordAt (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
          (respellState (final x))) s)
        (portWordAt (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
          (respellState (final x))) t) ∧ l ≠ (routeTable X (routeTyping X)).L.copy :=
  routeTables_keptOffCopyOld X hT (typed x) (shapes x)

end Route

end SymPlGH.Record.Direct
