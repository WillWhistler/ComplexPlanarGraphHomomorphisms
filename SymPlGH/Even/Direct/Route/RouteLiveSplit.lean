module

public import SymPlGH.Even.Direct.Route.RouteLiveAssembly
public import SymPlGH.Even.Direct.NormAtLabels

/-!
# The reference data of the split merged oracle of the route read live letters

Lemmas 14.36 and 14.37.

The merged table of the route split by the kinds of its keys reads only letters carrying the labels of letters read by
the merged table (`exists_label_expandM_normAt`), so every reference datum of the split merged oracle carries the
label of a live letter (`routeLiveData_split`, as `routeLiveData`): the hypothesis `hlive` of `routeFam_hstart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every reference datum of the split merged oracle of the route carries the label of a live
letter** (Lemmas 14.36 and 14.37): the hypothesis `hlive` of `routeFam_hstart`; the split reads
letters with the labels of letters of the
merged table (`exists_label_expandM_normAt`), which carry labels of live letters as in `routeLiveData`. -/
theorem routeLiveData_split {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (wp : CExpr (routeRd X).signature → List ℕ) (S : SharedPositions (routeRd X)) (Pc : DecoProgram)
    (tab : List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (routeRd X)))) (sm : Fin (routeRd X).letters → Bool)
    (inp : List (ℕ × DecoSel (routeRd X) AccTerm))
    (hS : PositionsSharedAt (routeRail X) sm ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) (routeStripL X) inp S)
    (hkey : ∀ off τ, S.turns.lookup off = some τ → ∀ x ∈ expandM S.extra τ, ∃ off' σ,
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.lookup off' = some σ ∧
      ∃ y ∈ expandM ((routeDeco X p).prog (respellState p)) σ, y.1.2.1 = x.1.2.1)
    (hmoved : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ (origs.lookup off).getD [] →
      KeyRuns.phiOf tab w < Pc.length ∧ Pc.word (KeyRuns.phiOf tab w) = ((routeDeco X p).prog (respellState p)).word w)
    (hlivep : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ (origs.lookup off).getD [] →
      RouteLiveNode X p w) (kinds : List ℕ) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) (routeDecoWords X p) hreaders₀ (routeDecoExpr X p)
        (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab (routeRail X) S.turns origs).1) (compactProg S Pc)
        wp)[m]? = some (Sum.inl dl) →
      ∃ u : DecoLetter, u.2.1 = dl.2.2.1 ∧ RouteLiveLetter X p u := by
  intro m dl hdm
  obtain ⟨off, x₀, hx₀, hxl₀⟩ := exists_key_expandM_of_inl_mem_turnDataL Tl (routeEx X).letterOf tl hreaders₀ hdual _
    _ _ _ 0 dl (List.mem_of_getElem? hdm)
  rw [getD_lookup_normTurns] at hx₀
  obtain ⟨x, hx, hxl⟩ := exists_label_expandM_normAt (compactProg S Pc) _ _ _ hx₀
  rcases expandM_routeMerged S Pc tab (routeRail X) origs hS.1 off hx with
    ⟨w, b, s, e, y, hq, u, hu, hul⟩ | ⟨τ, hτ, z, hz, hzl⟩
  · obtain ⟨w₀, hq₀, rfl⟩ := exists_piece_of_moved tab origs off hq
    obtain ⟨hlt, hword⟩ := hmoved off w₀ b s e y hq₀
    have hlive := hlivep off w₀ b s e y hq₀
    rw [compactProg, decoWordAt_append_of_lt _ _ hlt, decoWordAt_congr_word hword] at hu
    obtain ⟨u', hu'l, hu'⟩ := routeLiveLabel_of_node X hlive hu
    exact ⟨u', by rw [hu'l, hul, hxl, hxl₀.1], hu'⟩
  · obtain ⟨off', σ, hσ, y, hy, hyl⟩ := hkey off τ hτ z hz
    have hW := routeDecoFinalW_live X hT hprobes typed hlabels hLC hpos
    obtain ⟨u', hu'l, hu'⟩ := cov_expandM_of_refsLabelled σ (hW (off', σ) (pair_mem_of_lookup hσ)) y hy
    exact ⟨u', by rw [hu'l, hyl, hzl, hxl, hxl₀.1], hu'⟩

end Route

end SymPlGH.Record.Direct
