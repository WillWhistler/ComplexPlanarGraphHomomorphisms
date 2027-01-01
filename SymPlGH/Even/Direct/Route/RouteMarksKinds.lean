module

public import SymPlGH.Even.Direct.Route.RouteCarriedCover
public import SymPlGH.Even.Direct.Replay.ReplayLiveKinds

/-!
# The starts of the compiled state of the route read letters of the sorts of their labels

Section 14 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a variable
`x_tau`, a position of the code of its reader).

The start variables of an owner read the letters of the decorated letters of their carried positions, and the read
variables of its strand starts the letters of the starts; so they read letters of the sort of their labels when every
letter of the decorated program has the sort of its label (`kinds_ownerNodeF`). At the respelled terminal state of the
route, in the decorated replay of the route, every start of the compiled state is a reader variable of the compiled
expression (`routeFinalM_readers`), and the start variable of a carried entry reads a letter of the sort of the letter
of the entry (`routeFinalW_kinds`): the hypotheses `hmarks` and `hkind` of the carried slots at the reading at an
assignment (`carriedSlot_of_positionsCarried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Owners

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (carries : Fin R.signature.coupons → Bool)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

/-- **The start variables of an owner read letters of the sort of their labels** (Lemma 14.34): a start of
its recipe reads the letter of the decorated letter of its carried position, and a read variable the letter of its
strand start; every letter of the decorated program has the sort of its label, and a letter and its dual one sort. -/
theorem kinds_ownerNodeF (p : MacroState) (v : MacroVertex) (recipe : Recipe) (hrec : v.1 = .inr recipe)
    (D : DecoReading R) (hlo : D.lo = X.letterOf) (hNT : ∀ a, NT.readLetter a = X.letterOf a)
    (hW : WordsOK NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (compressDeco progOf addrOf p) X
      carries recipe)
    (hA : AtomsOK NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p)
      (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
      (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
      tabV rail TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc (segsAt p) (raOf p) = [])
    (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length)
    (hlabel : LabelSorts X (compressDeco progOf addrOf p))
    (hsort : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a))
    (nd : v.2.Nodup) :
    MarksKinds (labelSort X (compressDeco progOf addrOf p))
      (nodeExprReadsC X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p v)
      (ownerMarksF NT progOf addrOf raOf cutsAtOf segsAt memOf p v recipe) := by
  have hws : ∀ a, ((compressDeco progOf addrOf p).word a).map Prod.fst = (compressWords progOf addrOf p).word a :=
    fun a => word_eraseDecorated _ a
  have hC := nodeExprC_owner NT T progOf addrOf raOf cutsAtOf p v recipe hrec
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc (segsAt p) (raOf p)).length := by rw [hsrc]; rfl
  have hn : nVars (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe) =
      nVars (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
        (cutCapsOf NT progOf addrOf raOf cutsAtOf p) v) := by
    rw [hC]
  unfold ownerMarksF
  rw [hn]
  refine marksKinds_reads X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf)
    (labelSort X (compressDeco progOf addrOf p)) p starts inWord hlabel hsort v nd _ [] ?_
  intro s hs a ha
  obtain ⟨e, he, -, rfl⟩ := (mem_startMarks _).mp hs
  obtain ⟨t', ht', -, hk⟩ := passCarriedR_kinds NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p)
    (compressDeco progOf addrOf p) X carries (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
    (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v) tabV rail TableOK hws D hlo hNT recipe 0 0 [] hW hA hl0
    e he
  rw [Nat.sub_zero] at hk
  obtain ⟨tail, htail⟩ := varKinds_withReads (readLetterOf X progOf addrOf p) (readEnd (compressDeco progOf addrOf p))
    (progOf p).length (addrOf p) v.2 (startPieces progOf addrOf p)
    (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
      (cutCapsOf NT progOf addrOf raOf cutsAtOf p) v)
  have hlt : e.2.2 <
      (CExpr.varKinds (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe)).length :=
    (List.getElem?_eq_some_iff.mp hk).1
  unfold nodeExprReadsC at ha
  rw [show (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false))) =
    readLetterOf X progOf addrOf p from rfl, htail, hC, List.getElem?_append_left hlt, hk] at ha
  obtain rfl := Option.some.inj (Option.some.inj ha)
  have hcl : carriedLabel (compressDeco progOf addrOf p) e = t'.2.1 := by
    simp only [carriedLabel, List.getD_eq_getElem?_getD, ht', Option.getD_some]
  rw [hlo, hcl]
  exact lab_decoWordAt X (labelSort X (compressDeco progOf addrOf p)) (compressDeco progOf addrOf p) hlabel hsort _ _ _
    t' ht'

end Owners

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The starts of the nodes of the respelled state are reader variables, of the sorts of their labels**
(Lemma 14.34): at the respelled state of a terminal state of the route, in the decorated replay of the
route, every start of a node is a reader variable of the node with its reads, of a letter of the sort of its label. -/
theorem routeNodeMarks_kinds {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    ∀ v ∈ (respellState p).1.2.2,
      (∀ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
          (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
          (routeDeco X p).memOf (respellState p) v).1,
        ∃ a, (CExpr.varKinds (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (cutCapsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt) (respellState p) v))[s.2]? = some (some a)) ∧
      MarksKinds (labelSort (routeEx X) ((routeDeco X p).prog (respellState p)))
        (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (cutCapsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt) (respellState p) v)
        (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
          (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
          (routeDeco X p).memOf (respellState p) v) := by
  set Dd := routeDeco X p with hDd
  set p' := respellState p with hp'
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, (((Dd.prog p').word a).map Prod.fst = (Dd.words p').word a) := fun a => word_eraseDecorated _ a
  let DR : DecoReading (routeRd X) := ⟨(routeEx X).letterOf, fun _ a => ⟨0, hpos a⟩, fun _ => 1⟩
  have hDlo : DR.lo = (routeEx X).letterOf := rfl
  have hsort := (routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
  have starts : ∀ s ∈ labelStarts p', Dd.addrOf p' s.1 < (Dd.progOf p').length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) p' s.1
  have inWord : ∀ s ∈ labelStarts p', s.2 < ((eraseDecorated (Dd.progOf p')).word (Dd.addrOf p' s.1)).length := by
    intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  have hnd := ports_nodup_of_opposite p'.1 hT'.wellFormed hT'.opposite
  intro v hv
  have nd : v.2.Nodup := (List.nodup_flatMap.mp hnd).1 v hv
  rcases hv1 : v.1 with l | recipe
  · obtain ⟨hl1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hv1
    have hm : nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt
        Dd.segsAt Dd.memOf p' v =
        couponNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf Dd.segsAt p'
          v := by
      simp only [nodeMarksOfF, hv1, nodeMarksOf, hl1, Bool.false_eq_true, ↓reduceIte]
    rw [hm]
    refine ⟨marksI_coupon (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
      Dd.raOf Dd.cutsAt Dd.segsAt (Dd.resetFlags (routeTableSide X).NT) DR p' v l k hv1 hl1 hk hin hout (fun _ => 1)
      (forall₂_portLetters Dd p' (routeEx X) DR hDlo (fun _ => 1) (fun q hq => hL.ribbons v hv q hq)
        (forall₂_couponMembers (Dd.segsAt p') (Dd.addrOf p') (Dd.resetFlags (routeTableSide X).NT p') v.2)) nd, ?_⟩
    exact kinds_couponNode (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
      Dd.raOf Dd.cutsAt Dd.segsAt (routeCarry X) p' starts inWord hL.sorts hsort hL.ribbons
      (routeDeco_couponNodes X hT hprobes typed) v hv nd l hv1
  · obtain ⟨hW, hsrc, -⟩ := hL.owners v hv recipe hv1
    have hA := atomsOK_deco (routeTableSide X).NT (Dd.words p') (Dd.raOf p') (Dd.cutsAt p') (Dd.segsAt p')
      (Dd.memOf p' v) _ _ (fun _ _ _ _ _ => none) _ (routeRail X) (Dd.prog p') _ _ recipe 0 0 [] hW
      (creatorsAt_decoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p' v
        recipe hv1)
      (hL.threadIn v hv recipe hv1) (tablesDeco_true _ _ _ _ _ recipe) (hL.dual v hv recipe hv1)
    have hm : nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt
        Dd.segsAt Dd.memOf p' v =
        ownerMarksF (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p' v recipe := by
      simp only [nodeMarksOfF, hv1]
    rw [hm]
    refine ⟨marksI_owner (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
      Dd.raOf Dd.cutsAt Dd.segsAt (cwDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        Dd.memOf) (cvDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (routeCarry X) (fun _ _ _ _ _ => none) (routeRail X) (fun _ _ _ _ _ _ => True) DR p' v recipe hv1 hDlo hws hW hA
      hsrc nd _, ?_⟩
    exact kinds_ownerNodeF (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
      Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf (routeCarry X) (fun _ _ _ _ _ => none) (routeRail X)
      (fun _ _ _ _ _ _ => True) p' v recipe hv1 DR hDlo (fun _ => rfl) hW hA hsrc starts inWord hL.sorts hsort nd

end Route

end SymPlGH.Record.Direct
