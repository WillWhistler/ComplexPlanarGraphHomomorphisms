module

public import SymPlGH.Even.Direct.Elim.ElimOwnerShape
public import SymPlGH.Even.Direct.Elim.ElimOwnerInv
public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerOcc
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.Route.RouteNodeLetters
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.Route.RouteElimNodes

/-!
# The shape of the owners of the route for their typed strands

Lemma 12.1 and Section 14, at the typed datum (Lemma 14.37).

At the respelled terminal state of the route every owner has the shape its typed strands use (`OwnerWalkShape`,
`ownerWalkShape_route`): its recipe reads distinct addresses with tables continuing every letter once (the facts of
the terminal segments), it is typed by segments of one letter each over labelled words spelling them, its output is
the word of its row (`routeOwner_out`), its target segments are the segments of its ports and its ports read the words
of their ribbons (the laws of the decorated replay of the route), when its tables read their joined ends together and
its leaves other than the occurrences are untwisted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- The segments of the target of a recipe are segments of the words at its addresses. -/
theorem fst_mem_segTgt (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ra : ℕ → ℕ) :
    ∀ (r : Recipe), ∀ s ∈ r.segTgt segs ra, ∃ a ∈ r.addresses, ∃ s' ∈ segs (ra a), s'.1 = s.1
  | .coupon _ _ t, s, hs => ⟨t, by simp [Expr.addresses], s, hs, rfl⟩
  | .identity w, s, hs => ⟨w, by simp [Expr.addresses], s, hs, rfl⟩
  | .cup w, s, hs => by
      simp only [Expr.segTgt, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ⟨w, by simp [Expr.addresses], s, hs, rfl⟩
      · obtain ⟨s', hs', e⟩ := fst_mem_dualSegs hs
        exact ⟨w, by simp [Expr.addresses], s', hs', e⟩
  | .cap _, s, hs => by simp [Expr.segTgt] at hs
  | .comp f g, s, hs => by
      obtain ⟨a, ha, h⟩ := fst_mem_segTgt segs ra g s hs
      exact ⟨a, by simp [Expr.addresses, ha], h⟩
  | .tensor f g, s, hs => by
      simp only [Expr.segTgt, List.mem_append] at hs
      rcases hs with hs | hs
      · obtain ⟨a, ha, h⟩ := fst_mem_segTgt segs ra f s hs
        exact ⟨a, by simp [Expr.addresses, ha], h⟩
      · obtain ⟨a, ha, h⟩ := fst_mem_segTgt segs ra g s hs
        exact ⟨a, by simp [Expr.addresses, ha], h⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The output of an owner of the route is the word of its row** (Lemma 14.34): its recipe is typed by segments from
the empty word to the segments of its ports, which read the words of their ribbons. -/
theorem routeOwner_out {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    outLettersC (routeEx X) ((routeDeco X p).words (respellState p))
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r) =
      rowWordLetters (routeEx X) ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2 := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  obtain ⟨hW, -, htgt⟩ := hL.owners v hv r hr
  refine ((letters_recipeC_cuts (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).prog (respellState p)) (routeEx X) _ hws
      (fun _ => rfl) r hW).2.1).trans ?_
  rw [segDecoWord_congr_key _ htgt]
  exact (segDecoWord_ports (routeEx X) _ _ _ _ hws v.2 (fun q hq => hL.ribbons v hv q hq)).trans
    (by simp [rowWordLetters])

/-- **The joins of an owner of the route keep the rails** (Section 14): joined letters are one letter or mates, and a
mate of a rail letter is a rail letter. -/
theorem routeOwner_railJoin {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ e e', Expr.joinPartner (respellState p).1.1 (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) r e = some e' →
      routeRail X ((((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) e'.1.1)).getD
          e'.1.2 (0, false)) =
        routeRail X ((((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) e.1.1)).getD
          e.1.2 (0, false)) := by
  intro e e' h
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hB.segs hv hr
  have hTy : r.Typed (respellState p).1.1 := (hB.segs.words v hv r hr).1
  have hTC := hB.segs.tables v hv r hr
  obtain ⟨h1, h2⟩ := Expr.joinPartner_mem _ _ _ r h
  have haddr : ∀ x : ℕ × ℕ, x ∈ Expr.positions (respellState p).1.1 r → x.1 ∈ r.addresses := fun x hx => by
    obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
    exact ((Expr.mem_posWord _).mp hxw).1 ▸ hw
  rw [routeDeco_word X hv hr (haddr _ h2), routeDeco_word X hv hr (haddr _ h1)]
  obtain ⟨φ, hJ, -⟩ := Expr.joinPartner_joins _ _ _ r h
  rcases hJ with hJ | hJ
  · have hl := (Expr.labLetter_of_joins _ _ _ _ r hLT hTy hTC _ _ φ hJ).2
    simp only [Expr.letterOf] at hl
    rw [hl]
    cases φ <;> simp [letterFlip, routeRail_dualLetter]
  · have hl := (Expr.labLetter_of_joins _ _ _ _ r hLT hTy hTC _ _ φ hJ).2
    simp only [Expr.letterOf] at hl
    rw [hl]
    cases φ <;> simp [letterFlip, routeRail_dualLetter]

/-- **An owner of the route has the shape of its typed strands** (Lemma 14.34), at any lifted letters, when
its tables read their joined ends together (`htab`) and its leaves other than the occurrences are untwisted
(`huntw`). -/
theorem ownerWalkShape_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshapes : routeShapes X p)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    (htab : ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (.coupon c.1 c.2.1 c.2.2) e = some e' →
        routeRail X ((((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) e.1.1)).getD
          e.1.2 (0, false)) = false →
        TabJoined TL (routeEx X) ((routeDeco X p).words (respellState p)) (routeTableSide X).NT
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
          ((routeDeco X p).prog (respellState p)) ((routeDeco X p).segsAt (respellState p)) c e e')
    (huntw : LeavesUntwisted TL (routeEx X) ((routeDeco X p).words (respellState p))
      (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r)) :
    OwnerWalkShape TL (routeEx X) ((routeDeco X p).words (respellState p)) (routeTableSide X).NT
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).prog (respellState p)) ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p)) (respellState p).1.1
      (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) r
      v.2 := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  obtain ⟨hW, -, htgt⟩ := hL.owners v hv r hr
  obtain ⟨-, hRF, -, -⟩ := ownerSegsReaders_route X hT hprobes typed hlabels hLC
    (routeOccTarget_offRail X hT hprobes typed hlabels hshapes) (fun _ _ _ _ _ _ => none) v hv r hr
  have hdeco := wordsOK_atom r hW
  have hone : ∀ a ∈ r.addresses,
      ∀ s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a),
        ((routeDeco X p).prog (respellState p)).len s.1 = 1 :=
    fun a ha s hs => len_of_segWidth _ _ hws (hRF.one a ha s hs)
  refine ownerWalkShape_of_words hws (fun _ => rfl) (owner_nodup hB.segs hv hr) (hB.once v hv r hr)
    (fun a ha => (length_word_of_segs hws (hRF.one a ha) (hdeco a ha)).trans (hRF.len a ha)) hRF.len hW hdeco hone
    htab (routeOwner_railJoin X hT hprobes typed hlabels hLC hv hr) huntw
    (routeOwner_out X hT hprobes typed hlabels hLC hv hr) htgt
    (fun q _ => routeDeco_segLetters X p q) ?_
  intro q hq s hs
  have hkey : segKey s ∈ (r.segTgt ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).raOf (respellState p))).map segKey := by
    rw [htgt]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q, hq, hs⟩)
  obtain ⟨s', hs', he⟩ := List.mem_map.mp hkey
  have h1 : (segKey s').1 = (segKey s).1 := congrArg Prod.fst he
  simp only [segKey] at h1
  obtain ⟨a, ha, s'', hs'', e⟩ := fst_mem_segTgt _ _ r s' hs'
  rw [← h1, ← e]
  exact hone a ha s'' hs''

end Route

end SymPlGH.Record.Direct
