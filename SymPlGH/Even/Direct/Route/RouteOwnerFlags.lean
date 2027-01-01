module

public import SymPlGH.Even.Direct.Route.RouteOwnerShape
public import SymPlGH.Even.Direct.Lifted.LiftedLiveRouteInstance

/-!
# The typing flags of the owners of the route are their reset flags

See Lemma 14.34.

At the respelled terminal state of the route the ports of an owner are written by segments of one letter each, as many
as the letters of the words of their ribbons (`routeOwner_portOne`, `routeOwner_portLen`). So a read run entering the
owner is read at the representative start at its place (`startPieces_place`), whose letter piece carries the label of
the place; the letter of the run carries that label. Hence on the entering runs of the owner the typing flags, the read
runs whose letters carry labels no node starts, are the reset flags, the read runs at places whose labels no node starts
(`routeOwner_typingFlags_reset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The ports of an owner of the route are written by segments of one letter each** (Lemma 14.34): the segments of
its ports are the target segments of its recipe, segments of the words at its addresses. -/
theorem routeOwner_portOne {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshapes : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) :
    ∀ q ∈ v.2, ∀ s ∈ portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q,
      ((routeDeco X p).prog (respellState p)).len s.1 = 1 := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  obtain ⟨-, -, htgt⟩ := hL.owners v hv r hr
  obtain ⟨-, hRF, -, -⟩ := ownerSegsReaders_route X hT hprobes typed hlabels hLC
    (routeOccTarget_offRail X hT hprobes typed hlabels hshapes) (fun _ _ _ _ _ _ => none) v hv r hr
  have hone : ∀ a ∈ r.addresses,
      ∀ s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a),
        ((routeDeco X p).prog (respellState p)).len s.1 = 1 :=
    fun a ha s hs => len_of_segWidth _ _ hws (hRF.one a ha s hs)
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

/-- **The ports of an owner of the route have as many segments as the words of their ribbons have letters**
(Lemma 14.34): the segments of one letter each spell the words. -/
theorem routeOwner_portLen {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshapes : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) :
    ∀ q ∈ v.2, (((routeDeco X p).words (respellState p)).word ((routeDeco X p).addrOf (respellState p) q.1)).length =
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) q.1)).length := by
  intro q hq
  have hone := routeOwner_portOne X hT hprobes typed hlabels hLC hshapes hv hr q hq
  have h := congrArg List.length (routeDeco_segLetters X p q)
  have hS := length_segsLetters_take (routeEx X) (routeDecoProg X p) ((routeDeco X p).addrOf (respellState p))
    ((routeDeco X p).segsAt (respellState p)) q
    (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q).length
  rw [List.take_length, List.take_of_length_le (by rw [portSegsW_segPairs]; simp [segPairs])] at hS
  have hsum : ((portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q).map
      fun s => (routeDecoProg X p).len s.1).sum =
      (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q).length := by
    generalize portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q = l
      at hone
    induction l with
    | nil => rfl
    | cons s l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hone s List.mem_cons_self, ih fun s' hs' => hone s' (List.mem_cons_of_mem _ hs')]
        omega
  have hP := length_portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q
  rw [hsum, hP] at hS
  have h1 : (portWordLetters (routeEx X) (routeDecoWords X p) ((routeDeco X p).addrOf (respellState p)) q).length =
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) q.1)).length :=
    h.symm.trans hS
  rw [← h1]
  obtain ⟨a, b⟩ := q
  cases b <;> simp [portWordLetters, portWordAt, portAt, length_dualWord]

/-- **On the entering runs of an owner of the route the typing flags are the reset flags** (Lemma 14.34): a
read run entering the owner is read at the representative start at its place, whose letter piece carries the label of
the place; so its letter carries the label of its place. -/
theorem routeOwner_typingFlags_reset {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshapes : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) :
    ∀ q ∈ v.2, ∀ i < ((routeDeco X p).portSegs (respellState p) q).length,
      ((routeDeco X p).entOf (respellState p) q).getD i false = true →
      (routeDecoFlags X p (respellState p) q).getD i false =
        ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false := by
  intro q hq i hi hent
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hone := routeOwner_portOne X hT hprobes typed hlabels hLC hshapes hv hr
  have hW := routeOwner_portLen X hT hprobes typed hlabels hLC hshapes hv hr
  have starts : ∀ s ∈ labelStarts (respellState p), (routeDeco X p).addrOf (respellState p) s.1 <
      ((routeDeco X p).progOf (respellState p)).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1
  have inWord : ∀ s ∈ labelStarts (respellState p),
      s.2 < ((eraseDecorated ((routeDeco X p).progOf (respellState p))).word
        ((routeDeco X p).addrOf (respellState p) s.1)).length := by
    intro s hs
    have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  -- the two flags as statements
  have htyp : (routeDecoFlags X p (respellState p) q).getD i false = true ↔
      (routeDeco X p).readRun (respellState p) q i ∧
        ¬ (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p)
          ((decoWordAt ((routeDeco X p).prog (respellState p))
            (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).1
            (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).2.1).headD default).2.1 := by
    unfold routeDecoFlags typingFlags
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, (routeDeco X p).readFlags_getD, hi, true_and]
  have hres := (routeDeco X p).resetFlags_getD (routeTableSide X).NT (respellState p) q i
  by_cases hrd : (routeDeco X p).readRun (respellState p) q i
  · obtain ⟨st, hst, hport, hn, t, ht, -, hlab⟩ := hL.readRuns v hv q hq i hi hent
      (((routeDeco X p).readFlags_getD (respellState p) q i).mpr ⟨hi, hrd⟩)
    have hq1 : st.1.1 = q.1 := congrArg Prod.fst hport
    have hq2 : readEnd ((routeDeco X p).prog (respellState p)) st.2.2.1 = q.2 := congrArg Prod.snd hport
    have hplace := startPieces_place (routeDeco X p).progOf (routeDeco X p).addrOf
      ((routeDeco X p).segsAt (respellState p)) (respellState p) starts inWord st hst
      (by rw [hport]; exact hone q hq) (by rw [hq1]; exact hW q hq) i (by rw [hport]; exact hi)
      (by rw [hn, hport])
    rw [hq2, hq1] at hplace
    have hs : st.1 ∈ labelStarts (respellState p) := (List.of_mem_zip hst).1
    obtain ⟨ℓ, -, hℓ⟩ := labelStarts_label hs
    have hpl : (((routeDeco X p).prog (respellState p)).word st.2.2.1).headD ((0, false), (0, 0), []) |>.2.1 = ℓ :=
      pieceLabel_startPieces (progOf := (routeDeco X p).progOf)
        (fun p' => derivedProg_eq (fun _ => routeRecipeDatum X p) p') (respellState p) hst hℓ
    have hletter : ((decoWordAt ((routeDeco X p).prog (respellState p))
        (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).1
        (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).2.1).headD default).2.1 = ℓ := by
      rw [List.getD_eq_getElem _ _ hi, ht, List.headD_cons, hlab, hpl]
    have hpos : positionLabel (respellState p)
        (q.1, if q.2 then ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p)
          q.1)).length - 1 - i else i) = some ℓ := by
      rw [← hplace]
      exact hℓ
    rw [hletter] at htyp
    cases h1 : (routeDecoFlags X p (respellState p) q).getD i false <;>
      cases h2 : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false
    · rfl
    · exfalso
      obtain ⟨-, -, hns⟩ := hres.mp h2
      have := htyp.mpr ⟨hrd, hns ℓ (by rw [hpos]; rfl)⟩
      rw [h1] at this
      exact absurd this (by simp)
    · exfalso
      obtain ⟨-, hns⟩ := htyp.mp h1
      have := hres.mpr ⟨hi, hrd, fun lab hlab' => by
        rw [hpos, Option.mem_some_iff] at hlab'
        rw [← hlab']
        exact hns⟩
      rw [h2] at this
      exact absurd this (by simp)
    · rfl
  · have h1 : (routeDecoFlags X p (respellState p) q).getD i false = false := by
      cases h : (routeDecoFlags X p (respellState p) q).getD i false
      · rfl
      · exact absurd (htyp.mp h).1 hrd
    have h2 : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false = false := by
      cases h : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false
      · rfl
      · exact absurd (hres.mp h).2.1 hrd
    rw [h1, h2]

end Route

end SymPlGH.Record.Direct
