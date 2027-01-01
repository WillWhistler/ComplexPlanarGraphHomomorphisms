module

public import SymPlGH.Even.Direct.Route.RouteCarriedCover
public import SymPlGH.Even.Direct.TerminalEnds
public import SymPlGH.Even.Direct.RecipeAnchors
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts
public import SymPlGH.Even.Direct.TerminalValues
public import SymPlGH.Even.Direct.Cut.CutGraph

/-!
# Every letter of an owner off the rails carries the label of a start

Section 14 (every letter occurrence of the expansion lies on one strand, and a strand ends at a leg of a bounded
coupon that is not a continuation or at a current argument of a transport, or it is a circle; every strand has a
chosen start, at an end or at a cut of a circle, with a variable `x_tau`; the letters of the decorated words carry the
start variable of their strand).

At the respelled terminal state of the route, in the decorated replay of the route, every letter off the rails of a
word of an owner recipe carries the label of a start of some node (`routeRecipeLetters_started`). The word at an address
of the recipe is spelled by its segments, one letter node each, so a letter of it is the letter of the node of its
segment, read in an orientation, with the label of that node (`exists_segment_of_mem_decoWordAt`). The letters of one
strand have segments of one node (the keys of the strands). The strand of the letter is anchored: at a place of the
target of the owner where it enters, whose node is a port segment with the label of a place of the drawing read at a
node; at an end where it enters its letter inside a coupon, an end read by a variable (`readerEnd_of_anchorEnd`) whose
carried position reads the segment of its letter; or at the cut of its circle, whose reader is a carried position
reading the segment of the cut letter (`exists_passCarriedR_cut`). The labels read by carried positions are labels of
starts (`labelsCovered_routeAt`), so the letter carries the label of a start (`recipeLetter_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Letters

/-- **A letter of a word spelled by letter nodes is the letter of the node of one of its segments**, read forward or
as its dual, with the label of that node (Lemma 14.34). -/
theorem exists_segment_of_mem_decoWordAt {P : DecoProgram} {σ : List (ℕ × Bool × Bool × ℕ)} {j : ℕ}
    (hW : segDecoWord P σ = P.word j) (hnode : ∀ s ∈ σ, ∃ l, P.node s.1 = .letter l) {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt P j b) :
    ∃ i, ∃ hi : i < σ.length, ∃ l, P.node σ[i].1 = .letter l ∧ u.2.1 = l.2 ∧
      (u.1 = (orientedLetter P σ[i]).1 ∨ u.1 = dualLetter (orientedLetter P σ[i]).1) := by
  have hw : P.word j = σ.map (orientedLetter P) := by rw [← hW, segDecoWord_of_letters hnode]
  have key : ∃ i, ∃ hi : i < σ.length, u = orientedLetter P σ[i] ∨ u = DecoLetter.dual (orientedLetter P σ[i]) := by
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu
      obtain ⟨w, hw', rfl⟩ := hu
      rw [hw] at hw'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      exact ⟨i, hi, Or.inr rfl⟩
    · simp only [decoWordAt, ↓reduceIte] at hu
      rw [hw] at hu
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      exact ⟨i, hi, Or.inl rfl⟩
  obtain ⟨i, hi, hui⟩ := key
  obtain ⟨l, hl⟩ := hnode _ (List.getElem_mem hi)
  have hlab : (orientedLetter P σ[i]).2.1 = l.2 := by
    simp only [orientedLetter, hl]
    split_ifs <;> rfl
  refine ⟨i, hi, l, hl, ?_, ?_⟩
  · rcases hui with rfl | rfl
    · exact hlab
    · exact hlab
  · rcases hui with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end Letters

section Owners

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)
  (listOne : ℕ → Bool) (lab : ℕ → List LabelSeg)

/-- **The reader of a cut of a cap of a recipe is a carried position reading the segment of the cut letter**
(Section 12): a circle starts at its cut. -/
theorem exists_passCarriedR_cut : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), ∀ w ∈ Expr.capAddrs r,
    ∀ c ∈ cutsAt w, ∃ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms, e.2.1 = segRef segs ra (w, c.1)
  | .cap _, _, _, _, w, hw, c, hc => by
      simp only [Expr.capAddrs, List.mem_singleton] at hw
      subst hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨_, List.mem_map.mpr ⟨((cutsAt w)[i], i),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩, rfl⟩
  | .coupon _ _ _, _, _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .identity _, _, _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .cup _, _, _, _, w, hw, _, _ => by simp [Expr.capAddrs] at hw
  | .comp f g, offW, offV, ms, w, hw, c, hc => by
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨e, he, h2⟩ := exists_passCarriedR_cut f offW offV ms w h c hc
        exact ⟨e, List.mem_append_left _ he, h2⟩
      · obtain ⟨e, he, h2⟩ := exists_passCarriedR_cut g _ _ _ w h c hc
        exact ⟨e, List.mem_append_right _ he, h2⟩
  | .tensor f g, offW, offV, ms, w, hw, c, hc => by
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨e, he, h2⟩ := exists_passCarriedR_cut f offW offV _ w h c hc
        exact ⟨e, List.mem_append_left _ he, h2⟩
      · obtain ⟨e, he, h2⟩ := exists_passCarriedR_cut g _ _ _ w h c hc
        exact ⟨e, List.mem_append_right _ he, h2⟩

/-- **An end of a recipe at which a strand starts, off the rails, is read by a variable** (Lemma 14.24): the
end inside an occurrence of an output letter, the new current and the current argument inside a transport. -/
theorem readerEnd_of_anchorEnd {r : Recipe} (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    {e : (ℕ × ℕ) × Bool} (ha : Expr.AnchorEnd ws0 listOne transportLabel r e)
    (hoff : rail (Expr.letterOf ws0 e.1) = false) :
    ∃ c ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c e.1 e.2 := by
  rcases ha with ⟨c, hc, hl, h1, h2, h3⟩ | ⟨c, hc, h0, h1, h2, h3, h4⟩ | ⟨c, hc, h0, h1, h2, h3⟩
  · exact ⟨c, hc, Or.inl ⟨(hLL c hc).symm.trans hl, h1, h2, h3, hoff⟩⟩
  · exact ⟨c, hc, Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)⟩
  · exact ⟨c, hc, Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)⟩

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **Every letter off the rails of a word of a route owner carries a covered label** (Section 14), with the facts of
the starts of the owner: its words spelled by letter nodes carrying the letters of the recipe; the letters of one
strand reading segments of one node; every end off the rails anchored at a place of the target where its strand
enters, at an end where it starts, or at the first end of the cut letter of its circle, each cut a cut of its cap; the
labels of the nodes of the places of the target and those read by the carried positions satisfying `Cov`. -/
theorem recipeLetter_covered (Cov : ℕ × ℕ → Prop) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    (hletter : ∀ a ∈ r.addresses, (P.word (ra a)).map Prod.fst = ws0.word a)
    (hnode : ∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), ∃ l, P.node s.1 = .letter l)
    (hkey : ∀ x y, x ∈ Expr.positions ws0 r → Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r x y →
      (segRef segs ra x).1 = (segRef segs ra y).1)
    (hanc : ∀ e : (ℕ × ℕ) × Bool, e.1 ∈ Expr.positions ws0 r → rail (Expr.letterOf ws0 e.1) = false →
      ∃ A : (ℕ × ℕ) × Bool, Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r e.1 A.1 ∧
        A.1 ∈ Expr.positions ws0 r ∧
        ((A ∈ Expr.tgtEnds ws0 r ∧ Expr.endOut lab A = false) ∨ Expr.AnchorEnd ws0 listOne transportLabel r A ∨
          ∃ x ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r, A = (x, false)))
    (hcut : ∀ x ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r,
      x.2 ∈ (cutsAt x.1).map Prod.fst)
    (hport : ∀ (K : ℕ) (x : ℕ × ℕ) (b' : Bool), (Expr.tgtPos ws0 r)[K]? = some (x, b') →
      ∀ (o : Bool) (t' : DecoLetter), (decoWordAt P (segRef segs ra x).1 o)[0]? = some t' → Cov t'.2.1)
    (hcar : ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r 0 0 [], ∀ t' : DecoLetter,
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' → Cov t'.2.1) :
    ∀ t ∈ r.addresses, ∀ b : Bool, ∀ u ∈ decoWordAt P (ra t) b, rail u.1 = false → Cov u.2.1 := by
  intro t ht b u hu hoffu
  -- the letter is the letter of the node of a segment, with the label of the node
  obtain ⟨i, hi, l, hl, hul, hu1⟩ := exists_segment_of_mem_decoWordAt (wordsOK_atom r F.words t ht) (hnode t ht) hu
  have hw : P.word (ra t) = (segs (ra t)).map (orientedLetter P) := by
    rw [← wordsOK_atom r F.words t ht, segDecoWord_of_letters (hnode t ht)]
  have hmap : (segs (ra t)).map (fun s => (orientedLetter P s).1) = ws0.word t := by
    rw [← hletter t ht, hw, List.map_map]
    rfl
  have hi0 : i < (ws0.word t).length := by rw [← hmap, List.length_map]; exact hi
  have hlet : (orientedLetter P (segs (ra t))[i]).1 = Expr.letterOf ws0 (t, i) := by
    have h := congrArg (fun w => w[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0, Option.map_some,
      Option.some.injEq] at h
    simp only [Expr.letterOf, List.getD_eq_getElem _ _ hi0]
    exact h
  -- the letter of the recipe is off the rails
  have hoff : rail (Expr.letterOf ws0 (t, i)) = false := by
    rw [← hlet]
    rcases hu1 with h | h
    · rw [← h]; exact hoffu
    · rw [← F.railDual, ← h]; exact hoffu
  have hpos : (t, i) ∈ Expr.positions ws0 r := List.mem_flatMap.mpr ⟨t, ht, (Expr.mem_posWord ws0).mpr ⟨rfl, hi0⟩⟩
  -- the node of its segment
  have hseg : (segRef segs ra (t, i)).1 = (segs (ra t))[i].1 := by
    simp only [segRef, List.getD_eq_getElem _ _ hi]
  -- the labels read at the nodes of the strand
  have hread : ∀ y, Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r (t, i) y → ∀ o : Bool,
      ∃ t' : DecoLetter, (decoWordAt P (segRef segs ra y).1 o)[0]? = some t' ∧ t'.2.1 = u.2.1 := by
    intro y hy o
    rw [← hkey _ _ hpos hy, hseg]
    have hs := decoWordAt_of_letter (s := ((segs (ra t))[i].1, o, false, 0)) hl
    refine ⟨orientedLetter P ((segs (ra t))[i].1, o, false, 0), by rw [show decoWordAt P (segs (ra t))[i].1 o =
      [orientedLetter P ((segs (ra t))[i].1, o, false, 0)] from hs]; rfl, ?_⟩
    rw [hul]
    simp only [orientedLetter, hl]
    cases o <;> rfl
  -- a carried position reading the segment of a letter of the strand reads the label
  have hcarY : ∀ y, Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r (t, i) y →
      ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [], e.2.1 = segRef segs ra y → Cov u.2.1 := by
    intro y hy e he hey
    obtain ⟨t', ht', hl'⟩ := hread y hy (segRef segs ra y).2.2
    rw [← hl']
    refine hcar e (passCarriedR_sub NT ws ra cutsAt segs cw cv P r 0 0 [] e he) t' ?_
    rw [hey]
    exact ht'
  -- the anchor of the strand
  obtain ⟨A, hlink, hApos, hcase⟩ := hanc ((t, i), false) hpos hoff
  have hoffA : rail (Expr.letterOf ws0 A.1) = false := by
    rw [← Expr.rail_eq_of_linked F.labTyped F.typed F.cont F.railDual hlink]
    exact hoff
  rcases hcase with ⟨htgt, -⟩ | hstart | ⟨x, hx, rfl⟩
  · -- a place of the target where the strand enters
    obtain ⟨K, hK⟩ := List.mem_iff_getElem?.mp htgt
    unfold Expr.tgtEnds at hK
    rw [List.getElem?_map] at hK
    obtain ⟨⟨x, b'⟩, hxb, hx⟩ := Option.map_eq_some_iff.mp hK
    have hx1 : x = A.1 := by rw [← hx]
    subst hx1
    obtain ⟨t', ht', hl'⟩ := hread A.1 hlink false
    rw [← hl']
    exact hport K A.1 b' hxb false t' ht'
  · -- an end where the strand starts, read by a variable
    obtain ⟨c, hc, hy⟩ := readerEnd_of_anchorEnd NT rail ws0 transportLabel listOne F.listOneEq hstart hoffA
    have hl0 : ([] : List AccTerm).length = (r.segSrc segs ra).length := by rw [F.src]; rfl
    obtain ⟨e, he, -, hey⟩ := readerEnd_entry_segRef NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps
      tabV rail TableOK ws0 transportLabel coreOf chartL hws F.fresh F.inFlags r 0 0 [] F.nodup F.occEmpty F.words
      F.atoms hl0 F.readers c hc A.1 A.2 hy
    exact hcarY A.1 hlink e he hey
  · -- the cut of a circle, read at its cap
    have hcap : x.1 ∈ Expr.capAddrs r :=
      ((Expr.mem_capLetters ws0 rail).mp ((Expr.mem_circleCutsOf ws0 listOne _ rail).mp hx).1).1
    obtain ⟨c, hc, hcx⟩ := List.mem_map.mp (hcut x hx)
    obtain ⟨e, he, hey⟩ := exists_passCarriedR_cut NT ws ra cutsAt segs cw cv P r 0 0 [] x.1 hcap c hc
    rw [hcx] at hey
    exact hcarY x hlink e he hey

end Owners

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every letter off the rails of a word of an owner of the route carries the label of a start** (Section 14): at
the respelled state of a terminal state of the route, typed, its probes within its program, with its owner labels,
label components and owner shapes, whose owners have the facts of their starts, in the decorated replay of the route,
every letter off the rails of the decorated word, in either orientation, at an address of the recipe of an owner
carries the label of a start of some node. The strands of the owners are anchored (`hanc`: at a
place of the target where the strand enters, at a free end where it enters its letter, or at the first end of the cut
letter of its circle), and a free end off the rails where a strand enters its letter, off the target, is an end at which
a strand starts (`hfree`). -/
theorem routeRecipeLetters_started {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (hstarts : RouteOwnerStarts X p)
    (hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p₁ : MacroState}
      {lab : ℕ → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc →
      r.Typed p₁.1.1 → r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r →
      (∀ a, rail (dualLetter a) = rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r →
      rail (Expr.letterOf p₁.1.1 e.1) = false →
      Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧
        Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e ∧
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈
          Expr.positions p₁.1.1 r ∧
        ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈
              Expr.tgtEnds p₁.1.1 r ∧
            Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) =
              false) ∨
          Expr.FreeEnd p₁.1.1 listOne tsrc lab r
            (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∨
          ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r,
            Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)))
    (hfree : ∀ {p₁ : MacroState}, TerminalState (routeTable X (routeTyping X)) p₁ →
      p₁.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) →
      ∀ {v : MacroVertex}, v ∈ (respellState p₁).1.2.2 → ∀ {r : Recipe}, v.1 = .inr r →
      ∀ {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
        {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {cw cv : ℕ → List AccTerm} {P : DecoProgram}
        {Xc : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature}
        {letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]}
        {carries : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature.coupons → Bool}
        {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
        {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
        {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)}
        {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop}
        {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg},
        OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps tabV
          (routeRail X) TableOK (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) chartL lab r →
        r.OccEmpty (respellState p₁).1.1 (routeTableSide X).NT.listOne →
        ∀ {s : (ℕ × ℕ) × Bool}, Expr.FreeEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab r s →
        routeRail X (Expr.letterOf (respellState p₁).1.1 s.1) = false →
        Expr.AnchorEnd (respellState p₁).1.1 (routeTableSide X).NT.listOne
          (routeTable X (routeTyping X)).transportLabel r s) :
    ∀ (vi : ℕ) (r : Recipe), (CutGraph.vertexAt (respellState p) vi).1 = .inr r → ∀ t ∈ r.addresses, ∀ b : Bool,
      ∀ u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t) b,
        routeRail X u.1 = false →
        ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
          (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = u.2.1 := by
  intro vi r hr t ht b u hu hoffu
  -- the owner
  have hvi : vi < (respellState p).1.2.2.length := by
    by_contra h
    rw [CutGraph.vertexAt, List.getD_eq_default _ _ (Nat.le_of_not_lt h)] at hr
    exact Sum.inl_ne_inr hr
  have hv : CutGraph.vertexAt (respellState p) vi ∈ (respellState p).1.2.2 := by
    rw [CutGraph.vertexAt, List.getD_eq_getElem _ _ hvi]
    exact List.getElem_mem hvi
  obtain ⟨letterCup, tabOrig, tabSteps, tabV, TableOK, F⟩ := hstarts _ hv r hr
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hS := segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
  have hlab := labelsCovered_routeAt X hT hprobes typed hlabels hLC hstarts
  have hocc := hshapes.occEmpty_respell hT.wellFormed.recipes _ hv r hr
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  -- the segment of a letter has the node of its key
  have hseg : ∀ x ∈ Expr.positions (respellState p).1.1 r,
      segRef ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).raOf (respellState p)) x =
        ((letterKey (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
            (respellState p) (CutGraph.vertexAt (respellState p) vi) r x).1, 0,
          (letterKey (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
            (respellState p) (CutGraph.vertexAt (respellState p) vi) r x).2.1) :=
    fun x hx => segRef_terminal hS (routeRail X) (routeTableSide X).NT hv hr hx
  refine recipeLetter_covered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hws
    (fun ℓ => ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = ℓ)
    F ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht b u hu hoffu
  · -- the words of the owner carry the letters of its recipe
    intro a ha
    have h := congrArg (List.map Prod.fst) (word_prog_derivedRa (routeTableSide X).NT
      (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr ha))
    rw [List.map_map, map_fst_recipeLabelled] at h
    exact h
  · -- the segments of the words of the owner are letter nodes
    exact fun a ha => oneLetter_terminal hS _ _ _ (routeTableSide X).NT hv hr ha
  · -- the letters of one strand read segments of one node
    intro x y hx hxy
    rw [hseg x hx, hseg y (Expr.positions_of_linked _ _ _ hxy hx)]
    exact letterKey_fst_of_linked hS hv hr hxy
  · -- every end off the rails is anchored
    intro e he hoff
    obtain ⟨-, hl, hApos, hc⟩ := hanc F.nodup F.once F.typed F.labTyped F.cont F.railDual he hoff
    have hlink := Expr.linked_of_endLinked (Expr.endLinked_of_cutLinked (Relation.EqvGen.symm _ _ hl))
    refine ⟨_, hlink, hApos, ?_⟩
    rcases hc with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl (hfree hT typed hv hr F hocc h ?_))
      rw [← Expr.rail_eq_of_linked F.labTyped F.typed F.cont F.railDual hlink]
      exact hoff
    · exact Or.inr (Or.inr h)
  · -- the cuts of the circles are cuts of the cap words
    intro x hx
    have hc : x ∈ (routeRecipeDatum X p).cuts := by
      show x ∈ circleCuts _ _ _ (respellState p)
      refine List.mem_flatMap.mpr ⟨_, hv, ?_⟩
      simp only [nodeCircleCuts, hr]
      exact hx
    exact mem_derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p) hc
  · -- the places of the target have the nodes of port segments, whose labels are read at nodes
    intro K x b' hK o t' ht'
    have hx : x ∈ Expr.positions (respellState p).1.1 r := Expr.tgtPos_mem _ r (x, b') (List.mem_of_getElem? hK)
    rw [hseg x hx] at ht'
    obtain ⟨v', hv', m, hm, hml⟩ := portKey_label_read hS hT'.opposite (fun _ => routeRecipeDatum X p)
      (readEnd ((routeDeco X p).prog (respellState p))) (fun _ => 0) hv hr hK o ht'
    obtain ⟨s, hs, hsl⟩ := readsMarks_label_mem (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p).progOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (routeDeco X p).memOf (respellState p) v' 0 hm
    exact ⟨v', hv', s, hs, hsl.trans hml⟩
  · -- the labels read by the carried positions of the owner are covered
    intro e he t' ht'
    refine hlab _ hv e ?_ t' ht'
    unfold nodeCarriedOf
    rw [hr]
    exact List.mem_append_left _ he

end Route

end SymPlGH.Record.Direct
