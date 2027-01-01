module

public import SymPlGH.Even.Direct.LabelsCoveredNodes
public import SymPlGH.Even.Direct.LabelsCoveredEnds

/-!
# The labels read at the owners are those of the starts of their strands

Lemma 14.34: every strand τ of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable x_τ. Its position at a piece is x_τ carried along the strand
(Lemma 14.34).

The decorated letter of a one-letter node carries one label in both orientations (`label_decoWordAt_flip`). In a route
owner a carried position at a start variable carries the label of a start of the owner. A carried position at an end
at which its strand arrives reads the segment of its letter, and the strand starts at a place of the target of the
owner or at an end read by a start variable reading the segment of a letter of the same strand
(`carried_start_segRef`); the return of a circle reads the node of the reader of its cut (`passCarried_return`). So
when the letters of one strand have segments of one node and the labels of the nodes of the places of the target are
covered, every label read by a carried position of the owner is the label of a start of the owner or covered
(`carried_label_covered`). The starts of an owner are starts of its node (`mem_nodeMarksOfF_of_startMarks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The decorated letter of a one-letter node carries one label in both orientations.** -/
theorem label_decoWordAt_flip {P : DecoProgram} {a : ℕ} (h : P.len a = 1) (b b' : Bool) {t' : DecoLetter}
    (ht : (decoWordAt P a b)[0]? = some t') :
    ((decoWordAt P a b').getD 0 ((0, false), (0, 0), [])).2.1 = t'.2.1 := by
  obtain ⟨x, hx⟩ : ∃ x, P.word a = [x] := List.length_eq_one_iff.mp h
  cases b <;> cases b' <;> simp only [decoWordAt, hx, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq,
    List.getD_cons_zero] at ht ⊢ <;> subst ht <;> rfl

section Owners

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
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws letterCup tabOrig tabSteps in
/-- **Every label read by a carried position of a route owner is the label of a start of the owner, or the label of the
node of a place of its target** (Section 12): with the facts of `carried_start_segRef`, the letters of
one strand reading segments of one node, and the labels of the nodes of the places of the target satisfying `Cov`. A
start variable carries the label of its start; any other carried position reads the node of its strand, which is the
node of a place of the target or of a letter read by a start variable. -/
theorem carried_label_covered (Cov : ℕ × ℕ → Prop) {r : Recipe} (hnd : r.addresses.Nodup)
    (hR : OccInputsEmpty NT ws ra r) (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 [])
    (hsrc : r.segSrc segs ra = []) (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hdir : ∀ a ∈ r.addresses, ∀ i < (ws0.word a).length,
      ((segs (ra a)).getD i (0, false, false, 0)).2.2.1 = (Expr.labOf lab (a, i)).2.2)
    (hF1 : ∀ e, Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r e = none →
      e.1 ∈ Expr.positions ws0 r → rail (Expr.letterOf ws0 e.1) = false → Expr.OutEnd r e →
      Expr.OccOut ws0 listOne r e ∨ Expr.TransportOut ws0 transportLabel r e)
    (hArgT : ∀ e, Expr.TransportArg ws0 transportLabel r e →
      Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e)
    (hArgE : ∀ e, Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e →
      Expr.TransportArg ws0 transportLabel r e)
    (hOS : Expr.OutStarts ws0 listOne (letterSrcAt transportLabel coreOf) lab r)
    (hsrc0 : Expr.srcEnds ws0 r = [])
    (hTO : r.TablesOnce ws0 listOne (letterSrcAt transportLabel coreOf))
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r) (hTy : r.Typed ws0)
    (hlab : r.LabelTyped lab ws0 listOne (letterSrcAt transportLabel coreOf))
    (hraild : ∀ a, rail (dualLetter a) = rail a)
    (hkey : ∀ x y, x ∈ Expr.positions ws0 r → Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r x y →
      (segRef segs ra x).1 = (segRef segs ra y).1)
    (hport : ∀ (K : ℕ) (x : ℕ × ℕ) (b' : Bool), (Expr.tgtPos ws0 r)[K]? = some (x, b') →
      ∀ (o : Bool) (t' : DecoLetter), (decoWordAt P (segRef segs ra x).1 o)[0]? = some t' → Cov t'.2.1)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : e ∈ passCarried NT ws ra cutsAt segs cw cv P r 0 0 [])
    {t' : DecoLetter} (ht : (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t') :
    (∃ s ∈ startMarks P (passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [])
        (recipeStartF NT ws ra cutsAt segs r 0), s.1 = t'.2.1) ∨ Cov t'.2.1 := by
  -- the segments of the letters are of one letter
  have hone : ∀ y ∈ Expr.positions ws0 r, P.len (segRef segs ra y).1 = 1 := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hy
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hya
    have hl : y.2 < (segs (ra y.1)).length := by rw [H.len _ ha]; exact hlt
    simp only [segRef, List.getD_eq_getElem _ _ hl]
    exact len_of_segWidth ws P hws (H.one _ ha _ (List.getElem_mem hl))
  -- the carried positions but the returns
  have core : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [], ∀ t' : DecoLetter,
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      (∃ s ∈ startMarks P (passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [])
        (recipeStartF NT ws ra cutsAt segs r 0), s.1 = t'.2.1) ∨ Cov t'.2.1 := by
    intro e he t' ht
    cases hs : recipeStartF NT ws ra cutsAt segs r 0 e.2.2
    · obtain ⟨y, hy, href, hcase⟩ := carried_start_segRef NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps tabV rail TableOK ws0 transportLabel coreOf chartL hws listOne lab hnd hR hW hA hsrc H hNT hIn hLL
        hdir hF1 hArgT hArgE hOS hsrc0 hTO hTC hTy hlab hraild he hs
      rw [href] at ht
      rcases hcase with ⟨K, x, b', hxb, hyx⟩ | ⟨e', he', hs', x, hyx, href'⟩
      · exact Or.inr (hport K x b' hxb _ t' (by rw [← hkey y x hy hyx]; exact ht))
      · refine Or.inl ⟨(carriedLabel P e', e'.2.2), (mem_startMarks P).mpr ⟨e', he', hs', rfl⟩, ?_⟩
        have h0 : (segRef segs ra x).2.1 = 0 := rfl
        simp only [carriedLabel, href', h0]
        rw [← hkey y x hy hyx]
        exact label_decoWordAt_flip (hone y hy) _ _ ht
    · refine Or.inl ⟨(carriedLabel P e, e.2.2), (mem_startMarks P).mpr ⟨e, he, hs, rfl⟩, ?_⟩
      simp only [carriedLabel, List.getD_eq_getElem?_getD, ht, Option.getD_some]
  -- a return reads the node of the reader of its cut
  rcases passCarried_return NT ws ra cutsAt segs cw cv P X carries r 0 0 [] hW e he with he' | ⟨e', he', h1, h2, h3, h4⟩
  · exact core e he' t' ht
  · rw [h3] at ht
    have hlen : (decoWordAt P e'.2.1.1 e'.2.1.2.2).length = 1 := by rw [length_decoWordAt, h1, h4]
    have ht'' : (decoWordAt P e'.2.1.1 e'.2.1.2.2)[e'.2.1.2.1]? =
        some ((decoWordAt P e'.2.1.1 e'.2.1.2.2).getD 0 ((0, false), (0, 0), [])) := by
      rw [h2, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem?_eq_getElem (by omega)
    have hl2 : ((decoWordAt P e'.2.1.1 e'.2.1.2.2).getD 0 ((0, false), (0, 0), [])).2.1 = t'.2.1 := by
      rw [h1]
      exact label_decoWordAt_flip h4 _ _ ht
    rw [← hl2]
    exact core e' he' _ ht''

end Owners

section Node

variable {K : Type} [Field K] [StarRing K] (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The starts of an owner recipe are starts of its node** (Lemma 14.34): the start marks of the carried positions of
the recipe at its start variables are among those of `nodeMarksOfF`. -/
theorem mem_nodeMarksOfF_of_startMarks (p : MacroState) (v : MacroVertex) (recipe : Recipe)
    (hrec : v.1 = .inr recipe) {s : (ℕ × ℕ) × ℕ}
    (hs : s ∈ startMarks (compressDeco progOf addrOf p)
      (passCarriedR NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p)
        (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
        (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v) (compressDeco progOf addrOf p) recipe 0 0 [])
      (recipeStartF NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) recipe 0)) :
    s ∈ (nodeMarksOfF NT T progOf addrOf raOf cutsAtOf segsAt memOf p v).1 := by
  simp only [nodeMarksOfF, hrec, ownerMarksF]
  exact List.mem_append_left _ hs

end Node

end SymPlGH.Record.Direct
