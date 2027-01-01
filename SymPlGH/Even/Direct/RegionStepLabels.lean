module

public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsMoves
public import SymPlGH.Even.Direct.DrawingCounts

/-!
# The labels through a step in region form: the kept part

Lemmas 14.23 and 14.34 (the strands run through the gates, the host passages,
the genuine cups and caps and the owners; every event of the record moves labelled letters). A writer step in region
form (`RegionStep`) replaces the nodes `R` of the drawing by `R'`, removes the internal ribbons `I`, adds fresh ribbons,
keeps the starts and appends events that write fresh ribbons only. Outside its region it keeps the drawing:

* a recipe's strands read only the words at its addresses (`Expr.conn_congr`), and the strands of a grouping junction
  join the mirror letters of its target (`Expr.conn_junctionRecipe`);
* a ribbon of both drawings keeps its word, its letter positions, its old letters and its labels
  (`RegionStep.kept_ribbon`, `RegionStep.both_ribbon`, `RegionStep.position_kept`, `RegionStep.portLabels_kept`);
* a node outside the region keeps the places at which it starts strands and its passages (`nodeStartsAt`,
  `RegionStep.nodeStartsAt_kept`, `RegionStep.passesAt_kept`).

So the labelled old letters of the new drawing come from the drawing when those on its new ribbons do
(`RegionStep.origins_in_drawing`), and the node starts of the new state continue those of the state when those at the new
nodes do (`RegionStep.newNodeStarts`). A step without events and without old letters at its new nodes and fresh
ribbons joins what it joined, and keeps the labelled letters and the node starts (`RegionStep.no_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The strands of a recipe -/

namespace Expr

variable {ws ws' : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- The number of letters of the source of a recipe reads only the words at its addresses. -/
theorem srcLen_congr : ∀ r : SymPlGH.Record.Direct.Expr, (∀ w ∈ r.addresses, ws.word w = ws'.word w) →
    r.srcLen ws = r.srcLen ws'
  | .coupon _ s _, h => by simp only [Expr.srcLen, h s (by simp [Expr.addresses])]
  | .identity w, h => by simp only [Expr.srcLen, h w (by simp [Expr.addresses])]
  | .cup _, _ => rfl
  | .cap w, h => by simp only [Expr.srcLen, h w (by simp [Expr.addresses])]
  | .comp f _, h => by
      simp only [Expr.srcLen]
      exact srcLen_congr f fun w hw => h w (List.mem_append_left _ hw)
  | .tensor f g, h => by
      simp only [Expr.srcLen]
      rw [srcLen_congr f fun w hw => h w (List.mem_append_left _ hw),
        srcLen_congr g fun w hw => h w (List.mem_append_right _ hw)]

/-- The number of letters of the target of a recipe reads only the words at its addresses. -/
theorem tgtLen_congr : ∀ r : SymPlGH.Record.Direct.Expr, (∀ w ∈ r.addresses, ws.word w = ws'.word w) →
    r.tgtLen ws = r.tgtLen ws'
  | .coupon _ _ t, h => by simp only [Expr.tgtLen, h t (by simp [Expr.addresses])]
  | .identity w, h => by simp only [Expr.tgtLen, h w (by simp [Expr.addresses])]
  | .cup w, h => by simp only [Expr.tgtLen, h w (by simp [Expr.addresses])]
  | .cap _, _ => rfl
  | .comp _ g, h => by
      simp only [Expr.tgtLen]
      exact tgtLen_congr g fun w hw => h w (List.mem_append_right _ hw)
  | .tensor f g, h => by
      simp only [Expr.tgtLen]
      rw [tgtLen_congr f fun w hw => h w (List.mem_append_left _ hw),
        tgtLen_congr g fun w hw => h w (List.mem_append_right _ hw)]

/-- **The strands of a recipe read only the words at its addresses.** -/
theorem conn_congr : ∀ r : SymPlGH.Record.Direct.Expr, (∀ w ∈ r.addresses, ws.word w = ws'.word w) →
    ∀ a b, (r.Conn ws listOne tsrc a b ↔ r.Conn ws' listOne tsrc a b)
  | .coupon _ s t, h, _, _ => by
      simp only [Expr.Conn, h s (by simp [Expr.addresses]), h t (by simp [Expr.addresses])]
  | .identity w, h, _, _ => by simp only [Expr.Conn, h w (by simp [Expr.addresses])]
  | .cup w, h, _, _ => by simp only [Expr.Conn, h w (by simp [Expr.addresses])]
  | .cap w, h, _, _ => by simp only [Expr.Conn, h w (by simp [Expr.addresses])]
  | .comp f g, h, _, _ => by
      have hf := conn_congr f fun w hw => h w (List.mem_append_left _ hw)
      have hg := conn_congr g fun w hw => h w (List.mem_append_right _ hw)
      simp only [Expr.Conn, hf, hg]
  | .tensor f g, h, _, _ => by
      have hf := conn_congr f fun w hw => h w (List.mem_append_left _ hw)
      have hg := conn_congr g fun w hw => h w (List.mem_append_right _ hw)
      simp only [Expr.Conn, hf, hg, srcLen_congr f fun w hw => h w (List.mem_append_left _ hw),
        tgtLen_congr f fun w hw => h w (List.mem_append_left _ hw)]

/-- A place of the first arm of a composite is not on the target of the second arm. -/
private theorem compFirst_fst (c : Bool × ℕ) : (compFirst c).1 ≠ 2 := by
  unfold compFirst
  split <;> omega

/-- **The strands of a grouping junction** (Lemma 14.23): its recipe, the genuine cup of the concatenated word after the
empty word, joins two letters of its target, the word followed by its genuine dual, exactly when they are one letter or
mirror letters. -/
theorem conn_junctionRecipe (e₀ w i j : ℕ) :
    (junctionRecipe e₀ w).Conn ws listOne tsrc (true, i) (true, j) ↔ i = j ∨ i + j + 1 = 2 * (ws.word w).length := by
  unfold junctionRecipe
  rw [Expr.Conn]
  constructor
  · intro hc
    generalize ha : compOuter (true, i) = a at hc
    generalize hb : compOuter (true, j) = b at hc
    have key : (a.1 = 2 ↔ b.1 = 2) ∧ (a.1 = 2 → a.2 = b.2 ∨ a.2 + b.2 + 1 = 2 * (ws.word w).length) := by
      clear ha hb
      induction hc with
      | rel x y hr =>
          rcases hr with ⟨c, d, -, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩
          · exact ⟨iff_of_false (compFirst_fst c) (compFirst_fst d), fun h => absurd h (compFirst_fst c)⟩
          · obtain ⟨hc, hd, hm⟩ : c.1 = true ∧ d.1 = true ∧ c.2 + d.2 + 1 = 2 * (ws.word w).length := hcd
            have e₁ : compSecond c = (2, c.2) := by simp [compSecond, hc]
            have e₂ : compSecond d = (2, d.2) := by simp [compSecond, hd]
            rw [e₁, e₂]
            exact ⟨Iff.rfl, fun _ => Or.inr hm⟩
      | refl x => exact ⟨Iff.rfl, fun _ => Or.inl rfl⟩
      | symm x y _ ih =>
          refine ⟨ih.1.symm, fun hy => ?_⟩
          rcases ih.2 (ih.1.mpr hy) with e | e
          · exact Or.inl e.symm
          · exact Or.inr (by omega)
      | trans x y z _ _ ih₁ ih₂ =>
          refine ⟨ih₁.1.trans ih₂.1, fun hx => ?_⟩
          have hy := ih₁.1.mp hx
          rcases ih₁.2 hx with e₁ | e₁ <;> rcases ih₂.2 hy with e₂ | e₂
          · exact Or.inl (e₁.trans e₂)
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
    rw [← ha, ← hb] at key
    exact key.2 rfl
  · rintro (rfl | hm)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(true, i), (true, j), ⟨rfl, rfl, hm⟩, rfl, rfl⟩)

end Expr

/-! ## The places of a port and the starts of a node -/

/-- The places of a port are letter positions of its ribbon. -/
theorem mem_portPlaces {p : MacroState} {q : ℕ × Bool} {x : ℕ × ℕ} (hx : x ∈ portPlaces p q) :
    x.1 = q.1 ∧ x.2 < (macroWord p.1 q.1).length := by
  unfold portPlaces at hx
  split at hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact ⟨rfl, List.mem_range.mp hj⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, List.mem_range.mp hj⟩

/-- The places of a port read only the word of its ribbon. -/
theorem portPlaces_congr {p p' : MacroState} {q : ℕ × Bool} (h : macroWord p'.1 q.1 = macroWord p.1 q.1) :
    portPlaces p' q = portPlaces p q := by
  unfold portPlaces
  rw [h]

section Starts

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

open Classical in
/-- **The places at which one node starts strands**, the summand of `nodeStartPlaces`: the leaving letters of a
coupon node that is no strip and no host passage, and the leaving letters of an owner whose strand meets no other port
of its recipe. -/
def nodeStartsAt (p : MacroState) (v : MacroVertex) : List (ℕ × ℕ) :=
  match v.1 with
    | .inl l =>
        if l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true then [] else
          v.2.flatMap fun q => ((portPlaces p q).zip (portLabels p q)).filterMap fun z =>
            if z.2.2.2 then some z.1 else none
    | .inr recipe =>
        ((List.range (v.2.flatMap (portPlaces p)).length).filter fun j =>
          ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true ∧
            ∀ j' < (v.2.flatMap (portPlaces p)).length, j' ≠ j →
              ¬ recipe.Conn p.1.1 listOne tsrc (true, j) (true, j')).filterMap fun j =>
          (v.2.flatMap (portPlaces p))[j]?

/-- The node start places are the start places of the nodes. -/
theorem nodeStartPlaces_eq (p : MacroState) :
    nodeStartPlaces T listOne tsrc p = p.1.2.2.flatMap (nodeStartsAt T listOne tsrc p) := rfl

/-- The starts of a node are places of its ports. -/
theorem mem_nodeStartsAt {p : MacroState} {v : MacroVertex} {x : ℕ × ℕ} (hx : x ∈ nodeStartsAt T listOne tsrc p v) :
    ∃ q ∈ v.2, x ∈ portPlaces p q := by
  obtain ⟨v₁, ports⟩ := v
  cases v₁ with
  | inl l =>
      simp only [nodeStartsAt] at hx
      split_ifs at hx
      · exact absurd hx List.not_mem_nil
      · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨⟨z₁, z₂⟩, hz, hzx⟩ := List.mem_filterMap.mp hx
        split_ifs at hzx
        · obtain rfl := Option.some.inj hzx
          exact ⟨q, hq, (List.of_mem_zip hz).1⟩
  | inr recipe =>
      simp only [nodeStartsAt] at hx
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hx
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hj)
      exact ⟨q, hq, hxq⟩

/-- **The starts of a node read only the words and the labels of its ports and the words of its recipe.** -/
theorem nodeStartsAt_congr {p p' : MacroState} :
    ∀ {v : MacroVertex}, (∀ q ∈ v.2, macroWord p'.1 q.1 = macroWord p.1 q.1) →
      (∀ q ∈ v.2, portLabels p' q = portLabels p q) →
      (∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, p'.1.1.word w = p.1.1.word w) →
      nodeStartsAt T listOne tsrc p' v = nodeStartsAt T listOne tsrc p v
  | (.inl _, ports), hw, hl, _ => by
      simp only [nodeStartsAt]
      split_ifs
      · rfl
      · exact List.flatMap_congr fun q hq => by rw [portPlaces_congr (hw q hq), hl q hq]
  | (.inr recipe, ports), hw, hl, hr => by
      have e₁ : ports.flatMap (portPlaces p') = ports.flatMap (portPlaces p) :=
        List.flatMap_congr fun q hq => portPlaces_congr (hw q hq)
      have e₂ : ports.flatMap (portLabels p') = ports.flatMap (portLabels p) := List.flatMap_congr hl
      have hc := Expr.conn_congr (listOne := listOne) (tsrc := tsrc) recipe (hr recipe rfl)
      simp only [nodeStartsAt, e₁, e₂, hc]
      congr 1
      exact List.filter_congr fun j _ => decide_eq_decide.mpr (by simp only [e₁, e₂, hc])

/-- **The passages through a node read only the words and the places of its ports and the words of its recipe.** -/
theorem passesAt_congr {p p' : MacroState} {v : MacroVertex} (hw : ∀ q ∈ v.2, macroWord p'.1 q.1 = macroWord p.1 q.1)
    (hr : ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, p'.1.1.word w = p.1.1.word w) (x y : ℕ × ℕ) :
    PassesAt T listOne tsrc p' v x y ↔ PassesAt T listOne tsrc p v x y := by
  have e₁ : v.2.flatMap (portPlaces p') = v.2.flatMap (portPlaces p) :=
    List.flatMap_congr fun q hq => portPlaces_congr (hw q hq)
  have hY : ∀ yIn yOut k, ((∃ s legIn legOut, v = stripNode (T.strip s) legIn yIn yOut legOut) ∨
      ∃ g : HostPassage, g.yIn = yIn ∧ g.yOut = yOut ∧ v = hostPassNode T.hostPass g) →
      (k < (macroWord p'.1 yIn).length ↔ k < (macroWord p.1 yIn).length) := by
    intro yIn yOut k hv
    have hq : (yIn, false) ∈ v.2 := by
      rcases hv with ⟨s, legIn, legOut, rfl⟩ | ⟨g, rfl, -, rfl⟩
      · simp [stripNode]
      · simp [hostPassNode]
    rw [hw _ hq]
  unfold PassesAt
  constructor
  · rintro (⟨recipe, hrec, j, j', hx, hy, hc⟩ | ⟨yIn, yOut, k, hv, rfl, rfl, hk⟩)
    · exact Or.inl ⟨recipe, hrec, j, j', e₁ ▸ hx, e₁ ▸ hy,
        (Expr.conn_congr recipe (hr recipe hrec) _ _).mp hc⟩
    · exact Or.inr ⟨yIn, yOut, k, hv, rfl, rfl, (hY yIn yOut k hv).mp hk⟩
  · rintro (⟨recipe, hrec, j, j', hx, hy, hc⟩ | ⟨yIn, yOut, k, hv, rfl, rfl, hk⟩)
    · exact Or.inl ⟨recipe, hrec, j, j', e₁ ▸ hx, e₁ ▸ hy,
        (Expr.conn_congr recipe (hr recipe hrec) _ _).mpr hc⟩
    · exact Or.inr ⟨yIn, yOut, k, hv, rfl, rfl, (hY yIn yOut k hv).mpr hk⟩

end Starts

/-! ## A step in region form -/

/-- **A step in region form** (Lemma 14.23; the region facts of a writer step): the new state writes the drawing
with the nodes `R` of the drawing, its word program extended by `more`, replaced by `R'`, its internal ribbons `I`
removed and the ribbons `fresh` added, each with a name new to the drawing or an internal ribbon written again at its
address that no event writes; it keeps the starts and appends the events `E`, which write every letter once, write
fresh ribbons only and read the internal ribbons, the ribbons at the region or names outside the drawing. The nodes
outside `R` have no port on `I`, every port of `R` on a kept ribbon is a port of `R'`, and both drawings and the record
are well formed. -/
structure RegionStep (s s' : MacroState) (E : List WiringEvent) (more : WordProgram) (R R' : List MacroVertex)
    (I : List ℕ) (fresh : List (ℕ × ℕ)) : Prop where
  drawing : s'.1 = (s.1.extendWords more).replaceRegion R R' I fresh
  strands : s'.strands = s.strands
  wiring : s'.wiring = s.wiring ++ E
  record : WiringWellFormed (s.wiring ++ E)
  once : WritesOnce E
  wf : s.1.WellFormed
  wf' : s'.1.WellFormed
  nodes : ∀ v ∈ R, v ∈ s.1.2.2
  outside : ∀ v ∈ s.1.2.2, v ∉ R → ∀ q ∈ v.2, q.1 ∉ I
  outputs : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ∈ s'.1.ribbonNames → iv.1 ∈ fresh.map Prod.fst
  inputs : ∀ ev ∈ E, ∀ iv ∈ ev.inputs, iv.1 ∈ I ∨ (∃ v ∈ R, ∃ q ∈ v.2, q.1 = iv.1) ∨ iv.1 ∉ s.1.ribbonNames
  ports : ∀ v ∈ R, ∀ q ∈ v.2, q.1 ∉ I → ∃ v' ∈ R', q ∈ v'.2
  new : ∀ r ∈ fresh, r.1 ∉ s.1.ribbonNames ∨ (s.1.address r.1 = r.2 ∧ ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ r.1)

namespace RegionStep

variable {s s' : MacroState} {E : List WiringEvent} {more : WordProgram} {R R' : List MacroVertex} {I : List ℕ}
  {fresh : List (ℕ × ℕ)}

/-- The nodes of the new drawing: the nodes of the drawing outside the region, and the new ones. -/
theorem nodes_eq (h : RegionStep s s' E more R R' I fresh) : s'.1.2.2 = eraseAll s.1.2.2 R ++ R' := by
  rw [h.drawing]
  rfl

/-- **A ribbon the step does not create is kept**: a ribbon of the drawing outside `I`, with its word, that no event
writes. -/
theorem kept_ribbon (h : RegionStep s s' E more R R' I fresh) {e : ℕ} (he : e ∈ s'.1.ribbonNames)
    (hf : e ∉ fresh.map Prod.fst) :
    e ∈ s.1.ribbonNames ∧ e ∉ I ∧ macroWord s'.1 e = macroWord s.1 e ∧ ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e := by
  have he' : e ∈ ((s.1.2.1.filter fun r => decide (r.1 ∉ I)) ++ fresh).map Prod.fst := by
    have := he
    rw [h.drawing] at this
    exact this
  rw [List.map_append, List.mem_append] at he'
  rcases he' with h₁ | h₁
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨hr₁, hr₂⟩ := List.mem_filter.mp hr
    have notI : r.1 ∉ I := by simpa using hr₂
    have inS : r.1 ∈ s.1.ribbonNames := List.mem_map.mpr ⟨r, hr₁, rfl⟩
    refine ⟨inS, notI, ?_, fun ev hev iv hiv e' => hf ?_⟩
    · rw [h.drawing, macroWord_replaceRegion _ _ _ _ _ _ notI hf, macroWord_extendWords _ h.wf more _ inS]
    · rw [← e']
      exact h.outputs ev hev iv hiv (by rw [e']; exact he)
  · exact absurd h₁ hf

/-- **A ribbon of both drawings keeps its word and no event writes it**: a kept ribbon, or an internal ribbon written
again at its address. -/
theorem both_ribbon (h : RegionStep s s' E more R R' I fresh) {e : ℕ} (he : e ∈ s'.1.ribbonNames)
    (hs : e ∈ s.1.ribbonNames) : macroWord s'.1 e = macroWord s.1 e ∧ ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e := by
  by_cases hf : e ∈ fresh.map Prod.fst
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    rcases h.new r hr with hn | ⟨ha, hE⟩
    · exact absurd hs hn
    refine ⟨?_, hE⟩
    have names : s'.1.ribbonNames =
        ((s.1.2.1.filter fun r => decide (r.1 ∉ I)).map Prod.fst) ++ fresh.map Prod.fst := by
      rw [h.drawing]
      simp [Macro.replaceRegion, Macro.extendWords, Macro.ribbonNames]
    have nd := h.wf'.names
    rw [names] at nd
    -- the internal ribbon is read again at its address only
    have hI : r.1 ∈ I := by
      by_contra hI
      obtain ⟨r', hr', e'⟩ := List.mem_map.mp hs
      exact (List.nodup_append.mp nd).2.2 r.1
        (List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr', by simpa [e'] using hI⟩, e'⟩) r.1 hf rfl
    have lk : (((s.1.2.1.filter fun r => decide (r.1 ∉ I)) ++ fresh).lookup r.1) = some r.2 := by
      rw [lookup_append_of_none _ _ _ (lookup_eq_none_of_not_mem _ _ fun hm => by
        obtain ⟨r', hr', e'⟩ := List.mem_map.mp hm
        have := (List.mem_filter.mp hr').2
        simp only [decide_eq_true_eq] at this
        exact this (e' ▸ hI))]
      exact lookup_of_mem_nodup _ (List.nodup_append.mp nd).2.1 r.1 r.2 hr
    have hlk : s'.1.address r.1 = r.2 := by
      unfold Macro.address
      rw [h.drawing]
      show ((((s.1.2.1.filter fun r => decide (r.1 ∉ I)) ++ fresh).lookup r.1).getD 0) = r.2
      rw [lk]
      rfl
    rw [macroWord_eq_address, hlk, ← ha, h.drawing]
    exact WordProgram.word_append _ _ (s.1.address_lt h.wf r.1 hs)
  · obtain ⟨-, -, hw, hE⟩ := h.kept_ribbon he hf
    exact ⟨hw, hE⟩

/-- **A letter of a ribbon of both drawings is old in one exactly when it is old in the other.** -/
theorem oldPlace_both {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (h : RegionStep s s' E more R R' I fresh)
    {e : ℕ} (he : e ∈ s'.1.ribbonNames) (hs : e ∈ s.1.ribbonNames) (j : ℕ) :
    OldPlace T s' (e, j) ↔ OldPlace T s (e, j) := by
  unfold OldPlace
  rw [show (e, j).1 = e from rfl, (h.both_ribbon he hs).1]

/-- The ribbons of the new drawing: the ribbons of the drawing and the fresh ones. -/
theorem names_sub (h : RegionStep s s' E more R R' I fresh) {e : ℕ} (he : e ∈ s'.1.ribbonNames) :
    e ∈ s.1.ribbonNames ∨ e ∈ fresh.map Prod.fst := by
  by_cases hf : e ∈ fresh.map Prod.fst
  · exact Or.inr hf
  · exact Or.inl (h.kept_ribbon he hf).1

/-- **A ribbon no event writes keeps its labels.** -/
theorem positionLabel_kept (h : RegionStep s s' E more R R' I fresh) {e : ℕ}
    (hE : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e) (j : ℕ) : positionLabel s' (e, j) = positionLabel s (e, j) := by
  show ((replayRecord (startsLabelled s'.strands) s'.wiring e)[j]?).map Prod.snd =
    ((replayRecord (startsLabelled s.strands) s.wiring e)[j]?).map Prod.snd
  rw [h.strands, h.wiring, replayRecord_append, replayRecord_off_outputs e _ E hE]

/-- **The ports of a ribbon no event writes keep their labels.** -/
theorem portLabels_kept (h : RegionStep s s' E more R R' I fresh) {q : ℕ × Bool}
    (hE : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ q.1) : portLabels s' q = portLabels s q :=
  (portLabels_congr (p := s.afterMove s'.1 E) h.strands h.wiring q).trans (port_labels_kept s s'.1 E q hE)

/-- **A letter of a ribbon of both drawings keeps its position, its old letter and its label.** -/
theorem position_kept {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (h : RegionStep s s' E more R R' I fresh)
    {x : ℕ × ℕ} (hx : x ∈ drawingPositions s'.1) (hs : x.1 ∈ s.1.ribbonNames) :
    x ∈ drawingPositions s.1 ∧ (OldPlace T s' x ↔ OldPlace T s x) ∧ positionLabel s' x = positionLabel s x ∧
      ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ x.1 := by
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hw, hE⟩ := h.both_ribbon he hs
  refine ⟨mem_drawingPositions hs (by rw [← hw]; exact List.mem_range.mp hjr), ?_, h.positionLabel_kept hE j, hE⟩
  unfold OldPlace
  rw [hw]

/-- **A node of both drawings reads kept ribbons with their words and labels, and the words of its recipe.** -/
theorem kept_node (h : RegionStep s s' E more R R' I fresh) {v : MacroVertex} (hv : v ∈ s.1.2.2)
    (hv' : v ∈ s'.1.2.2) :
    (∀ q ∈ v.2, macroWord s'.1 q.1 = macroWord s.1 q.1 ∧ portLabels s' q = portLabels s q) ∧
      ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, s'.1.1.word w = s.1.1.word w := by
  refine ⟨fun q hq => ?_, fun recipe hrec w hw => ?_⟩
  · have inS : q.1 ∈ s.1.ribbonNames := h.wf.ports v hv q hq
    have inS' : q.1 ∈ s'.1.ribbonNames := h.wf'.ports v hv' q hq
    obtain ⟨hw, hE⟩ := h.both_ribbon inS' inS
    exact ⟨hw, h.portLabels_kept hE⟩
  · have hlt := Expr.addresses_lt recipe (h.wf.recipes v hv recipe hrec) w hw
    rw [h.drawing]
    exact WordProgram.word_append _ _ hlt

/-- **A node outside the region keeps the places at which it starts strands.** -/
theorem nodeStartsAt_kept {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (h : RegionStep s s' E more R R' I fresh) {v : MacroVertex} (hv : v ∈ s.1.2.2)
    (hv' : v ∈ s'.1.2.2) : nodeStartsAt T listOne tsrc s' v = nodeStartsAt T listOne tsrc s v :=
  nodeStartsAt_congr T listOne tsrc (fun q hq => ((h.kept_node hv hv').1 q hq).1)
    (fun q hq => ((h.kept_node hv hv').1 q hq).2) (h.kept_node hv hv').2

/-- **A node outside the region keeps its passages.** -/
theorem passesAt_kept {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (h : RegionStep s s' E more R R' I fresh) {v : MacroVertex} (hv : v ∈ s.1.2.2)
    (hv' : v ∈ s'.1.2.2) (x y : ℕ × ℕ) : PassesAt T listOne tsrc s' v x y ↔ PassesAt T listOne tsrc s v x y :=
  passesAt_congr T listOne tsrc (fun q hq => ((h.kept_node hv hv').1 q hq).1) (h.kept_node hv hv').2 x y

/-- **The labelled old letters of the new drawing come from the drawing, with their labels**, when those on its new
ribbons do: a letter of a ribbon of both drawings is its own origin, with its label. -/
theorem origins_in_drawing {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (h : RegionStep s s' E more R R' I fresh)
    (freshPart : ∀ x ∈ drawingPositions s'.1, x.1 ∉ s.1.ribbonNames → OldPlace T s' x →
      positionLabel s' x ≠ none → ∃ z, MoveOrigin E x z ∧ z ∈ drawingPositions s.1 ∧ OldPlace T s z ∧
        positionLabel s' x = positionLabel s z) :
    OriginsInDrawing T s s' E := by
  intro x hx old lab
  by_cases hs : x.1 ∈ s.1.ribbonNames
  · obtain ⟨hxs, hold, hlab, hE⟩ := h.position_kept T hx hs
    exact ⟨x, Or.inl ⟨hE, rfl⟩, hxs, hold.mp old, hlab⟩
  · exact freshPart x hx hs old lab

open Classical in
/-- **The node starts of the new state continue those of the state** when those at the new nodes do: a node start at a
node of both drawings continues itself; a node start at a node of `R'` new to the drawing continues by `g` a node start
of the state at no node of both drawings, with its label, distinct ones distinct ones, or carries a label of no other
node start. -/
theorem newNodeStarts {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (h : RegionStep s s' E more R R' I fresh) (g : ℕ × ℕ → Option (ℕ × ℕ))
    (gSome : ∀ v ∈ R', v ∉ s.1.2.2 → ∀ x ∈ nodeStartsAt T listOne tsrc s' v, OldPlace T s' x → ∀ y, g x = some y →
      y ∈ oldStarts T listOne tsrc s ∧ positionLabel s' x = positionLabel s y ∧
        ∀ u ∈ s'.1.2.2, u ∈ s.1.2.2 → y ∉ nodeStartsAt T listOne tsrc s u)
    (gInj : ∀ v ∈ R', v ∉ s.1.2.2 → ∀ x ∈ nodeStartsAt T listOne tsrc s' v, ∀ v' ∈ R', v' ∉ s.1.2.2 →
      ∀ x' ∈ nodeStartsAt T listOne tsrc s' v', OldPlace T s' x → OldPlace T s' x' → ∀ y, g x = some y →
        g x' = some y → x = x')
    (gNone : ∀ v ∈ R', v ∉ s.1.2.2 → ∀ x ∈ nodeStartsAt T listOne tsrc s' v, OldPlace T s' x → g x = none →
      ∀ x' ∈ oldStarts T listOne tsrc s', x' ≠ x → positionLabel s' x' ≠ positionLabel s' x) :
    NewNodeStarts T listOne tsrc s s' := by
  -- a start of the new state is at a node of both drawings or at a new node
  have cases : ∀ x ∈ oldStarts T listOne tsrc s',
      ((∃ u ∈ s'.1.2.2, u ∈ s.1.2.2 ∧ x ∈ nodeStartsAt T listOne tsrc s' u) ∨
        ∃ v ∈ R', v ∉ s.1.2.2 ∧ x ∈ nodeStartsAt T listOne tsrc s' v) ∧ OldPlace T s' x := by
    intro x hx
    obtain ⟨hx, old⟩ := List.mem_filter.mp hx
    refine ⟨?_, by simpa using old⟩
    rw [nodeStartPlaces_eq] at hx
    obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx
    by_cases hus : u ∈ s.1.2.2
    · exact Or.inl ⟨u, hu, hus, hxu⟩
    · have hu' := hu
      rw [h.nodes_eq, List.mem_append] at hu'
      rcases hu' with hu' | hu'
      · exact absurd ((eraseAll_sublist' _ _).subset hu') hus
      · exact Or.inr ⟨u, hu', hus, hxu⟩
  -- a start at a node of both drawings is a start of the state, with its label
  have kept : ∀ x, OldPlace T s' x → ∀ u ∈ s'.1.2.2, u ∈ s.1.2.2 → x ∈ nodeStartsAt T listOne tsrc s' u →
      x ∈ oldStarts T listOne tsrc s ∧ positionLabel s' x = positionLabel s x ∧
        x ∈ nodeStartsAt T listOne tsrc s u := by
    intro x old u hu' hu hx
    rw [h.nodeStartsAt_kept T listOne tsrc hu hu'] at hx
    obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hx
    obtain ⟨e₁, -⟩ := mem_portPlaces hxq
    have hq' : q.1 ∈ s'.1.ribbonNames := h.wf'.ports u hu' q hq
    have hqs : q.1 ∈ s.1.ribbonNames := h.wf.ports u hu q hq
    have hxs : x.1 ∈ s.1.ribbonNames := by rw [e₁]; exact hqs
    have hxD : x ∈ drawingPositions s'.1 := by
      obtain ⟨hw, -⟩ := h.both_ribbon hq' hqs
      obtain ⟨-, hlt⟩ := mem_portPlaces hxq
      have hmem := mem_drawingPositions hq' (j := x.2) (by rw [hw]; exact hlt)
      rw [← e₁] at hmem
      exact hmem
    obtain ⟨-, hold, hlab, -⟩ := h.position_kept T hxD hxs
    refine ⟨List.mem_filter.mpr ⟨?_, by simpa using hold.mp old⟩, hlab, hx⟩
    rw [nodeStartPlaces_eq]
    exact List.mem_flatMap.mpr ⟨u, hu, hx⟩
  let f : ℕ × ℕ → Option (ℕ × ℕ) := fun x =>
    if ∃ u ∈ s'.1.2.2, u ∈ s.1.2.2 ∧ x ∈ nodeStartsAt T listOne tsrc s' u then some x else g x
  refine ⟨f, fun x hx y hy => ?_, fun x hx x' hx' y hy hy' => ?_, fun x hx hnone => ?_⟩
  · obtain ⟨cx, old⟩ := cases x hx
    by_cases hk : ∃ u ∈ s'.1.2.2, u ∈ s.1.2.2 ∧ x ∈ nodeStartsAt T listOne tsrc s' u
    · have hf : f x = some x := by simp only [f, hk, ↓reduceIte]
      rw [hf] at hy
      cases hy
      obtain ⟨u, hu', hu, hxu⟩ := hk
      obtain ⟨h₁, h₂, -⟩ := kept x old u hu' hu hxu
      exact ⟨h₁, h₂⟩
    · have hf : f x = g x := by simp only [f, hk, ↓reduceIte]
      rw [hf] at hy
      obtain ⟨v, hv, hvs, hxv⟩ := cx.resolve_left hk
      obtain ⟨h₁, h₂, -⟩ := gSome v hv hvs x hxv old y hy
      exact ⟨h₁, h₂⟩
  · -- distinct starts continue distinct ones
    obtain ⟨cx, oldx⟩ := cases x hx
    obtain ⟨cx', oldx'⟩ := cases x' hx'
    by_cases hk : ∃ u ∈ s'.1.2.2, u ∈ s.1.2.2 ∧ x ∈ nodeStartsAt T listOne tsrc s' u <;>
      by_cases hk' : ∃ u ∈ s'.1.2.2, u ∈ s.1.2.2 ∧ x' ∈ nodeStartsAt T listOne tsrc s' u
    · have e : f x = some x := by simp only [f, hk, ↓reduceIte]
      have e' : f x' = some x' := by simp only [f, hk', ↓reduceIte]
      rw [e] at hy
      rw [e'] at hy'
      cases hy
      cases hy'
      rfl
    · exfalso
      have e : f x = some x := by simp only [f, hk, ↓reduceIte]
      have e' : f x' = g x' := by simp only [f, hk', ↓reduceIte]
      rw [e] at hy
      rw [e'] at hy'
      cases hy
      obtain ⟨v', hv', hvs', hxv'⟩ := cx'.resolve_left hk'
      obtain ⟨u, hu', hu, hxu⟩ := hk
      exact (gSome v' hv' hvs' x' hxv' oldx' x hy').2.2 u hu' hu (kept x oldx u hu' hu hxu).2.2
    · exfalso
      have e : f x = g x := by simp only [f, hk, ↓reduceIte]
      have e' : f x' = some x' := by simp only [f, hk', ↓reduceIte]
      rw [e] at hy
      rw [e'] at hy'
      cases hy'
      obtain ⟨v, hv, hvs, hxv⟩ := cx.resolve_left hk
      obtain ⟨u, hu', hu, hxu⟩ := hk'
      exact (gSome v hv hvs x hxv oldx x' hy).2.2 u hu' hu (kept x' oldx' u hu' hu hxu).2.2
    · have e : f x = g x := by simp only [f, hk, ↓reduceIte]
      have e' : f x' = g x' := by simp only [f, hk', ↓reduceIte]
      rw [e] at hy
      rw [e'] at hy'
      obtain ⟨v, hv, hvs, hxv⟩ := cx.resolve_left hk
      obtain ⟨v', hv', hvs', hxv'⟩ := cx'.resolve_left hk'
      exact gInj v hv hvs x hxv v' hv' hvs' x' hxv' oldx oldx' y hy hy'
  · -- a start continuing none carries a label of no other start
    obtain ⟨cx, oldx⟩ := cases x hx
    by_cases hk : ∃ u ∈ s'.1.2.2, u ∈ s.1.2.2 ∧ x ∈ nodeStartsAt T listOne tsrc s' u
    · have e : f x = some x := by simp only [f, hk, ↓reduceIte]
      rw [e] at hnone
      cases hnone
    · have e : f x = g x := by simp only [f, hk, ↓reduceIte]
      rw [e] at hnone
      obtain ⟨v, hv, hvs, hxv⟩ := cx.resolve_left hk
      exact gNone v hv hvs x hxv oldx hnone

/-- **A step without events and without old letters at its new nodes and fresh ribbons** joins what it joined, keeps
the labelled old letters and keeps the node starts. -/
theorem no_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (h : RegionStep s s' [] more R R' I fresh)
    (portsNoOld : ∀ v ∈ R', ∀ q ∈ v.2, ∀ a ∈ macroWord s'.1 q.1, a.1 ∉ T.oldLetters)
    (freshNoOld : ∀ e ∈ fresh.map Prod.fst, ∀ a ∈ macroWord s'.1 e, a.1 ∉ T.oldLetters) :
    LocalJoins T listOne tsrc s s' [] R R' fresh ∧ OriginsInDrawing T s s' [] ∧ NewNodeStarts T listOne tsrc s s' := by
  have notOld : ∀ x, OldPlace T s' x → x.1 ∉ fresh.map Prod.fst ∧ ∀ v ∈ R', ∀ q ∈ v.2, q.1 ≠ x.1 := by
    intro x ⟨a, ha, hold⟩
    have hmem : a ∈ macroWord s'.1 x.1 := List.mem_of_getElem? ha
    exact ⟨fun hf => freshNoOld x.1 hf a hmem hold,
      fun v hv q hq e => portsNoOld v hv q hq a (e ▸ hmem) hold⟩
  refine ⟨fun x y hx _ _ _ _ _ _ => ?_, h.origins_in_drawing T fun x hx hs old _ => ?_,
    h.newNodeStarts T listOne tsrc (fun _ => none) (fun _ _ _ _ _ _ _ hy => by simp at hy)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hy _ => by simp at hy) fun v hv _ x hx old _ => ?_⟩
  · exfalso
    obtain ⟨-, old, hreg⟩ := hx
    rcases hreg with hf | ⟨v, hv, q, hq, e⟩
    · exact (notOld x old).1 hf
    · exact (notOld x old).2 v hv q hq e
  · exfalso
    obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
    exact (notOld (e, j) old).1 ((h.names_sub he).resolve_left hs)
  · exfalso
    obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hx
    exact (notOld x old).2 v hv q hq (mem_portPlaces hxq).1.symm

end RegionStep

end SymPlGH.Record.Direct
