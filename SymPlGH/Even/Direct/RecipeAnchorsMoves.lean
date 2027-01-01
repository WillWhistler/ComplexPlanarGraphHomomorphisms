module

public import SymPlGH.Even.Direct.RecipeAnchorsShape
public import SymPlGH.Even.Direct.RetireState
public import SymPlGH.Even.Direct.White.WhitePetalUnglue
public import SymPlGH.Even.Direct.IslandDecWords
public import SymPlGH.Even.Direct.GatherFuseCaps
public import SymPlGH.Even.Direct.CircleCutsWriters
public import SymPlGH.Even.Direct.CapsOutFuse
public import SymPlGH.Even.Direct.ShapeIslandCores
public import SymPlGH.Even.Direct.PortsInFuse

/-!
# The shapes of the owners along the moves of the route

Lemmas 14.20, 14.22 and 14.23.

The shapes of the owners of a state (`RouteOwnerShapes`) pass along a move that appends words to the program and keeps
the old owners, when every new owner has a shape, is anchored, has its occurrences on the empty word, its decoders on
targets with legs, pure caps and its caps outside the island cores off the rails (`RouteOwnerShapes.of_owners`); in
particular along a step in region form (`RouteOwnerShapes.replaceRegion`), a renaming of ribbons
(`RouteOwnerShapes.rename`) and old steps, whose owners are old owners renamed and grouping junctions
(`RouteOwnerShapes.of_oldSteps`). The new owners of the route are such:

* a completed owner of the entrance (`ownerShapes_completedOwner`), its cap on its vacuum word, off the rails;
* the owner of a retired island (`ownerShapes_island`): its decoders are those of its grafts, whose targets the
  retirement writes as the input word followed by the one letter of the strand (`islandProgramE_decWord_cat`), so the
  retirement of a root tree keeps the shapes (`RouteOwnerShapes.retireState`); its only caps close the dual strand, a
  word of one letter (`TreeAddrs.capAddrs_islandJE`), inside its island core (`capsOut_islandJE`);
* a junction (`ownerShapes_junction`);
* an owner with a factor unglued through a current cup (`ownerShapes_unglueLast`, `ownerShapes_unglueFirst`), its new
  cap on the dual of the word of the factor, off the rails, so the ungluing writers keep the shapes
  (`RouteOwnerShapes.unglueWriteLast`, `RouteOwnerShapes.unglueWriteFirst`);
* the owner the fusion writes (`ownerShapes_fusedOwner`): its coupons are those of the nodes of the disk and the
  coupons the fusion writes, none a decoder, and its caps are those of the owners of the disk or close old words
  (`ReplayTable.FoldedExtraction.fusedOwner_pureCaps`), outside the island cores as well
  (`ReplayTable.FoldedExtraction.fusedOwner_capsOff`), so the fusion writer keeps the shapes
  (`RouteOwnerShapes.fuseWrite`); with a factor unglued (`ownerShapes_unglueFused`, `ownerShapes_unglueFusedFirst`).

Read as typed states of words of old letters, the new owners read old letters at their ports outside their island cores
and at the ends of the cores (`Expr.PortsInTyped`): a junction and a completed owner by their typing, the owner of a
retired island on its vacuum of a current (`Expr.portsInTyped_island`), an unglued owner from the owner it unglues
(`Expr.portsInTyped_unglueLast`), and the fused owner from the owners of its disk, typed by the fusion
(`ReplayTable.FoldedExtraction.fusedOwner_portsIn_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Moves

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## The generic moves -/

/-- **A move that appends words to the program keeps the shapes of the owners** when every owner after it is an owner
before it or a new owner with a shape, anchored, with its occurrences on the empty word, its decoders on targets with
legs, pure caps, its caps outside the island cores off the rails, its transports across words that are not empty and its
ports outside the island cores and the ends of the cores in old letters as a typed state. -/
theorem RouteOwnerShapes.of_owners {s s' : MacroState} (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    (hprog : s'.1.1 = s.1.1 ++ more)
    (hnodes : ∀ v ∈ s'.1.2.2, ∀ r, v.1 = .inr r → (∃ u ∈ s.1.2.2, u.1 = .inr r) ∨
      (RouteRecipeShape T X listOne decoder r ∧ r.AnchoredRecipe s'.1.1 listOne tsrc rail tl ∧
        r.OccEmpty s'.1.1 listOne ∧ r.LegsOn s'.1.1 decoder ∧ r.PureCaps s'.1.1 rail ∧
          r.CapsOff T.coreClose s'.1.1 rail ∧ r.TransportsLong s'.1.1 T.transportLabel ∧
            r.PortsInTyped T.coreClose s'.1.1 (fun a => a.1 ∈ T.oldLetters) ∧
              Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip s'.1.1) r ∧
                Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail s'.1.1) r)) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl s' := by
  intro v hv r hr
  rcases hnodes v hv r hr with ⟨u, hu, hur⟩ | hnew
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs u hu r hur
    rw [hprog]
    exact ⟨h1, h2.append (hwf u hu r hur) more, h3.append (hwf u hu r hur) more, h4.append (hwf u hu r hur) more,
      h5.append (hwf u hu r hur) more, h6.append (hwf u hu r hur) more, h7.append (hwf u hu r hur) more,
      h8.append (hwf u hu r hur) more, h9.stripWords_append more (hwf u hu r hur),
      h10.capRails_append more (hwf u hu r hur)⟩
  · exact hnew

/-- **A step in region form keeps the shapes of the owners** when its new owners have shapes, are anchored and have
their occurrences on the empty word, their decoders on targets with legs, pure caps, their caps outside the island
cores off the rails, their transports across words that are not empty and their ports outside the island cores and the
ends of the cores in old letters as typed states. -/
theorem RouteOwnerShapes.replaceRegion {s s' : MacroState} (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}
    (hd : s'.1 = (s.1.extendWords more).replaceRegion R R' I fresh)
    (hnew : ∀ v ∈ R', ∀ r, v.1 = .inr r → RouteRecipeShape T X listOne decoder r ∧
      r.AnchoredRecipe s'.1.1 listOne tsrc rail tl ∧ r.OccEmpty s'.1.1 listOne ∧ r.LegsOn s'.1.1 decoder ∧
        r.PureCaps s'.1.1 rail ∧ r.CapsOff T.coreClose s'.1.1 rail ∧ r.TransportsLong s'.1.1 T.transportLabel ∧
          r.PortsInTyped T.coreClose s'.1.1 (fun a => a.1 ∈ T.oldLetters) ∧
            Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip s'.1.1) r ∧
              Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail s'.1.1) r) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl s' := by
  refine hs.of_owners hwf (more := more) (by rw [hd]; rfl) fun v hv r hr => ?_
  rw [hd] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact Or.inl ⟨v, (eraseAll_sublist' _ _).subset hv, hr⟩
  · exact Or.inr (hnew v hv r hr)

/-- **A renaming of ribbons keeps the shapes of the owners**: the program and the recipes are kept. -/
theorem RouteOwnerShapes.rename {s s' : MacroState} (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s)
    (σ : ℕ → ℕ) (hprog : s'.1.1 = s.1.1) (hnodes : ∀ v ∈ s'.1.2.2, ∃ u ∈ s.1.2.2, v = renameNode σ u) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl s' := by
  intro v hv r hr
  obtain ⟨u, hu, rfl⟩ := hnodes v hv
  rw [hprog]
  exact hs u hu r hr

/-! ## The new owners -/

/-- The dual of a word off the rails is off the rails when a letter and its dual are rails together. -/
theorem off_dualWord (hdual : ∀ a, rail (dualLetter a) = rail a) {w : Word} (h : ∀ a ∈ w, rail a = false) :
    ∀ a ∈ WordNode.dualWord w, rail a = false := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [hdual]
  exact h b hb

/-- A label not of list `1` is not the transport label when the transport label is of list `1`. -/
theorem ne_transportLabel_of_listOne (hl : listOne T.transportLabel = true) {l : ℕ} (h : listOne l = false) :
    l ≠ T.transportLabel := by
  rintro rfl
  rw [hl] at h
  cases h

/-- **A completed owner of the entrance** (Section 14): a recipe of occurrences on the empty word, its only cap on
its vacuum word, off the rails, outside every island core, and no transport; read as a typed state of old letters, it
reads old letters when its three coupons have targets of old letters. -/
theorem ownerShapes_completedOwner (hl : listOne T.transportLabel = true) {ws : WordProgram}
    {lb la lc e₀ xB xA xc xIn xV w : ℕ} (hb : listOne lb = false) (ha : listOne la = false) (hc : listOne lc = false)
    (hdb : decoder lb = false) (hda : decoder la = false) (hdc : decoder lc = false) (he₀ : ws.word e₀ = [])
    (hwOff : ∀ a ∈ ws.word w, rail a = false) (hxB : ∀ a ∈ ws.word xB, a.1 ∈ T.oldLetters)
    (hxA : ∀ a ∈ ws.word xA, a.1 ∈ T.oldLetters) (hxc : ∀ a ∈ ws.word xc, a.1 ∈ T.oldLetters) :
    RouteRecipeShape T X listOne decoder (completedOwner lb la lc e₀ xB xA xc xIn xV w) ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).AnchoredRecipe ws listOne tsrc rail tl ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).OccEmpty ws listOne ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).LegsOn ws decoder ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).PureCaps ws rail ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).CapsOff T.coreClose ws rail ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).TransportsLong ws T.transportLabel ∧
      (completedOwner lb la lc e₀ xB xA xc xIn xV w).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws)
        (completedOwner lb la lc e₀ xB xA xc xIn xV w) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (completedOwner lb la lc e₀ xB xA xc xIn xV w) := by
  refine ⟨.occTree (by simp [completedOwner, completedMap, Expr.OccTreeShape, hb, ha, hc, hdb, hda, hdc]),
    Expr.anchoredRecipe_completedOwner hb ha hc, fun c hc' _ => ?_, Expr.LegsOn.of_none fun c hc' => ?_,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, pureWord_of_off hwOff⟩,
    Expr.CapsOff.of_capsIn ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, hwOff⟩,
    Expr.TransportsLong.of_ne fun c hc' => ?_, Expr.portsInTyped_completedOwner hxB hxA hxc,
    islandsR_stripWords_completedOwner (by simp [ReplayTable.ownerClose, hb]) (by simp [ReplayTable.ownerClose, ha])
      (by simp [ReplayTable.ownerClose, hc]),
    Expr.islandsR_of_noCloseCoupon (closeL := T.ownerClose listOne)
      ⟨⟨show T.ownerClose listOne lb = false by simp [ReplayTable.ownerClose, hb],
        show T.ownerClose listOne la = false by simp [ReplayTable.ownerClose, ha]⟩,
      ⟨show T.ownerClose listOne lc = false by simp [ReplayTable.ownerClose, hc], trivial⟩, ⟨trivial, trivial⟩⟩⟩
  · simp only [completedOwner, completedMap, recipeTriples, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl <;> exact he₀
  · simp only [completedOwner, completedMap, recipeTriples, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact hdb
    · exact hda
    · exact hdc
  · simp only [completedOwner, completedMap, recipeTriples, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact ne_transportLabel_of_listOne hl hb
    · exact ne_transportLabel_of_listOne hl ha
    · exact ne_transportLabel_of_listOne hl hc

/-- **A junction** (Lemma 14.23): no coupon; typed with the empty source, it reads the empty word at its identities. -/
theorem ownerShapes_junction {ws : WordProgram} (e₀ w : ℕ) :
    RouteRecipeShape T X listOne decoder (junctionRecipe e₀ w) ∧
      (junctionRecipe e₀ w).AnchoredRecipe ws listOne tsrc rail tl ∧ (junctionRecipe e₀ w).OccEmpty ws listOne ∧
      (junctionRecipe e₀ w).LegsOn ws decoder ∧ (junctionRecipe e₀ w).PureCaps ws rail ∧
      (junctionRecipe e₀ w).CapsOff T.coreClose ws rail ∧ (junctionRecipe e₀ w).TransportsLong ws T.transportLabel ∧
      (junctionRecipe e₀ w).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) (junctionRecipe e₀ w) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (junctionRecipe e₀ w) :=
  ⟨.junction e₀ w, Expr.anchoredRecipe_junction e₀ w, Expr.occEmpty_of_nil rfl,
    Expr.LegsOn.of_none fun c hc => by simp [junctionRecipe, recipeTriples] at hc, ⟨⟨trivial, trivial⟩, trivial⟩,
    Expr.CapsOff.of_capsIn ⟨⟨trivial, trivial⟩, trivial⟩,
    Expr.TransportsLong.of_ne fun c hc => by simp [junctionRecipe, recipeTriples] at hc,
    Expr.portsInTyped_junction e₀ w, islandsR_stripWords_junction e₀ w,
    Expr.islandsR_of_noCloseCoupon ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- **Old steps keep the shapes of the owners** (Lemma 14.23): the owners after the steps are old owners, renamed, and
grouping junctions. -/
theorem RouteOwnerShapes.of_oldSteps {s s' : MacroState} (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ}
    (h : T.OldSteps ws e₀ σ s.1 s'.1) : RouteOwnerShapes T X listOne decoder tsrc rail tl s' := by
  obtain ⟨⟨J, eJ, hJ⟩, more, hmore, -⟩ := h
  refine hs.of_owners hwf hmore fun v hv r hr => ?_
  have hvN : v ∈ T.nonPhys s'.1.2.2 := List.mem_filter.mpr ⟨hv, by simp [ReplayTable.physNode, hr]⟩
  rw [eJ] at hvN
  rcases List.mem_append.mp hvN with hvN | hvN
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvN
    exact Or.inl ⟨u, (List.mem_filter.mp hu).1, hr⟩
  · obtain ⟨w, hw, -, -⟩ := hJ v hvN
    rw [hw] at hr
    obtain rfl := Sum.inr.inj hr
    exact Or.inr (ownerShapes_junction e₀ w)

/-- The occurrences of the enlarged COPY of an island read the empty word when its splits are of list `1`. -/
theorem occEmpty_enlargedComb {ws : WordProgram} {ta : TreeAddrs} {ea : EnlargedAddrs} {lab : IslandShape → ℕ}
    {A : ℕ} {word : ℕ → Word} {N chartL : ℕ} {gs₀ : List GraftedDecoder}
    (F : Expr.IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N
      chartL gs₀) (hdp : listOne (lab (.dp A)) = true) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (ta.enlargedComb ea ws lab A j gs).OccEmpty ws listOne
  | _, [] => Expr.occEmpty_of_nil rfl
  | j, [g] => Expr.occEmpty_enlargedBranch F 0 g.links
  | j, g :: g' :: gs =>
    Expr.occEmpty_comp (Expr.occEmpty_of_tables fun c hc => by
        simp only [recipeTriples, List.mem_singleton] at hc
        rw [hc]
        exact hdp)
      (Expr.occEmpty_tensor (Expr.occEmpty_enlargedBranch F 0 g.links) (occEmpty_enlargedComb F hdp (j + 1) (g' :: gs)))

/-- The decoders of an enlarged branch read targets with legs: its coupons are at island labels but its decoder step,
whose target is the decoder word of its graft. -/
theorem legsOn_enlargedBranch {ws : WordProgram} {ta : TreeAddrs} {ea : EnlargedAddrs} {lab : IslandShape → ℕ}
    {A dec j : ℕ} (hlab : ∀ sh, decoder (lab sh) = false) (hleg : decoder dec = true → LegTarget ws (ta.decWord j)) :
    ∀ (k : ℕ) (links : List StripLink), (ta.enlargedBranch ea ws lab A dec j k links).LegsOn ws decoder
  | _, [] => by
      intro c hc hd
      simp only [TreeAddrs.enlargedBranch, TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, recipeTriples,
        List.nil_append, List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hleg hd
      · rw [hlab] at hd
        cases hd
  | k, _ :: rest => by
      intro c hc hd
      simp only [TreeAddrs.enlargedBranch, recipeTriples, List.nil_append, List.append_nil, List.cons_append,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · rw [hlab] at hd
        cases hd
      · exact legsOn_enlargedBranch hlab hleg (k + 1) rest c hc hd

/-- The decoders of the enlarged COPY of an island read targets with legs when the decoder word of every graft is a
target with a leg. -/
theorem legsOn_enlargedComb {ws : WordProgram} {ta : TreeAddrs} {ea : EnlargedAddrs} {lab : IslandShape → ℕ}
    {A : ℕ} (hlab : ∀ sh, decoder (lab sh) = false) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (∀ i g, gs[i]? = some g → LegTarget ws (ta.decWord (j + i))) →
      (ta.enlargedComb ea ws lab A j gs).LegsOn ws decoder
  | _, [], _ => Expr.LegsOn.of_none fun c hc => by simp [TreeAddrs.enlargedComb, recipeTriples] at hc
  | j, [g], h => legsOn_enlargedBranch hlab (fun _ => by simpa using h 0 g rfl) 0 g.links
  | j, g :: g' :: gs, h => by
      intro c hc hd
      simp only [TreeAddrs.enlargedComb, recipeTriples, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · rw [hlab] at hd
        cases hd
      · exact legsOn_enlargedBranch hlab (fun _ => by simpa using h 0 g rfl) 0 g.links c hc hd
      · refine legsOn_enlargedComb hlab (j + 1) (g' :: gs) (fun i g'' hi => ?_) c hc hd
        have := h (i + 1) g'' (by simpa using hi)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this

/-- **The owner of a retired island** (Lemmas 14.22 and 14.37): its vacuum on the empty word, its decoders on the
empty word, its closure, unit, splits, strips and leaves of list `1`; its only caps close the dual strand, a word of one
letter; no coupon is a transport; read as a typed state of old letters, it reads old letters when its vacuum has a
target of old letters, its enlarged recipe being an island core. -/
theorem ownerShapes_island {ws : WordProgram} (s : Bool) {e ω src tgt : ℕ} {ta : TreeAddrs} {ea : EnlargedAddrs}
    (ad : IslandAddrs) {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder} (hω : listOne ω = false)
    (hgs : ∀ g ∈ gs, g.decoder ∈ T.decoders s) (hgsne : gs ≠ [])
    (F : Expr.IslandAnchorFacts ta ea T.islandLabel (T.L.strand s) (ws := ws) (listOne := listOne) (tsrc := tsrc)
      (rail := rail) word N chartL gs)
    (hcl : listOne (T.islandLabel (.cl (T.L.strand s) N chartL)) = true)
    (hcu : listOne (T.islandLabel (.cu (T.L.strand s))) = true)
    (hdp : listOne (T.islandLabel (.dp (T.L.strand s))) = true) (hsrc : ws.word src = [])
    (hωd : decoder ω = false) (hlabd : ∀ sh, decoder (T.islandLabel sh) = false)
    (hlegs : ∀ j g, gs[j]? = some g → LegTarget ws (ta.decWord j)) (hch : chartL ∈ T.charts s)
    (hl : listOne T.transportLabel = true) (htgt : ∀ a ∈ ws.word tgt, a.1 ∈ T.oldLetters) :
    RouteRecipeShape T X listOne decoder (.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)) ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).AnchoredRecipe ws listOne tsrc rail tl ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).OccEmpty ws listOne ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).LegsOn ws decoder ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).PureCaps ws rail ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).CapsOff T.coreClose ws rail ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).TransportsLong ws T.transportLabel ∧
      (Expr.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).PortsInTyped T.coreClose ws
          (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) (Expr.comp
        (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (Expr.comp
        (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)) := by
  have htl : (Expr.comp (islandVacua s e (.coupon ω src tgt))
      (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).TransportsLong ws T.transportLabel := by
    refine Expr.TransportsLong.of_ne fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · cases s <;> simp only [islandVacua, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton,
        Bool.false_eq_true, ↓reduceIte] at hc <;> rw [hc] <;> exact ne_transportLabel_of_listOne hl hω
    have hlab : c.1 ∈ (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs).labels := by
      rw [Expr.labels_eq_triples]
      exact List.mem_map_of_mem hc
    rcases islandJE_labels ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs c.1 hlab with
      h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨g, hg, h⟩
    · rw [h]; exact T.islandLabel_ne_transportLabel _
    · rw [h]; exact T.islandLabel_ne_transportLabel _
    · rw [h]; exact T.islandLabel_ne_transportLabel _
    · rw [h]; exact T.islandLabel_ne_transportLabel _
    · rw [h]; exact T.islandLabel_ne_transportLabel _
    · rw [h]
      exact fun e => (T.transportApart.2.2.2.2 s).2 (e ▸ hgs g hg)
  have hoff : (Expr.comp (islandVacua s e (.coupon ω src tgt))
      (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).CapsOff T.coreClose ws rail := by
    refine Expr.CapsOutIn.comp ?_ fun w hw => ?_
    · cases s
      · exact Expr.CapsOutIn.tensor (Expr.capsOutIn_identity e) (Expr.capsOutIn_coupon ω src tgt)
      · exact Expr.CapsOutIn.tensor (Expr.capsOutIn_coupon ω src tgt) (Expr.capsOutIn_identity e)
    · rw [capsOut_islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs (T.coreClose_cl hch N)] at hw
      exact absurd hw List.not_mem_nil
  have hcomb := legsOn_enlargedComb (ws := ws) (ta := ta) (ea := ea) (A := T.L.strand s) (decoder := decoder) hlabd 0
    gs fun i g hi => by simpa using hlegs i g hi
  have hpure : (Expr.comp (islandVacua s e (.coupon ω src tgt))
      (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs)).PureCaps ws rail := by
    refine Expr.pureCaps_iff.mpr fun w hw => ?_
    have hv : Expr.capAddrs (islandVacua s e (.coupon ω src tgt)) = [] := by
      cases s <;> rfl
    simp only [Expr.capAddrs, hv, List.nil_append] at hw
    rw [TreeAddrs.capAddrs_islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs w hw, F.strand.dualStrand]
    exact pureWord_of_length_le_one (by simp)
  refine ⟨.island s e ω src tgt ta ea ws ad N chartL gs hω hgs hgsne hch hωd, Expr.anchoredRecipe_island s hω ad F, ?_,
    fun c hc hd => ?_, hpure, hoff, htl, Expr.portsInTyped_island s (T.coreClose_cl hch N) htgt,
    islandsR_stripWords_islandOwner (T.ownerClose listOne) s F.enlarged F.chains ad N chartL,
    islandsR_capRails_islandOwner (T.ownerClose listOne) s ad N chartL gs F.strand.dualStrand F.rails.1⟩
  rotate_left
  · simp only [islandJE, TreeAddrs.enlargedTree, recipeTriples, List.mem_append, List.mem_cons, List.nil_append,
      List.cons_append] at hc
    rcases hc with hc | rfl | rfl | hc
    · cases s <;> simp only [islandVacua, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton,
        Bool.false_eq_true, ↓reduceIte] at hc <;> rw [hc] at hd <;> rw [hωd] at hd <;> cases hd
    · rw [hlabd] at hd
      cases hd
    · rw [hlabd] at hd
      cases hd
    · exact hcomb c hc hd
  have hvac : (islandVacua s e (.coupon ω src tgt)).OccEmpty ws listOne := by
    intro c hc _
    cases s <;> simp only [islandVacua, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton,
      Bool.false_eq_true, ↓reduceIte] at hc <;> rw [hc] <;> exact hsrc
  refine Expr.occEmpty_comp hvac (Expr.occEmpty_comp (Expr.occEmpty_of_tables fun c hc => ?_)
    (Expr.occEmpty_comp (Expr.occEmpty_of_tables fun c hc => ?_) (occEmpty_enlargedComb F hdp 0 gs)))
  · simp only [recipeTriples, List.mem_singleton] at hc
    rw [hc]
    exact hcl
  · simp only [recipeTriples, List.mem_singleton] at hc
    rw [hc]
    exact hcu

/-- **An owner with its last factor unglued through a current cup** (Section 14): the old owner's strands to the
vacuum now end at the outputs of the current cup, an old coupon on the empty word. -/
theorem ownerShapes_unglueLast {ws : WordProgram} {κ e₀ w l x y z : ℕ} {vb J : SymPlGH.Record.Direct.Expr}
    (hold : RouteRecipeShape T X listOne decoder (.comp (.tensor vb (.coupon l x y)) J) ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).AnchoredRecipe ws listOne tsrc rail tl ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).OccEmpty ws listOne ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).LegsOn ws decoder ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).PureCaps ws rail ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).CapsOff T.coreClose ws rail ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).TransportsLong ws T.transportLabel ∧
      (Expr.comp (.tensor vb (.coupon l x y)) J).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws)
        (Expr.comp (.tensor vb (.coupon l x y)) J) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (Expr.comp (.tensor vb (.coupon l x y)) J))
    (hκT : κ ∈ T.oldLabels) (hl : listOne l = false) (hκ : listOne κ = false) (he₀ : ws.word e₀ = [])
    (hw : (ws.word w).length = 2 * (ws.word z).length) (hzy : (ws.word z).length = (ws.word y).length)
    (hκd : decoder κ = false) (hzOff : ∀ a ∈ ws.word z, rail a = false) :
    RouteRecipeShape T X listOne decoder (unglueLast κ e₀ w vb J y z) ∧
      (unglueLast κ e₀ w vb J y z).AnchoredRecipe ws listOne tsrc rail tl ∧
      (unglueLast κ e₀ w vb J y z).OccEmpty ws listOne ∧ (unglueLast κ e₀ w vb J y z).LegsOn ws decoder ∧
      (unglueLast κ e₀ w vb J y z).PureCaps ws rail ∧ (unglueLast κ e₀ w vb J y z).CapsOff T.coreClose ws rail ∧
      (unglueLast κ e₀ w vb J y z).TransportsLong ws T.transportLabel ∧
      (unglueLast κ e₀ w vb J y z).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) (unglueLast κ e₀ w vb J y z) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (unglueLast κ e₀ w vb J y z) := by
  obtain ⟨hsh, hA, hO, hL, hP, hC, hTL, hPT, hSW, hCR⟩ := hold
  have hx : ws.word x = [] := hO (l, x, y) (by simp [recipeTriples]) hl
  have key : ∀ c ∈ recipeTriples (unglueLast κ e₀ w vb J y z),
      c ∈ recipeTriples (Expr.comp (.tensor vb (.coupon l x y)) J) ∨ c = (κ, e₀, w) := by
    intro c hc
    simp only [unglueLast, cupSnake, recipeTriples, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hc ⊢
    tauto
  refine ⟨.unglueLast hsh hκT, Expr.anchoredRecipe_unglueLast hA hl hκ hx he₀ hw hzy, fun c hc hcl => ?_,
    fun c hc hd => ?_, ⟨⟨hP.1.1, trivial⟩, hP.2, ⟨trivial, trivial⟩, trivial, pureWord_of_off hzOff⟩,
    Expr.CapsOutIn.unglueLast hC hzOff, fun c hc e => ?_,
    Expr.portsInTyped_unglueLast (fun _ h => h) hPT hx he₀ hzy,
    Expr.IslandsR.unglueLast hSW (by simp [ReplayTable.ownerClose, hκ]),
    Expr.IslandsR.unglueLast hCR (by simp [ReplayTable.ownerClose, hκ])⟩
  · rcases key c hc with h | rfl
    · exact hO c h hcl
    · exact he₀
  · rcases key c hc with h | rfl
    · exact hL c h hd
    · rw [hκd] at hd
      cases hd
  · rcases key c hc with h | rfl
    · exact hTL c h e
    · exact absurd ((show κ = T.transportLabel from e) ▸ hκT) T.transportApart.1

/-- **An owner with its first factor unglued through a current cup** (Section 14). -/
theorem ownerShapes_unglueFirst {ws : WordProgram} {κ e₀ w l x y z : ℕ} {va J : SymPlGH.Record.Direct.Expr}
    (hold : RouteRecipeShape T X listOne decoder (.comp (.tensor (.coupon l x y) va) J) ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).AnchoredRecipe ws listOne tsrc rail tl ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).OccEmpty ws listOne ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).LegsOn ws decoder ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).PureCaps ws rail ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).CapsOff T.coreClose ws rail ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).TransportsLong ws T.transportLabel ∧
      (Expr.comp (.tensor (.coupon l x y) va) J).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws)
        (Expr.comp (.tensor (.coupon l x y) va) J) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (Expr.comp (.tensor (.coupon l x y) va) J))
    (hκT : κ ∈ T.oldLabels) (hl : listOne l = false) (hκ : listOne κ = false) (he₀ : ws.word e₀ = [])
    (hw : (ws.word w).length = 2 * (ws.word z).length) (hzy : ws.word z = WordNode.dualWord (ws.word y))
    (hdual : ∀ a, rail (dualLetter a) = rail a) (hκd : decoder κ = false) (hzOff : ∀ a ∈ ws.word z, rail a = false) :
    RouteRecipeShape T X listOne decoder (unglueFirst κ e₀ w va J z) ∧
      (unglueFirst κ e₀ w va J z).AnchoredRecipe ws listOne tsrc rail tl ∧
      (unglueFirst κ e₀ w va J z).OccEmpty ws listOne ∧ (unglueFirst κ e₀ w va J z).LegsOn ws decoder ∧
      (unglueFirst κ e₀ w va J z).PureCaps ws rail ∧ (unglueFirst κ e₀ w va J z).CapsOff T.coreClose ws rail ∧
      (unglueFirst κ e₀ w va J z).TransportsLong ws T.transportLabel ∧
      (unglueFirst κ e₀ w va J z).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) (unglueFirst κ e₀ w va J z) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (unglueFirst κ e₀ w va J z) := by
  obtain ⟨hsh, hA, hO, hL, hP, hC, hTL, hPT, hSW, hCR⟩ := hold
  have hx : ws.word x = [] := hO (l, x, y) (by simp [recipeTriples]) hl
  have key : ∀ c ∈ recipeTriples (unglueFirst κ e₀ w va J z),
      c ∈ recipeTriples (Expr.comp (.tensor (.coupon l x y) va) J) ∨ c = (κ, e₀, w) := by
    intro c hc
    simp only [unglueFirst, cupSnake, recipeTriples, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hc ⊢
    tauto
  refine ⟨.unglueFirst hsh hκT, Expr.anchoredRecipe_unglueFirst hA hl hκ hx he₀ hw hzy hdual, fun c hc hcl => ?_,
    fun c hc hd => ?_, ⟨⟨trivial, hP.1.2⟩, ⟨⟨trivial, trivial⟩, trivial, pureWord_of_off hzOff⟩, hP.2⟩,
    Expr.CapsOutIn.unglueFirst hC hzOff, fun c hc e => ?_,
    Expr.portsInTyped_unglueFirst (fun _ h => h) hPT hx he₀ hzy,
    Expr.IslandsR.unglueFirst hSW (by simp [ReplayTable.ownerClose, hκ]),
    Expr.IslandsR.unglueFirst hCR (by simp [ReplayTable.ownerClose, hκ])⟩
  · rcases key c hc with h | rfl
    · exact hO c h hcl
    · exact he₀
  · rcases key c hc with h | rfl
    · exact hL c h hd
    · rw [hκd] at hd
      cases hd
  · rcases key c hc with h | rfl
    · exact hTL c h e
    · exact absurd ((show κ = T.transportLabel from e) ▸ hκT) T.transportApart.1

/-- **A bare coupon with a shape of the route is an occurrence**, not of list `1`. -/
theorem RouteRecipeShape.listOne_of_coupon {r : SymPlGH.Record.Direct.Expr}
    (h : RouteRecipeShape T X listOne decoder r) {l s t : ℕ} (e : r = .coupon l s t) : listOne l = false := by
  cases h with
  | occTree hs =>
    subst e
    exact hs.1
  | island => cases e
  | junction => cases e
  | unglueLast => cases e
  | unglueFirst => cases e
  | fused => simp [ReplayTable.FoldedExtraction.ownerRecipe] at e

/-! ## The writers -/

/-- **The owner the fusion writes** (Section 14): of the fused shape, anchored, its occurrences on the empty
word, when the owners of the disk are; its decoders read targets with legs when those of the owners of the disk do,
since its coupons are those of the nodes of the disk and the coupons the fusion writes, none a decoder; its caps are
pure when those of the owners of the disk are, the caps the fusion writes closing old words, off the rails. -/
theorem ownerShapes_fusedOwner (hl : listOne T.transportLabel = true)
    (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    {st : MacroState} (hs : RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel st) (O : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : st.1.WellFormed) {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO) (bdNd : (Bd.map Prod.fst).Nodup)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = false)
    (hcoupd : ∀ v ∈ O, ∀ l, v.1 = .inl l → decoder l = false) (htrd : decoder T.transportLabel = false)
    (hpad : ∀ L R, decoder (X.productAdjoint L R) = false) (hvacd : ∀ s, ∀ ω ∈ T.vacua s, decoder ω = false)
    (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false) :
    RouteRecipeShape T X listOne decoder (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2) ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).AnchoredRecipe
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail T.transportLabel ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).OccEmpty
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).LegsOn
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) decoder ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).PureCaps
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) rail ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).CapsOff T.coreClose
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) rail ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).TransportsLong
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) T.transportLabel ∧
      (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).PortsInTyped T.coreClose
        (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd))
        (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd))
        (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2) := by
  have inO : ∀ v ∈ O, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst := by
    intro v hv q hq
    rcases List.mem_append.mp (ports.subset (List.mem_flatMap.mpr ⟨v, hv, hq⟩)) with h | h
    · exact List.mem_append_left _ (mem_bothEnds.mp h)
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
  have hpure := X.fusedOwner_pureCaps st.1 O IO Bd wf hn kinds in_names oldBased port_in oldOff
    fun v hv r hr => (hs v (inO v hv) r hr).2.2.2.2.1
  have hoff := X.fusedOwner_capsOff st.1 O IO Bd wf hn kinds in_names oldBased port_in oldOff
    fun v hv r hr => (hs v (inO v hv) r hr).2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, tr, hprog, -, -, -⟩ :=
    X.fuseWrite_spec st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  have htl : (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).TransportsLong
      (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) T.transportLabel := by
    intro c hc e
    rcases tr c hc with (⟨v, hv, l, hvl, hcl, -⟩ | ⟨v, hv, recipe, hr, hcr⟩) | atom
    · exact absurd (hcl.symm.trans e) (ne_transportLabel_of_listOne hl (hcoup v hv l hvl))
    · rw [WordProgram.word_append _ _ (Expr.Within.triple (wf.recipes v (inO v hv) recipe hr) c hcr).1]
      exact (hs v (inO v hv) recipe hr).2.2.2.2.2.2.1 c hcr e
    · rcases atom with ⟨s, ω, hω, W, -, -, -, hsrc, -, -, hW⟩ | ⟨s, ωL, hL, ωR, hR, hcl, -⟩ | ⟨s, ω, hω, hcl, -⟩
      · rw [← hprog, hsrc, List.length_append, List.length_singleton]
        have := List.length_pos_of_ne_nil hW
        omega
      · exact absurd (hcl.symm.trans e) (ne_transportLabel_of_listOne hl (hpa _ _))
      · exact absurd (hcl.symm.trans e) (ne_transportLabel_of_listOne hl (hvac s ω hω))
  obtain ⟨hA, hO⟩ := X.fusedOwner_anchored hl htr hpa hvac O IO Bd wf hn kinds ports in_names oldBased hcoup
    fun v hv r hr => ⟨(hs v (inO v hv) r hr).2.1, (hs v (inO v hv) r hr).2.2.1⟩
  have hports := X.fusedOwner_portsIn_typed st.1 O IO Bd wf hn kinds in_names oldBased port_in (fun _ h => h)
    fun v hv r hr => (hs v (inO v hv) r hr).2.2.2.2.2.2.2.1
  obtain ⟨hfb, hfa⟩ := X.fusedNode_factorOK st.1 O IO Bd wf hn kinds in_names oldBased port_in
  refine ⟨.fused st.1 O IO Bd hcoup (fun v hv r hr => (hs v (inO v hv) r hr).1) hfb hfa hcoupd, hA, hO,
    fun c hc hd => ?_,
    hpure, hoff, htl, Expr.PortsInTyped.of_ports hports.1 hports.2,
    ReplayTable.FoldedExtraction.fusedOwner_islandsR T X st.1 O IO Bd
      (fun v hv l hl _ _ => by simp [ReplayTable.ownerClose, hcoup v hv l hl])
      fun v hv r hr => ⟨((hs v (inO v hv) r hr).2.2.2.2.2.2.2.2.1).stripWords_append _ (wf.recipes v (inO v hv) r hr),
        fun l s t e => by simp [ReplayTable.ownerClose, (hs v (inO v hv) r hr).1.listOne_of_coupon e]⟩,
    ReplayTable.FoldedExtraction.fusedOwner_islandsR T X st.1 O IO Bd
      (fun v hv l hl _ _ => by simp [ReplayTable.ownerClose, hcoup v hv l hl])
      fun v hv r hr => ⟨((hs v (inO v hv) r hr).2.2.2.2.2.2.2.2.2).capRails_append _ (wf.recipes v (inO v hv) r hr),
        fun l s t e => by simp [ReplayTable.ownerClose, (hs v (inO v hv) r hr).1.listOne_of_coupon e]⟩⟩
  rcases tr c hc with (⟨v, hv, l, hvl, hcl, -⟩ | ⟨v, hv, recipe, hr, hcr⟩) | atom
  · rw [hcl, hcoupd v hv l hvl] at hd
    cases hd
  · exact ((hs v (inO v hv) recipe hr).2.2.2.1 c hcr hd).append
      (Expr.Within.triple (wf.recipes v (inO v hv) recipe hr) c hcr).2 _
  · rcases atom with ⟨s, ω, hω, W, -, -, hcl, -⟩ | ⟨s, ωL, hL, ωR, hR, hcl, -⟩ | ⟨s, ω, hω, hcl, -⟩
    · rw [hcl, htrd] at hd
      cases hd
    · rw [hcl, hpad] at hd
      cases hd
    · rw [hcl, hvacd s ω hω] at hd
      cases hd

/-- The owner of a node with a factor of the bank `A` is its map fed by the vacuum of that factor beside the factor of
the
bank `B`. -/
theorem ownerRecipe_of_fa {F : FuseAddrs} {pay : NFPay K} {ω : ℕ} (h : pay.fa = some ω) :
    X.ownerRecipe F pay =
      .comp (.tensor (X.vexprE F pay.fb) (.coupon ω F.e₀ (F.letter (X.vacLetter ω) true))) pay.map := by
  simp [ReplayTable.FoldedExtraction.ownerRecipe, ReplayTable.FoldedExtraction.vexprE, h]

/-- **The owner the fusion writes with its factor of the bank `A` unglued** (Section 14): unglued through a
current cup, an old coupon on the empty word, from the owner of the fused node. -/
theorem ownerShapes_unglueFused {ws : WordProgram} {F : FuseAddrs} {pay : NFPay K} {ω κ w z : ℕ}
    (h : pay.fa = some ω) (hold : RouteRecipeShape T X listOne decoder (X.ownerRecipe F pay) ∧
      (X.ownerRecipe F pay).AnchoredRecipe ws listOne tsrc rail tl ∧ (X.ownerRecipe F pay).OccEmpty ws listOne ∧
      (X.ownerRecipe F pay).LegsOn ws decoder ∧ (X.ownerRecipe F pay).PureCaps ws rail ∧
      (X.ownerRecipe F pay).CapsOff T.coreClose ws rail ∧ (X.ownerRecipe F pay).TransportsLong ws T.transportLabel ∧
      (X.ownerRecipe F pay).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) (X.ownerRecipe F pay) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (X.ownerRecipe F pay))
    (hκT : κ ∈ T.oldLabels) (hω : listOne ω = false) (hκ : listOne κ = false) (he₀ : ws.word F.e₀ = [])
    (hw : (ws.word w).length = 2 * (ws.word z).length)
    (hzy : (ws.word z).length = (ws.word (F.letter (X.vacLetter ω) true)).length) (hκd : decoder κ = false)
    (hzOff : ∀ a ∈ ws.word z, rail a = false) :
    RouteRecipeShape T X listOne decoder (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map
        (F.letter (X.vacLetter ω) true) z) ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).AnchoredRecipe ws listOne
        tsrc rail tl ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).OccEmpty ws listOne ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).LegsOn ws decoder ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).PureCaps ws rail ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).CapsOff T.coreClose ws
        rail ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).TransportsLong ws
        T.transportLabel ∧
      (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z).PortsInTyped T.coreClose ws
        (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws)
        (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws)
        (unglueLast κ F.e₀ w (X.vexprE F pay.fb) pay.map (F.letter (X.vacLetter ω) true) z) := by
  rw [ownerRecipe_of_fa h] at hold
  exact ownerShapes_unglueLast hold hκT hω hκ he₀ hw hzy hκd hzOff

/-- The owner of a node with a factor of the bank `B` is its map fed by the vacuum of that factor beside the factor of
the bank `A`. -/
theorem ownerRecipe_of_fb {F : FuseAddrs} {pay : NFPay K} {ω : ℕ} (h : pay.fb = some ω) :
    X.ownerRecipe F pay =
      .comp (.tensor (.coupon ω F.e₀ (F.letter (X.vacLetter ω) true)) (X.vexprE F pay.fa)) pay.map := by
  simp [ReplayTable.FoldedExtraction.ownerRecipe, ReplayTable.FoldedExtraction.vexprE, h]

/-- **The owner the fusion writes with its factor of the bank `B` unglued** (Section 14): unglued through a
current cup, an old coupon on the empty word, from the owner of the fused node, the unglued word reading the dual of
the current letter of the vacuum. -/
theorem ownerShapes_unglueFusedFirst {ws : WordProgram} {F : FuseAddrs} {pay : NFPay K} {ω κ w z : ℕ}
    (h : pay.fb = some ω) (hold : RouteRecipeShape T X listOne decoder (X.ownerRecipe F pay) ∧
      (X.ownerRecipe F pay).AnchoredRecipe ws listOne tsrc rail tl ∧ (X.ownerRecipe F pay).OccEmpty ws listOne ∧
      (X.ownerRecipe F pay).LegsOn ws decoder ∧ (X.ownerRecipe F pay).PureCaps ws rail ∧
      (X.ownerRecipe F pay).CapsOff T.coreClose ws rail ∧ (X.ownerRecipe F pay).TransportsLong ws T.transportLabel ∧
      (X.ownerRecipe F pay).PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) (X.ownerRecipe F pay) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) (X.ownerRecipe F pay))
    (hκT : κ ∈ T.oldLabels) (hω : listOne ω = false) (hκ : listOne κ = false) (he₀ : ws.word F.e₀ = [])
    (hw : (ws.word w).length = 2 * (ws.word z).length)
    (hzy : ws.word z = WordNode.dualWord (ws.word (F.letter (X.vacLetter ω) true)))
    (hdual : ∀ a, rail (dualLetter a) = rail a) (hκd : decoder κ = false) (hzOff : ∀ a ∈ ws.word z, rail a = false) :
    RouteRecipeShape T X listOne decoder (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z) ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).AnchoredRecipe ws listOne tsrc rail tl ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).OccEmpty ws listOne ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).LegsOn ws decoder ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).PureCaps ws rail ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).CapsOff T.coreClose ws rail ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).TransportsLong ws T.transportLabel ∧
      (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z).PortsInTyped T.coreClose ws
        (fun a => a.1 ∈ T.oldLetters) ∧
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws)
        (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z) ∧
      Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws)
        (unglueFirst κ F.e₀ w (X.vexprE F pay.fa) pay.map z) := by
  rw [ownerRecipe_of_fb h] at hold
  exact ownerShapes_unglueFirst hold hκT hω hκ he₀ hw hzy hdual hκd hzOff

/-- **The fusion writer keeps the shapes of the owners** (Section 14). -/
theorem RouteOwnerShapes.fuseWrite (hl : listOne T.transportLabel = true)
    (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    {st st' : MacroState} (hs : RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel st)
    (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) (hd : st'.1 = X.fuseWrite st.1 O IO Bd)
    (wf : st.1.WellFormed) {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO) (bdNd : (Bd.map Prod.fst).Nodup)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = false)
    (hcoupd : ∀ v ∈ O, ∀ l, v.1 = .inl l → decoder l = false) (htrd : decoder T.transportLabel = false)
    (hpad : ∀ L R, decoder (X.productAdjoint L R) = false) (hvacd : ∀ s, ∀ ω ∈ T.vacua s, decoder ω = false)
    (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false) :
    RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel st' := by
  refine hs.replaceRegion wf.recipes (more := X.fuseMoreOf st.1 O IO Bd) (R := O)
    (R' := [X.fusedOwner st.1 O IO Bd]) (I := IO) (fresh := []) hd fun v hv r hr => ?_
  rw [List.mem_singleton] at hv
  subst hv
  obtain rfl : X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2 = r := Sum.inr.inj hr
  have hprog : st'.1.1 = st.1.1 ++ X.fuseMoreOf st.1 O IO Bd := by rw [hd]; rfl
  rw [hprog]
  exact ownerShapes_fusedOwner hl htr hpa hvac hs O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
    hcoup hcoupd htrd hpad hvacd oldOff

/-- **The ungluing of the last factor keeps the shapes of the owners** (Section 14): the current cup is an old
coupon on the empty word, the old vacuum an occurrence, and the new cap closes the dual of the word of the factor, off
the rails when that word is. -/
theorem RouteOwnerShapes.unglueWriteLast {st st' : MacroState}
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl st)
    (wf : st.1.WellFormed) {v : MacroVertex} (hv : v ∈ st.1.2.2) {vb J : SymPlGH.Record.Direct.Expr} {l x' y : ℕ}
    (hvr : v.1 = .inr (.comp (.tensor vb (.coupon l x' y)) J)) {κ ω x r : ℕ}
    (hd : st'.1 = unglueWriteLast st.1 v vb J κ ω x y r) (hκT : κ ∈ T.oldLabels) (hκ : listOne κ = false)
    (hl : listOne l = false) (hy : y < st.1.1.length) (hx : st'.1.1.word x = []) (hκd : decoder κ = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (hyOff : ∀ a ∈ st.1.1.word y, rail a = false) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl st' := by
  have hprog : st'.1.1 = st.1.1 ++ unglueWords st.1 y := by rw [hd]; rfl
  obtain ⟨-, old, wz, ww, -⟩ := unglueWords_spec st.1 hy
  refine hs.replaceRegion wf.recipes (more := unglueWords st.1 y) hd fun v' hv' r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · obtain rfl : unglueLast κ x (st.1.1.length + 1) vb J y st.1.1.length = r' := Sum.inr.inj hr'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs v hv _ hvr
    have hin := wf.recipes v hv _ hvr
    rw [hprog] at hx ⊢
    refine ownerShapes_unglueLast ⟨h1, h2.append hin _, h3.append hin _, h4.append hin _, h5.append hin _,
      h6.append hin _, h7.append hin _, h8.append hin _, h9.stripWords_append _ hin,
      h10.capRails_append _ hin⟩ hκT hl hκ hx ?_ ?_ hκd ?_
    · rw [ww, wz, List.length_append, length_dualWord]
      omega
    · rw [wz, length_dualWord, old y hy]
    · rw [wz]
      exact off_dualWord hdual hyOff
  · exact absurd hr' (by simp)

/-- **The ungluing of the first factor keeps the shapes of the owners** (Section 14). -/
theorem RouteOwnerShapes.unglueWriteFirst {st st' : MacroState}
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl st) (wf : st.1.WellFormed) {v : MacroVertex}
    (hv : v ∈ st.1.2.2) {va J : SymPlGH.Record.Direct.Expr} {l x' y : ℕ}
    (hvr : v.1 = .inr (.comp (.tensor (.coupon l x' y) va) J)) {κ ω x r : ℕ}
    (hd : st'.1 = unglueWriteFirst st.1 v va J κ ω x y r) (hκT : κ ∈ T.oldLabels) (hκ : listOne κ = false)
    (hl : listOne l = false) (hy : y < st.1.1.length) (hx : st'.1.1.word x = [])
    (hdual : ∀ a, rail (dualLetter a) = rail a) (hκd : decoder κ = false)
    (hyOff : ∀ a ∈ st.1.1.word y, rail a = false) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl st' := by
  have hprog : st'.1.1 = st.1.1 ++ unglueWords st.1 y := by rw [hd]; rfl
  obtain ⟨-, old, wz, ww, -⟩ := unglueWords_spec st.1 hy
  refine hs.replaceRegion wf.recipes (more := unglueWords st.1 y) hd fun v' hv' r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · obtain rfl : unglueFirst κ x (st.1.1.length + 1) va J st.1.1.length = r' := Sum.inr.inj hr'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs v hv _ hvr
    have hin := wf.recipes v hv _ hvr
    rw [hprog] at hx ⊢
    refine ownerShapes_unglueFirst ⟨h1, h2.append hin _, h3.append hin _, h4.append hin _, h5.append hin _,
      h6.append hin _, h7.append hin _, h8.append hin _, h9.stripWords_append _ hin,
      h10.capRails_append _ hin⟩ hκT hl hκ hx ?_ ?_ hdual hκd ?_
    · rw [ww, wz, List.length_append, length_dualWord]
      omega
    · rw [wz, old y hy]
    · rw [wz]
      exact off_dualWord hdual hyOff
  · exact absurd hr' (by simp)

/-- **The retirement of a root tree keeps the shapes of the owners** (Lemmas 14.22 and 14.37): the owner of the
island reads the words the retirement writes, its vacuum is an occurrence, its decoders occurrences on the empty word,
and its tables are of list `1`; its vacuum reads the current `N`, an old letter. -/
theorem RouteOwnerShapes.retireState {s : MacroState}
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s) (wf : s.1.WellFormed) (t : RootTree)
    (N chartL ω ℓ : ℕ) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) (hℓ : ℓ ∈ t.legs)
    (hω : listOne ω = false) (tables : IslandTables T.islandLabel (T.L.strand t.shore) N chartL tsrc)
    (hsl : ∀ Y, listOne (T.islandLabel (.sl (T.L.strand t.shore) Y)) = true)
    (hdl : ∀ Z, listOne (T.islandLabel (.dl (T.L.strand t.shore) Z)) = true)
    (hdec : ∀ g ∈ t.grafts, listOne g.decoder = false)
    (hrails : rail (T.L.strand t.shore, true) = true ∧ rail (T.L.strand t.shore, false) = true)
    (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hcl : listOne (T.islandLabel (.cl (T.L.strand t.shore) N chartL)) = true)
    (hcu : listOne (T.islandLabel (.cu (T.L.strand t.shore))) = true)
    (hdp : listOne (T.islandLabel (.dp (T.L.strand t.shore))) = true) (hωd : decoder ω = false)
    (hlabd : ∀ sh, decoder (T.islandLabel sh) = false) (hch : chartL ∈ T.charts t.shore)
    (hl : listOne T.transportLabel = true) (hN : N ∈ T.oldLetters) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl (T.retireState T.islandLabel s t N chartL ω ℓ) := by
  obtain ⟨adF, strandF, -, chainsF, enlargedF⟩ := RootTree.ownerFits T t s.1 wf good sub hℓ N
  have hgsne : t.grafts ≠ [] := by
    rintro e
    rw [← good.roots, e] at hℓ
    exact absurd hℓ List.not_mem_nil
  have htgt : ∀ a ∈ (s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t).word (s.1.1.length + 1),
      a.1 ∈ T.oldLetters := by
    have e : (s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t).word (s.1.1.length + 1) = [(N, true)] :=
      adF.input
    intro a ha
    rw [e, List.mem_singleton] at ha
    rw [ha]
    exact hN
  have legWord : macroWord s.1 ℓ = [(T.L.strand t.shore, false)] := by
    rw [← good.roots] at hℓ
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hℓ
    exact good.legWord T hg (ReplayTable.head_mem_linkLegs g.root g.links)
  have ℓP : ℓ ∈ portList (t.nodes T) :=
    List.count_pos_iff.mp (by rw [good.count_inner T (List.mem_append_left _ hℓ)]; omega)
  obtain ⟨r₀, hr₀, -⟩ := List.mem_map.mp (Macro.portList_mem s.1 wf sub ℓP)
  have hlegs : ∀ j g, t.grafts[j]? = some g → LegTarget (s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t)
      ((treeAddrs s.1.address s.1.1.length ℓ t).decWord j) := by
    intro j g hj
    obtain ⟨c, r, hn, hc, hr, hw⟩ := islandProgramE_decWord_cat s.1.1 (macroWord s.1) s.1.address N ℓ t
      (fun _ _ e _ => ⟨Macro.address_lt_of_mem s.1 wf hr₀ e, rfl⟩) (T.L.strand t.shore) legWord j g hj
    exact ⟨c, r, _, hn, hc, hr, hw⟩
  refine hs.replaceRegion wf.recipes (more := islandProgramE s.1.address s.1.1.length N ℓ t) rfl
    fun v hv r hr => ?_
  rw [List.mem_singleton] at hv
  subst hv
  rw [RootTree.owner_fst, Sum.inr.injEq] at hr
  subst hr
  have F : Expr.IslandAnchorFacts (treeAddrs s.1.address s.1.1.length ℓ t)
      (enlargedAddrs s.1.address s.1.1.length N ℓ t) T.islandLabel (T.L.strand t.shore)
      (ws := s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t) (listOne := listOne) (tsrc := tsrc)
      (rail := rail) (macroWord s.1) N chartL t.grafts :=
    ⟨strandF, enlargedF, chainsF, tables, hsl, hdl, hdec, hrails, hdual⟩
  exact ownerShapes_island t.shore (islandAddrs s.1.address s.1.1.length ℓ t) hω good.decoders hgsne F hcl hcu hdp
    strandF.empty hωd hlabd hlegs hch hl htgt

end Moves

end SymPlGH.Record.Direct
