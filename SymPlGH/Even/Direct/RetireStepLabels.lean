module

public import SymPlGH.Even.Direct.RetireOwnerConn
public import SymPlGH.Even.Direct.RetireKeeps
public import SymPlGH.Even.Direct.ChainLinkNodes

/-!
# The labels through the retirement

Lemmas 14.22, 14.23 and 14.34 (the strands run through the
gates, the host passages, the genuine cups and caps and the owners; a strand has one start). The retirement of a pure
closed root tree (`ReplayTable.retireState`) has no events and no fresh ribbons. It keeps the labels
(`ReplayTable.retireState_labels`):

* the passages of the nodes of the tree are those of its strips, the two letters of its `Y` ribbons at one place
  (`RootTree.passesAt_tree`); the owner passes them by its recipe (`RootTree.owner_passesAt_strip`), so the new region
  joins what the old one joined (`ReplayTable.retireState_localJoins`);
* the labelled old letters of the retired drawing lie on ribbons of the drawing, with their labels
  (`ReplayTable.retireState_origins`);
* a start of the owner is a place of its contour on a strand of its recipe with no other place, a letter of the input of
  a decoder leaving it, a start of the decoder in the state (`ReplayTable.retireState_newNodeStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A move without events gives every letter its own origin.** -/
theorem moveOrigin_nil {x z : ℕ × ℕ} (h : MoveOrigin [] x z) : z = x := by
  rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
  · rfl
  · exfalso
    cases h with
    | single hs =>
        obtain ⟨ev, hev, -⟩ := hs
        exact absurd hev List.not_mem_nil
    | tail _ hs =>
        obtain ⟨ev, hev, -⟩ := hs
        exact absurd hev List.not_mem_nil

/-- A chain of steps of a relation is a chain of steps of a weaker relation. -/
theorem eqvGen_of_imp {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.EqvGen r a b) : Relation.EqvGen p a b := by
  induction hab with
  | rel x y hxy => exact .rel _ _ (h x y hxy)
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The nodes of a chain of strips are strips on the `Y` ribbons of its links. -/
theorem stripNode_of_mem_linkNodes {label : ℕ} : ∀ {prev : ℕ} {links : List StripLink} {v : MacroVertex},
    v ∈ linkNodes label prev links → ∃ l ∈ links, ∃ a b, v = stripNode label a l.1 l.2.1 b := by
  intro prev links v hv
  obtain ⟨l, hl, a, b, -, -, e⟩ := mem_linkNodes label prev links v hv
  exact ⟨l, hl, a, b, e⟩

/-- The input of the decoder is a contour port of its chain. -/
theorem mem_graftPorts_input (input : ℕ) : ∀ links : List StripLink, (input, false) ∈ graftPorts links input
  | [] => List.mem_singleton_self _
  | (y₁, y₂, nx, fr) :: rest => by
      cases fr <;> simp [graftPorts, mem_graftPorts_input input rest]

/-- The `Y` ribbons of a strip of the chain are contour ports of the chain. -/
theorem mem_graftPorts_link (input : ℕ) : ∀ {links : List StripLink} {l : StripLink}, l ∈ links →
    (l.1, false) ∈ graftPorts links input ∧ (l.2.1, true) ∈ graftPorts links input
  | [], _, hl => absurd hl List.not_mem_nil
  | (y₁, y₂, nx, fr) :: rest, l, hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · cases fr <;> simp [graftPorts]
      · obtain ⟨h₁, h₂⟩ := mem_graftPorts_link input hl
        cases fr <;> simp [graftPorts, h₁, h₂]

section Retire

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The nodes of a root tree**: its COPY node, the strips of its chains and its decoders. -/
theorem RootTree.mem_nodes {t : RootTree} {v : MacroVertex} (hv : v ∈ t.nodes T) :
    v = copyNode T.L t.legs ∨ (∃ g ∈ t.grafts, ∃ l ∈ g.links, ∃ a b, v = stripNode (T.strip g.shore) a l.1 l.2.1 b) ∨
      ∃ g ∈ t.grafts, v = decoderNode g.decoder g.input (linkEnd g.root g.links) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact Or.inl rfl
  · obtain ⟨g, hg, hvg⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hvg with hvg | hvg
    · obtain ⟨l, hl, a, b, e⟩ := stripNode_of_mem_linkNodes hvg
      exact Or.inr (Or.inl ⟨g, hg, l, hl, a, b, e⟩)
    · exact Or.inr (Or.inr ⟨g, hg, List.mem_singleton.mp hvg⟩)

/-- The decoder node of a graft is a node of the root tree. -/
theorem RootTree.decoderNode_mem {t : RootTree} {g : GraftedDecoder} (hg : g ∈ t.grafts) :
    decoderNode g.decoder g.input (linkEnd g.root g.links) ∈ t.nodes T :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_append_right _ (List.mem_singleton_self _)⟩)

/-- **The passages through the nodes of a root tree are those of its strips** (Section 14): the two letters of the `Y`
ribbons of a strip at one place; the COPY node and the decoders pass nothing. -/
theorem RootTree.passesAt_tree {t : RootTree} {s : MacroState} (good : t.Good T (macroWord s.1)) {v : MacroVertex}
    (hv : v ∈ t.nodes T) {a b : ℕ × ℕ} (h : PassesAt T listOne tsrc s v a b) :
    ∃ g ∈ t.grafts, ∃ l ∈ g.links, ∃ k, a = (l.1, k) ∧ b = (l.2.1, k) ∧ k < (macroWord s.1 l.1).length := by
  obtain ⟨l₀, hl₀⟩ := RootTree.nodes_inl T t v hv
  rcases h with ⟨recipe, hr, -⟩ | ⟨yIn, yOut, k, hkind, rfl, rfl, hk⟩
  · rw [hl₀] at hr
    exact absurd hr (by simp)
  · rcases hkind with ⟨sh, legIn, legOut, rfl⟩ | ⟨gp, -, -, rfl⟩
    · rcases RootTree.mem_nodes T hv with e | ⟨g, hg, l, hl, a', b', e⟩ | ⟨g, hg, e⟩
      · exfalso
        simp only [stripNode, copyNode, Prod.mk.injEq, Sum.inl.injEq] at e
        exact (T.stripDistinct.2 sh).1 e.1
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at e
        obtain ⟨-, -, rfl, -, rfl⟩ := e
        exact ⟨g, hg, l, hl, k, rfl, rfl, hk⟩
      · exfalso
        simp only [stripNode, decoderNode, Prod.mk.injEq, Sum.inl.injEq] at e
        exact T.decoder_ne_strip (good.decoders g hg) sh e.1.symm
    · exfalso
      rcases RootTree.mem_nodes T hv with e | ⟨g, hg, l, hl, a', b', e⟩ | ⟨g, hg, e⟩
      · simp only [hostPassNode, copyNode, Prod.mk.injEq, Sum.inl.injEq] at e
        exact T.hostPassApart.2.1 e.1
      · simp only [hostPassNode, stripNode, Prod.mk.injEq, Sum.inl.injEq] at e
        exact (T.hostPassApart.2.2.2.2.2 g.shore).1 e.1
      · simp only [hostPassNode, decoderNode, Prod.mk.injEq, Sum.inl.injEq] at e
        exact (T.hostPassApart.2.2.2.2.2 t.shore).2.1 (e.1 ▸ good.decoders g hg)

/-- **The contour ports of a root tree are ribbons of the drawing outside the tree.** -/
theorem RootTree.port_mem_names {t : RootTree} {m : Macro} (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) {q : ℕ × Bool} (hq : q ∈ t.ports) : q.1 ∈ m.ribbonNames ∧ q.1 ∉ t.inner := by
  refine ⟨?_, fun hI => RootTree.inner_not_port good q.1 hI (List.mem_map_of_mem hq)⟩
  have hp : q.1 ∈ portList (t.nodes T) := (RootTree.portList_nodes_perm good).mem_iff.mpr
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hq)))
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hp
  obtain ⟨q', hq', e⟩ := List.mem_map.mp hqv
  exact e ▸ wf.ports v (sub.subset hv) q' hq'

variable {T lab listOne tsrc}

/-- **A ribbon of the drawing outside the tree is a ribbon of the retired drawing.** -/
theorem RootTree.mem_retire_names {t : RootTree} {m : Macro} (N chartL ω ℓ : ℕ) {e : ℕ} (he : e ∈ m.ribbonNames)
    (hI : e ∉ t.inner) : e ∈ (t.retire T lab m N chartL ω ℓ).ribbonNames := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  simp only [RootTree.retire, Macro.replaceRegion, Macro.extendWords, Macro.ribbonNames, List.append_nil,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨r, ⟨hr, hI⟩, rfl⟩

variable (T lab listOne tsrc)

/-- **The owner of a retired root tree passes the two letters of every strip of the tree at one place**
(Lemmas 14.34 and 14.37). -/
theorem RootTree.owner_passesAt_strip {t : RootTree} {s : MacroState} (wf : s.1.WellFormed)
    (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ)
    (cups : TreeAddrs.StripCups lab (T.L.strand t.shore) listOne tsrc) {g : GraftedDecoder} (hg : g ∈ t.grafts)
    {l : StripLink} (hl : l ∈ g.links) {k : ℕ} (hk : k < (macroWord s.1 l.1).length) :
    PassesAt T listOne tsrc (T.retireState lab s t N chartL ω ℓ) (t.owner T lab s.1 N chartL ω ℓ) (l.1, k)
      (l.2.1, k) := by
  have hplaces : (t.owner T lab s.1 N chartL ω ℓ).2.flatMap (portPlaces (T.retireState lab s t N chartL ω ℓ)) =
      t.ports.flatMap (wordPlaces (macroWord s.1)) := by
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨hn, hI⟩ := RootTree.port_mem_names T wf good sub hq
    rw [portPlaces_eq_wordPlaces]
    unfold wordPlaces
    rw [show macroWord (T.retireState lab s t N chartL ω ℓ).1 q.1 = macroWord s.1 q.1 from
      RootTree.retire_word T lab wf N chartL ω ℓ hn hI]
  obtain ⟨j₁, j₂, h₁, h₂, hc⟩ := RootTree.owner_conn T lab wf good sub hℓ N chartL ω cups _
    (RootTree.owner_fst T lab s.1 N chartL ω ℓ t) g hg l hl k hk
  exact Or.inl ⟨_, RootTree.owner_fst T lab s.1 N chartL ω ℓ t, j₁, j₂, by rw [hplaces]; exact h₁,
    by rw [hplaces]; exact h₂, hc⟩

/-- **The retirement joins what the tree joined** (Section 14): a chain of passages of old letters through the nodes of
the tree is a chain of passages of the owner. -/
theorem ReplayTable.retireState_localJoins {s : MacroState} {t : RootTree} (rec : WiringWellFormed s.wiring)
    (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ}
    (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) (cups : TreeAddrs.StripCups lab (T.L.strand t.shore) listOne tsrc) :
    LocalJoins T listOne tsrc s (T.retireState lab s t N chartL ω ℓ) [] (t.nodes T) [t.owner T lab s.1 N chartL ω ℓ]
      [] := by
  have h := T.retireState_regionStep lab rec wf good sub N chartL ω ℓ
  intro x y _ _ zx zy hx hy hj
  obtain rfl := moveOrigin_nil hx
  obtain rfl := moveOrigin_nil hy
  refine eqvGen_of_imp ?_ hj
  rintro a b ⟨oa, ob, v, hv, hp⟩
  obtain ⟨g, hg, l, hl, k, rfl, rfl, hk⟩ := RootTree.passesAt_tree T listOne tsrc good hv hp
  have hports := mem_graftPorts_link g.input hl
  have kept : ∀ q ∈ t.ports, ∀ j, OldPlace T s (q.1, j) → OldPlace T (T.retireState lab s t N chartL ω ℓ) (q.1, j) := by
    intro q hq j hold
    obtain ⟨hn, hI⟩ := RootTree.port_mem_names T wf good sub hq
    exact (h.oldPlace_both T (RootTree.mem_retire_names N chartL ω ℓ hn hI) hn j).mpr hold
  have h₁ : (l.1, false) ∈ t.ports := List.mem_flatMap.mpr ⟨g, hg, hports.1⟩
  have h₂ : (l.2.1, true) ∈ t.ports := List.mem_flatMap.mpr ⟨g, hg, hports.2⟩
  exact ⟨kept _ h₁ k oa, kept _ h₂ k ob, _, List.mem_singleton_self _,
    RootTree.owner_passesAt_strip T lab listOne tsrc wf good sub hℓ N chartL ω cups hg hl hk⟩

/-- **The labelled old letters of the retired drawing come from the drawing, with their labels.** -/
theorem ReplayTable.retireState_origins {s : MacroState} {t : RootTree} (rec : WiringWellFormed s.wiring)
    (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) (N chartL ω ℓ : ℕ) :
    OriginsInDrawing T s (T.retireState lab s t N chartL ω ℓ) [] := by
  have h := T.retireState_regionStep lab rec wf good sub N chartL ω ℓ
  refine h.origins_in_drawing T fun x hx hs _ _ => ?_
  exfalso
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
  rcases h.names_sub he with hin | hf
  · exact hs hin
  · exact absurd hf List.not_mem_nil

open Classical in
/-- **The starts of the retired state continue those of the state** (Section 14): a start of a node outside the tree is
a start of the same node, and a start of the owner is a letter of the input of a decoder, leaving it, a start of the
decoder. -/
theorem ReplayTable.retireState_newNodeStarts {s : MacroState} {t : RootTree} (rec : WiringWellFormed s.wiring)
    (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ}
    (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) (cups : TreeAddrs.StripCups lab (T.L.strand t.shore) listOne tsrc)
    (lens : ∀ q ∈ t.ports,
      (replayRecord (startsLabelled s.strands) s.wiring q.1).length = (macroWord s.1 q.1).length) :
    NewNodeStarts T listOne tsrc s (T.retireState lab s t N chartL ω ℓ) := by
  have h := T.retireState_regionStep lab rec wf good sub N chartL ω ℓ
  set s' := T.retireState lab s t N chartL ω ℓ with hs'
  -- the old letters and the labels of the contour ports are kept
  have keptPlace : ∀ x ∈ drawingPositions s'.1, x.1 ∈ s.1.ribbonNames →
      (OldPlace T s' x ↔ OldPlace T s x) ∧ positionLabel s' x = positionLabel s x := fun x hx hs =>
    ⟨(h.position_kept T hx hs).2.1, (h.position_kept T hx hs).2.2.1⟩
  have hwords : ∀ q ∈ t.ports, macroWord s'.1 q.1 = macroWord s.1 q.1 := fun q hq =>
    RootTree.retire_word T lab wf N chartL ω ℓ (RootTree.port_mem_names T wf good sub hq).1
      (RootTree.port_mem_names T wf good sub hq).2
  refine ⟨some, fun x hx y hy => ?_, fun x _ x' _ y h₁ h₂ => (Option.some.inj h₁).trans (Option.some.inj h₂).symm,
    fun x _ hnone => absurd hnone (by simp)⟩
  obtain rfl := Option.some.inj hy
  obtain ⟨hxs, hold⟩ := List.mem_filter.mp hx
  have hold' : OldPlace T s' x := of_decide_eq_true hold
  rw [nodeStartPlaces_eq] at hxs
  obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hxs
  -- the place lies on a ribbon of both drawings
  obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hxu
  obtain ⟨hx1, hx2⟩ := mem_portPlaces hxq
  have hxn' : x.1 ∈ s'.1.ribbonNames := hx1 ▸ h.wf'.ports u hu q hq
  have hxd : x ∈ drawingPositions s'.1 := by
    rw [← Prod.mk.eta (p := x)]
    exact mem_drawingPositions hxn' (hx1 ▸ hx2)
  have hxn : x.1 ∈ s.1.ribbonNames := by
    rcases h.names_sub hxn' with hin | hf
    · exact hin
    · exact absurd hf List.not_mem_nil
  obtain ⟨hOld, hLab⟩ := keptPlace x hxd hxn
  refine ⟨List.mem_filter.mpr ⟨?_, decide_eq_true (hOld.mp hold')⟩, hLab⟩
  rw [nodeStartPlaces_eq]
  rw [h.nodes_eq, List.mem_append] at hu
  rcases hu with hu | hu
  · -- a node outside the tree
    have huS : u ∈ s.1.2.2 := (eraseAll_sublist' _ _).subset hu
    have huS' : u ∈ s'.1.2.2 := by rw [h.nodes_eq]; exact List.mem_append_left _ hu
    rw [h.nodeStartsAt_kept T listOne tsrc huS huS'] at hxu
    exact List.mem_flatMap.mpr ⟨u, huS, hxu⟩
  · -- the owner: a letter of the input of a decoder, leaving it
    obtain rfl := List.mem_singleton.mp hu
    have hr := RootTree.owner_fst T lab s.1 N chartL ω ℓ t
    simp only [nodeStartsAt, hr] at hxu
    obtain ⟨jj, hjj, hjx⟩ := List.mem_filterMap.mp hxu
    obtain ⟨hjr, hcond⟩ := List.mem_filter.mp hjj
    have hcond' := of_decide_eq_true hcond
    obtain ⟨hdir, hnone⟩ := hcond'
    have hplaces : (t.owner T lab s.1 N chartL ω ℓ).2.flatMap (portPlaces s') =
        t.ports.flatMap (wordPlaces (macroWord s.1)) := by
      refine List.flatMap_congr fun q hq => ?_
      rw [portPlaces_eq_wordPlaces]
      unfold wordPlaces
      rw [hwords q hq]
    have hjlt : jj < (t.ports.flatMap (wordPlaces (macroWord s.1))).length := by
      rw [← hplaces]
      exact List.mem_range.mp hjr
    rcases RootTree.owner_starts T lab wf good sub hℓ N chartL ω cups _ hr jj hjlt with
      ⟨j', hj', hne, hc⟩ | ⟨g, hg, kk, hkk, hidx⟩
    · exact absurd hc (hnone j' (by rw [hplaces]; exact hj') hne)
    · -- the place and the label at the input of the decoder
      have hlenP : ∀ q ∈ t.ports, (portPlaces s' q).length = (macroWord s.1 q.1).length := fun q hq => by
        rw [portPlaces_eq_wordPlaces, length_wordPlaces, hwords q hq]
      have hlenL : ∀ q ∈ t.ports, (portLabels s' q).length = (macroWord s.1 q.1).length := fun q hq => by
        change (portLabels s q).length = _
        unfold portLabels
        split_ifs
        · simp [dualLabels, lens q hq]
        · simp [lens q hq]
      have hx' : (portPlaces s' (g.input, false))[kk]? = some x := by
        rw [← hidx (portPlaces s') hlenP]
        exact hjx
      have hdirx : ((portLabels s' (g.input, false))[kk]?.map fun z => z.2.2) = some true := by
        rw [← hidx (portLabels s') hlenL]
        exact hdir
      have hxkk : x = (g.input, kk) := by
        rw [portPlaces_eq_wordPlaces, getElem?_wordPlaces_false _ _
          (by rw [hwords _ (List.mem_flatMap.mpr ⟨g, hg, mem_graftPorts_input g.input g.links⟩)]; exact hkk)] at hx'
        exact (Option.some.inj hx').symm
      subst hxkk
      -- a start of the decoder of the graft
      have hdec : decoderNode g.decoder g.input (linkEnd g.root g.links) ∈ s.1.2.2 :=
        sub.subset (RootTree.decoderNode_mem T hg)
      refine List.mem_flatMap.mpr ⟨_, hdec, ?_⟩
      have hl : g.decoder ≠ T.hostPass ∧ g.decoder ≠ T.strip false ∧ g.decoder ≠ T.strip true :=
        ⟨fun e => (T.hostPassApart.2.2.2.2.2 t.shore).2.1 (e ▸ good.decoders g hg),
          T.decoder_ne_strip (good.decoders g hg) false, T.decoder_ne_strip (good.decoders g hg) true⟩
      simp only [nodeStartsAt, decoderNode, hl, or_self, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨(g.input, false), List.mem_cons_self, List.mem_filterMap.mpr ?_⟩
      change ((portLabels s (g.input, false))[kk]?.map fun z => z.2.2) = some true at hdirx
      obtain ⟨z, hz, hzdir⟩ : ∃ z, (portLabels s (g.input, false))[kk]? = some z ∧ z.2.2 = true := by
        cases hzz : (portLabels s (g.input, false))[kk]? with
        | none => simp [hzz] at hdirx
        | some z => exact ⟨z, rfl, by simpa [hzz] using hdirx⟩
      have hpl : (portPlaces s (g.input, false))[kk]? = some (g.input, kk) := by
        rw [portPlaces_eq_wordPlaces]
        exact getElem?_wordPlaces_false _ _ hkk
      refine ⟨((g.input, kk), z), List.mem_iff_getElem?.mpr ⟨kk, List.getElem?_zip_eq_some.mpr ⟨hpl, hz⟩⟩, ?_⟩
      simp [hzdir]

/-- **The retirement keeps the labels** (Section 14): it is a step in region form whose new region joins what
the old one joined, whose labelled old letters come from the drawing and whose node starts continue those of the state;
it keeps the equal replays of the strips. -/
theorem ReplayTable.retireState_labels {s : MacroState} {t : RootTree} (rec : WiringWellFormed s.wiring)
    (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ}
    (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) (cups : TreeAddrs.StripCups lab (T.L.strand t.shore) listOne tsrc)
    (lens : ∀ q ∈ t.ports,
      (replayRecord (startsLabelled s.strands) s.wiring q.1).length = (macroWord s.1 q.1).length) :
    RegionStep s (T.retireState lab s t N chartL ω ℓ) [] (islandProgramE s.1.address s.1.1.length N ℓ t)
        (t.nodes T) [t.owner T lab s.1 N chartL ω ℓ] t.inner [] ∧
      LocalJoins T listOne tsrc s (T.retireState lab s t N chartL ω ℓ) [] (t.nodes T)
        [t.owner T lab s.1 N chartL ω ℓ] [] ∧
      OriginsInDrawing T s (T.retireState lab s t N chartL ω ℓ) [] ∧
      NewNodeStarts T listOne tsrc s (T.retireState lab s t N chartL ω ℓ) ∧
      (StripLabels T s → StripLabels T (T.retireState lab s t N chartL ω ℓ)) :=
  ⟨T.retireState_regionStep lab rec wf good sub N chartL ω ℓ,
    T.retireState_localJoins lab listOne tsrc rec wf good sub hℓ N chartL ω cups,
    T.retireState_origins lab rec wf good sub N chartL ω ℓ,
    T.retireState_newNodeStarts lab listOne tsrc rec wf good sub hℓ N chartL ω cups lens,
    T.retireState_stripLabels lab rec wf good sub N chartL ω ℓ⟩

end Retire

end SymPlGH.Record.Direct
