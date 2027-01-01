module

public import SymPlGH.Even.Direct.SlideStepLabels
public import SymPlGH.Even.Direct.Leaf.LeafPetalDesign

/-!
# The labels through the graft of a leaf after the corner of `A`

Lemmas 14.9 and 14.23. The graft of a leaf after the corner of
`A` (`ReplayTable.graftAfter`) is a step in region form: it replaces the COPY node, the strip and the corner of `A` and
the leaf, gives the COPY node of `A` the new leg `g` and the leaf one more strip `y₁ → ym` at the end of its chain onto
`g`; the strip of `A` now reads `ym`, and the continuation of the word of `y₁` onto `ym` carries its labels.

The items of the step (`ReplayTable.graftAfter_labels`) are those of the region step of a plane slide after the corner
of `A` (`ReplayTable.slideAfterRegion_labels`) without the corner of `B`:
* it is a step in region form (`ReplayTable.graftAfter_step`);
* the new region joins what the old one joined (`ReplayTable.graftAfter_joins`): the strip of `A` joined the letters of
  `y₁` and `y₂`, the new strip of the leaf and the strip of `A` join them through `ym`, and the strips of the leaf stay;
* the letters of `ym` come from those of `y₁` with their labels (`ReplayTable.graftAfter_origins`);
* the new nodes start no strand at an old letter (`ReplayTable.graftAfter_starts`): the new COPY node and the corner
  read strand and host letters only;
* the two new strips carry equal replays (`ReplayTable.graftAfter_strips`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The nodes of the region of a graft of a leaf after the corner of `A`. -/
theorem mem_graftAfterOld {s₀ : Bool} {f : FringeLeaf} {ℓA nA y₁ y₂ hin hmid : ℕ} {others : List ℕ}
    {v : MacroVertex} :
    v ∈ T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others ↔
      v = copyNode T.L (nA :: others) ∨ v = stripNode (T.strip s₀) ℓA y₁ y₂ nA ∨
        v = cornerNode (T.L.corner s₀) ℓA hin hmid ∨
        v = decoderNode f.decoder f.input f.leg ∨ v ∈ linkNodes (T.strip f.shore) f.leg f.links ∨
        v = cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut := by
  simp only [graftAfterOld, FringeLeaf.nodes, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false]

/-- The nodes written by a graft of a leaf after the corner of `A`, one by one. -/
theorem mem_graftAfterNew {s₀ : Bool} {f : FringeLeaf} {ℓA nA y₁ y₂ ym hin hout g : ℕ} {others : List ℕ}
    {v : MacroVertex} :
    v ∈ T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others ↔
      v = copyNode T.L (nA :: g :: others) ∨ v = stripNode (T.strip s₀) ℓA ym y₂ nA ∨
        v = cornerNode (T.L.corner s₀) ℓA hin hout ∨ v = decoderNode f.decoder f.input f.leg ∨
        v ∈ linkNodes (T.strip f.shore) f.leg f.links ∨
        v = stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g := by
  simp only [graftAfterNew, graftNodes, linkNodes_append_single, List.mem_cons, List.mem_append,
    List.mem_singleton, List.not_mem_nil, or_false]

/-- **The graft of a leaf after the corner of `A` is a step in region form** (Section 14): the leaf, the COPY
node, the strip and the corner of `A` replaced, the legs of the region written again at their addresses, the cut piece
`ym` new at the address of `y₁`, with the continuation of the word of `y₁` onto `ym`. -/
theorem graftAfter_step (s : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ) (wf : s.1.WellFormed)
    (sub : (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others).Subperm s.1.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames)
    (wℓ : macroWord s.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord s.1 nA = [(T.L.strand s₀,false)])
    (whin : macroWord s.1 hin = [(T.L.host,false)]) (whmid : macroWord s.1 hmid = [(T.L.host,false)])
    (whout : macroWord s.1 hout = [(T.L.host,false)])
    (wy₁ : macroWord s.1 y₁ = W) (wy₂ : macroWord s.1 y₂ = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord s.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord s.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (s.wiring ++ slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)) :
    RegionStep s (s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others)
      (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g) := by
  set R := T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others with hR
  set R' := T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others with hR'
  set legs := linkLegs f.leg f.links with hlegs
  set I := nA :: ℓA :: hmid :: legs with hI
  set fr := graftFresh s.1 f nA ℓA ym y₁ g with hfr
  set n := (macroWord s.1 y₁).length with hn
  set E := slideEvents (fun e => (macroWord s.1 e).length) y₁ ym with hEdef
  set s' := s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others) E with hs'
  have hE : E = [(WiringEvent.continuation, [(y₁, 0, n), (ym, 0, n)])] := rfl
  -- distinct names
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  obtain ⟨-, wf'⟩ := T.macroDenote_graftAfter s.1 wf s₀ f hs ℓA nA y₁ y₂ ym hin hmid hout g W others sub fin fout nd
    othersOut ymNew gNew wℓ wn whin whmid whout wy₁ wy₂ oldW member flags chain oldInput
  have names : fr.map Prod.fst = nA :: ℓA :: ym :: (legs ++ [g]) := by rw [hfr, graftFresh_names]
  have hv : ∀ v ∈ R, v ∈ s.1.2.2 := fun v hv => sub.subset hv
  have port_in : ∀ v ∈ R, ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames := fun v hv' q hq => wf.ports v (hv v hv') q hq
  -- the nodes of the region and of the new region
  set vC := copyNode T.L (nA :: others) with hvC
  set vA := stripNode (T.strip s₀) ℓA y₁ y₂ nA with hvA
  set vH := cornerNode (T.L.corner s₀) ℓA hin hmid with hvH
  set vD := decoderNode f.decoder f.input f.leg with hvD
  set vK := cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut with hvK
  set vC' := copyNode T.L (nA :: g :: others) with hvC'
  set vA' := stripNode (T.strip s₀) ℓA ym y₂ nA with hvA'
  set vH' := cornerNode (T.L.corner s₀) ℓA hin hout with hvH'
  set vN := stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g with hvN
  set strips := linkNodes (T.strip f.shore) f.leg f.links with hstrips
  have mem_r : ∀ v, v = vC ∨ v = vA ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK → v ∈ R :=
    fun v hv' => T.mem_graftAfterOld.mpr hv'
  have memR' : ∀ v, v = vC' ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN → v ∈ R' :=
    fun v hv' => T.mem_graftAfterNew.mpr hv'
  have casesR : ∀ v ∈ R, v = vC ∨ v = vA ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK :=
    fun v hv' => T.mem_graftAfterOld.mp hv'
  -- the names
  have endLeg : linkEnd f.leg f.links ∈ legs := linkEnd_mem _ _
  have dist := sub' [ym, nA, ℓA, g] fun x => by
    simp only [List.count_cons, List.count_append, List.count_nil]
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at dist
  obtain ⟨⟨ymnA, ymℓA, ymg⟩, -, -, -⟩ := dist
  have ymLegs : ym ∉ legs := fun h => by
    have := sub' (ym :: legs) fun x => by
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    exact (List.nodup_cons.mp this).1 h
  -- the region facts
  set Bd := others ++ (y₁ :: y₂ :: hin :: hout :: leafOld f) with hBd
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have portsR : (portList R).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR, graftAfterOld, portList_cons, portList_cons, portList_cons]
    simp only [ports_copyNode, stripNode, cornerNode, List.map_cons, List.map_nil, portList, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil, fin, fout, hI, hBd,
      leafOldEq, hlegs] at c ⊢
    omega
  have ndI : I.Nodup := sub' _ fun x => by simp only [hI, List.count_cons, List.count_append, List.count_nil]; omega
  have IBd : ∀ x ∈ I, x ∉ Bd := by
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [hI, List.mem_cons] at hx
        simp only [List.mem_cons, List.mem_append]
        rcases hx with h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI, List.count_cons, List.count_append, List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have twice : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x, List.count_append, List.count_append, List.count_eq_one_of_mem ndI hx,
      List.count_eq_zero_of_not_mem (IBd x hx)]
  have outsE : ∀ e, e ≠ ym → ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e := by
    intro e he ev hev iv hiv
    rw [hE, List.mem_singleton] at hev
    subst hev
    simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
    rw [hiv]
    exact fun h => he h.symm
  exact {
    drawing := by rw [Macro.extendWords_nil]; rfl
    strands := rfl
    wiring := rfl
    record := rec
    once := by rw [hE]; exact writesOnce_continuation _ _ _
    wf := wf
    wf' := wf'
    nodes := hv
    outside := fun v hvs hvR q hq hqI =>
      eraseAll_away s.1 wf R sub q.1 (twice q.1 hqI) v (mem_eraseAll_keep _ _ hvs hvR) (List.mem_map_of_mem hq)
    outputs := fun ev hev iv hiv _ => by
      rw [hE, List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
      rw [hiv, names]
      simp
    inputs := fun ev hev iv hiv => by
      rw [hE, List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
      exact Or.inr (Or.inl ⟨vA, mem_r _ (by simp), (y₁, false), by simp [hvA, stripNode], by rw [hiv]⟩)
    ports := fun v hvR q hq hqI => by
      rcases casesR v hvR with rfl | rfl | rfl | rfl | hvs | rfl
      · simp only [hvC, copyNode, List.mem_map, List.mem_cons] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        rcases hx with rfl | hx
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vC', memR' _ (by simp), by simp [hvC', copyNode, hx]⟩
      · simp only [hvA, stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vN, memR' _ (by simp), by simp [hvN, stripNode]⟩
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vA', memR' _ (by simp), by simp [hvA', stripNode]⟩
      · simp only [hvH, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vH', memR' _ (by simp), by simp [hvH', cornerNode]⟩
        · exact absurd (by simp [hI]) hqI
      · exact ⟨vD, memR' _ (by simp), hq⟩
      · exact ⟨v, memR' _ (by simp [hvs]), hq⟩
      · simp only [hvK, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (by simp [hI, endLeg]) hqI
        · exact absurd (by simp [hI, fin]) hqI
        · exact ⟨vH', memR' _ (by simp), by simp [hvH', cornerNode, fout]⟩
    new := fun r hr => by
      simp only [hfr, graftFresh, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_map,
        List.not_mem_nil, or_false] at hr
      rcases hr with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | rfl
      · exact Or.inr ⟨rfl, outsE nA (Ne.symm ymnA)⟩
      · exact Or.inr ⟨rfl, outsE ℓA (Ne.symm ymℓA)⟩
      · exact Or.inl ymNew
      · exact Or.inr ⟨rfl, outsE e fun h => ymLegs (h ▸ he)⟩
      · exact Or.inl gNew }

section RegionItems

variable {s s' : MacroState} {s₀ : Bool} {f : FringeLeaf} {ℓA nA y₁ y₂ ym hin hmid hout g : ℕ} {others : List ℕ}

/-- The nodes written by a graft after the corner of `A` are coupons. -/
theorem graftAfterNew_coupons :
    ∀ v ∈ T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others, ∃ l, v.1 = .inl l := by
  intro v hv
  rcases T.mem_graftAfterNew.mp hv with rfl | rfl | rfl | rfl | hl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, linkNodes_label _ _ _ v hl⟩
  · exact ⟨_, rfl⟩

/-- The cut piece `ym` of a graft after the corner of `A` has the word of `y₁` after the step. -/
theorem graftAfter_ym
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g))
    (ymNew : ym ∉ s.1.ribbonNames) : macroWord s'.1 ym = macroWord s.1 y₁ := by
  have := h.fresh_word (e := ym) (a := s.1.address y₁) (by simp [graftFresh]) ymNew
  rw [List.append_nil] at this
  exact this

/-- **The new region of a graft after the corner of `A` joins what the old one joined** (Section 14): the strip of `A`
joined the letters of `y₁` and `y₂`; the new strip of the leaf joins those of `y₁` and `ym`, the strip of `A` those of
`ym` and `y₂`; the strips of the leaf stay, and the other nodes of the region pass no letter. The letters of `ym` are
joined to their origins on `y₁` by the new strip of the leaf. -/
theorem graftAfter_joins
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g))
    (ymNew : ym ∉ s.1.ribbonNames) :
    LocalJoins T listOne tsrc s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (graftFresh s.1 f nA ℓA ym y₁ g) := by
  set R := T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others with hR
  set R' := T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others with hR'
  set n := (macroWord s.1 y₁).length with hn
  have hE : slideEvents (fun e => (macroWord s.1 e).length) y₁ ym =
      [(WiringEvent.continuation, [(y₁, 0, n), (ym, 0, n)])] := rfl
  set vC := copyNode T.L (nA :: others) with hvC
  set vA := stripNode (T.strip s₀) ℓA y₁ y₂ nA with hvA
  set vH := cornerNode (T.L.corner s₀) ℓA hin hmid with hvH
  set vD := decoderNode f.decoder f.input f.leg with hvD
  set vK := cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut with hvK
  set vC' := copyNode T.L (nA :: g :: others) with hvC'
  set vA' := stripNode (T.strip s₀) ℓA ym y₂ nA with hvA'
  set vH' := cornerNode (T.L.corner s₀) ℓA hin hout with hvH'
  set vN := stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g with hvN
  set strips := linkNodes (T.strip f.shore) f.leg f.links with hstrips
  have memR' : ∀ v, v = vC' ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN → v ∈ R' :=
    fun v hv' => T.mem_graftAfterNew.mpr hv'
  have casesR : ∀ v ∈ R, v = vC ∨ v = vA ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK :=
    fun v hv' => T.mem_graftAfterOld.mp hv'
  -- the words of the new drawing
  have vAs : vA ∈ s.1.2.2 := h.nodes vA (T.mem_graftAfterOld.mpr (Or.inr (Or.inl rfl)))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports vA vAs (y₁, false) (by simp [hvA, stripNode])
  have yS₂ : y₂ ∈ s.1.ribbonNames := h.wf.ports vA vAs (y₂, true) (by simp [hvA, stripNode])
  have y₁ym : y₁ ≠ ym := fun e => ymNew (e ▸ yS₁)
  have inS' : ∀ v ∈ R', v ∈ s'.1.2.2 := fun v hv' => by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
  have portS' : ∀ v ∈ R', ∀ q ∈ v.2, q.1 ∈ s'.1.ribbonNames := fun v hv' q hq => h.wf'.ports v (inS' v hv') q hq
  have wordPort : ∀ v ∈ R', ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames → macroWord s'.1 q.1 = macroWord s.1 q.1 :=
    fun v hv' q hq hqs => (h.both_ribbon (portS' v hv' q hq) hqs).1
  have wym : macroWord s'.1 ym = macroWord s.1 y₁ := T.graftAfter_ym h ymNew
  have wy₁' : macroWord s'.1 y₁ = macroWord s.1 y₁ :=
    wordPort vN (memR' _ (by simp)) (y₁, false) (by simp [hvN, stripNode]) yS₁
  have wy₂' : macroWord s'.1 y₂ = macroWord s.1 y₂ :=
    wordPort vA' (memR' _ (by simp)) (y₂, true) (by simp [hvA', stripNode]) yS₂
  have oldYm : ∀ i, OldPlace T s' (ym, i) ↔ OldPlace T s (y₁, i) := fun i => by
    unfold OldPlace
    rw [show (ym, i).1 = ym from rfl, wym]
  have oldY₁ : ∀ i, OldPlace T s' (y₁, i) ↔ OldPlace T s (y₁, i) := fun i => by
    unfold OldPlace
    rw [show (y₁, i).1 = y₁ from rfl, wy₁']
  have oldY₂ : ∀ i, OldPlace T s' (y₂, i) ↔ OldPlace T s (y₂, i) := fun i => by
    unfold OldPlace
    rw [show (y₂, i).1 = y₂ from rfl, wy₂']
  -- the new strip of the leaf joins `y₁` and `ym`, the strip of `A` joins `ym` and `y₂`
  have passN : ∀ i < n, PassesAt T listOne tsrc s' vN (y₁, i) (ym, i) := fun i hi =>
    passesAt_strip T listOne tsrc s' f.shore (linkEnd f.leg f.links) y₁ ym g (by rw [wy₁']; exact hi)
  have passA' : ∀ i < n, PassesAt T listOne tsrc s' vA' (ym, i) (y₂, i) := fun i hi =>
    passesAt_strip T listOne tsrc s' s₀ ℓA ym y₂ nA (by rw [wym]; exact hi)
  -- the letters joined by a node of a strip or a host passage are at its ports
  have passPorts : ∀ (v : MacroVertex) (l : ℕ), v.1 = .inl l → ∀ a b, PassesAt T listOne tsrc s v a b →
      (a.1, false) ∈ v.2 ∧ (b.1, true) ∈ v.2 := by
    intro v l hl a b hp
    rcases hp with ⟨recipe, hrec, -⟩ | ⟨yIn, yOut, k, hvk, rfl, rfl, -⟩
    · rw [hl] at hrec
      cases hrec
    · rcases hvk with ⟨sh, legIn, legOut, rfl⟩ | ⟨g', rfl, rfl, rfl⟩
      · exact ⟨by simp [stripNode], by simp [stripNode]⟩
      · exact ⟨by simp [hostPassNode], by simp [hostPassNode]⟩
  have unflagged : ∀ v, (v = vC ∨ v = vH ∨ v = vD ∨ v = vK) → ∀ a b,
      ¬ PassesAt T listOne tsrc s v a b := by
    intro v hv' a b
    rcases hv' with rfl | rfl | rfl | rfl
    · exact not_passesAt_of_unflagged T listOne tsrc (l := T.L.copy) rfl (fun q hq => by
        simp only [hvC, copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) a b
    · exact not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [hvH, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) a b
    · exact not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [hvD, decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl) a b
    · exact not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [hvK, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) a b
  refine localJoins_of_rep T listOne tsrc id (fun x hxR z hz => ?_) (fun a b oa ob hab => ?_)
  · -- every letter of the new region is joined to its origin
    rw [hE, moveOrigin_continuation y₁ym] at hz
    rcases hz with ⟨-, rfl⟩ | ⟨h₁, h₂, rfl⟩
    · exact Relation.EqvGen.refl _
    · obtain ⟨x₁, x₂⟩ := x
      simp only at h₁ h₂
      rw [h₁] at hxR ⊢
      have o₁ : OldPlace T s' (ym, x₂) := hxR.2.1
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(oldY₁ x₂).mpr ((oldYm x₂).mp o₁), o₁,
        vN, memR' _ (by simp), passN x₂ h₂⟩)
  · -- the passages of the region are joined through the new region
    obtain ⟨v, hvR, hp⟩ := hab
    rcases casesR v hvR with rfl | rfl | rfl | rfl | hvs | rfl
    · exact absurd hp (unflagged _ (Or.inl rfl) a b)
    · rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, hk⟩
      · simp [hvA, stripNode] at hrec
      · rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
        · simp only [hvA, stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
          obtain ⟨-, -, e₃, -, e₅⟩ := hst
          subst e₃
          subst e₅
          have hk' : k < n := hk
          exact Relation.EqvGen.trans _ (ym, k) _
            (Relation.EqvGen.rel _ _ ⟨(oldY₁ k).mpr oa, (oldYm k).mpr oa, vN, memR' _ (by simp), passN k hk'⟩)
            (Relation.EqvGen.rel _ _ ⟨(oldYm k).mpr oa, (oldY₂ k).mpr ob, vA', memR' _ (by simp), passA' k hk'⟩)
        · simp [hvA, stripNode, hostPassNode] at hg'
    · exact absurd hp (unflagged _ (Or.inr (Or.inl rfl)) a b)
    · exact absurd hp (unflagged _ (Or.inr (Or.inr (Or.inl rfl))) a b)
    · -- a strip of the leaf stays
      have hlab : v.1 = .inl (T.strip f.shore) := linkNodes_label _ _ _ v hvs
      have hvR' : v ∈ R' := memR' _ (by simp [hvs])
      have vs : v ∈ s.1.2.2 := h.nodes v hvR
      obtain ⟨pa, pb⟩ := passPorts v _ hlab a b hp
      have hw : ∀ q ∈ v.2, macroWord s'.1 q.1 = macroWord s.1 q.1 := fun q hq =>
        wordPort v hvR' q hq (h.wf.ports v vs q hq)
      refine Relation.EqvGen.rel _ _ ⟨?_, ?_, v, hvR', (passesAt_congr T listOne tsrc hw
        (fun recipe hrec => by rw [hlab] at hrec; cases hrec) a b).mpr hp⟩
      · obtain ⟨a₁, a₂⟩ := a
        exact (h.oldPlace_both T (portS' v hvR' _ pa) (h.wf.ports v vs _ pa) a₂).mpr oa
      · obtain ⟨b₁, b₂⟩ := b
        exact (h.oldPlace_both T (portS' v hvR' _ pb) (h.wf.ports v vs _ pb) b₂).mpr ob
    · exact absurd hp (unflagged _ (Or.inr (Or.inr (Or.inr rfl))) a b)

/-- **The labelled old letters after a graft after the corner of `A` come from the drawing, with their labels**
(Section 14): the letters of `ym` from those of `y₁` by the continuation; the internal ribbons written again are ribbons
of the drawing, and `g` carries no old letter. -/
theorem graftAfter_origins
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g))
    (ymNew : ym ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames)
    (wleg : macroWord s.1 f.leg = [(T.L.strand f.shore,false)])
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y₁).length ≤ (macroWord s.1 y₁).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) :
    OriginsInDrawing T s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) := by
  set n := (macroWord s.1 y₁).length with hn
  have hE : slideEvents (fun e => (macroWord s.1 e).length) y₁ ym =
      [(WiringEvent.continuation, [(y₁, 0, n), (ym, 0, n)])] := rfl
  have vCs := h.nodes _ (T.mem_graftAfterOld.mpr (Or.inl rfl))
  have vAs := h.nodes _ (T.mem_graftAfterOld.mpr (Or.inr (Or.inl rfl)))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have y₁ym : y₁ ≠ ym := fun e => ymNew (e ▸ yS₁)
  -- the words of the new ribbons
  have fresh : ∀ e a, (e, a) ∈ graftFresh s.1 f nA ℓA ym y₁ g → e ∉ s.1.ribbonNames →
      macroWord s'.1 e = s.1.1.word a := fun e a hm hns => by
    have := h.fresh_word hm hns
    rw [List.append_nil] at this
    exact this
  have wym : macroWord s'.1 ym = macroWord s.1 y₁ := fresh ym (s.1.address y₁) (by simp [graftFresh]) ymNew
  have wg : macroWord s'.1 g = macroWord s.1 f.leg := fresh g (s.1.address f.leg) (by simp [graftFresh]) gNew
  -- the replay of the new record writes the labels of `y₁` onto `ym`
  have label : ∀ j, positionLabel s' (ym, j) = positionLabel s (y₁, j) := by
    intro j
    show ((replayRecord (startsLabelled s'.strands) s'.wiring ym)[j]?).map Prod.snd =
      ((replayRecord (startsLabelled s.strands) s.wiring y₁)[j]?).map Prod.snd
    rw [h.replay_continued hlen y₁ym hfresh]
  -- the internal ribbons written again are ribbons of the drawing
  have legS : ∀ e ∈ linkLegs f.leg f.links, e ∈ s.1.ribbonNames := by
    intro e he
    have hp := leafRibbons_ports T f e (by simp [leafRibbons, he])
    obtain ⟨v, hv', hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
    exact h.wf.ports v (h.nodes v (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ hv')) q hq'
  have names : (graftFresh s.1 f nA ℓA ym y₁ g).map Prod.fst = nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g]) :=
    graftFresh_names _ _ _ _ _ _ _
  refine h.origins_in_drawing T fun x hx hs' old _ => ?_
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
  have hf := (h.names_sub he).resolve_left hs'
  rw [names] at hf
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hf
  obtain ⟨a, ha, hold⟩ := old
  simp only at hs' ha
  rcases hf with rfl | rfl | rfl | hl | rfl
  · exact absurd (h.wf.ports _ vCs (_, false) (by simp [copyNode])) hs'
  · exact absurd (h.wf.ports _ vAs (_, false) (by simp [stripNode])) hs'
  · have hjn : j < n := by
      have := List.mem_range.mp hjr
      rw [wym] at this
      exact this
    refine ⟨(y₁, j), ?_, mem_drawingPositions yS₁ hjn, ⟨a, by rw [← wym]; exact ha, hold⟩, label j⟩
    rw [hE]
    exact (moveOrigin_continuation y₁ym).mpr (Or.inr ⟨rfl, hjn, rfl⟩)
  · exact absurd (legS _ hl) hs'
  · rw [wg, wleg] at ha
    rw [List.mem_singleton.mp (List.mem_of_getElem? ha)] at hold
    exact absurd hold (T.strand_not_old f.shore)

/-- **The new nodes of a graft after the corner of `A` start no strand at an old letter** (Section 14): the strips are
passages, and the new COPY node and the corner read strand and host letters only. -/
theorem graftAfter_starts
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g))
    (gNew : g ∉ s.1.ribbonNames) (fout : f.hostOut = hout)
    (wℓ : macroWord s.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord s.1 nA = [(T.L.strand s₀,false)])
    (wO : ∀ o ∈ others, macroWord s.1 o = [(T.L.strand s₀,false)])
    (whin : macroWord s.1 hin = [(T.L.host,false)]) (whout : macroWord s.1 hout = [(T.L.host,false)])
    (wleg : macroWord s.1 f.leg = [(T.L.strand f.shore,false)]) :
    NewNodeStarts T listOne tsrc s s' := by
  set R := T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others with hR
  set R' := T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others with hR'
  set vC := copyNode T.L (nA :: others) with hvC
  set vA := stripNode (T.strip s₀) ℓA y₁ y₂ nA with hvA
  set vH := cornerNode (T.L.corner s₀) ℓA hin hmid with hvH
  set vD := decoderNode f.decoder f.input f.leg with hvD
  set vK := cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut with hvK
  set vC' := copyNode T.L (nA :: g :: others) with hvC'
  set vA' := stripNode (T.strip s₀) ℓA ym y₂ nA with hvA'
  set vH' := cornerNode (T.L.corner s₀) ℓA hin hout with hvH'
  set vN := stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g with hvN
  set strips := linkNodes (T.strip f.shore) f.leg f.links with hstrips
  have mem_r : ∀ v, v = vC ∨ v = vA ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK → v ∈ R :=
    fun v hv' => T.mem_graftAfterOld.mpr hv'
  have memR' : ∀ v, v = vC' ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN → v ∈ R' :=
    fun v hv' => T.mem_graftAfterNew.mpr hv'
  have casesR' : ∀ v ∈ R', v = vC' ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN :=
    fun v hv' => T.mem_graftAfterNew.mp hv'
  have port_in : ∀ v ∈ R, ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames := fun v hv' q hq => h.wf.ports v (h.nodes v hv') q hq
  have inS' : ∀ v ∈ R', v ∈ s'.1.2.2 := fun v hv' => by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
  have wordPort : ∀ v ∈ R', ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames → macroWord s'.1 q.1 = macroWord s.1 q.1 :=
    fun v hv' q hq hqs => (h.both_ribbon (h.wf'.ports v (inS' v hv') q hq) hqs).1
  have wg : macroWord s'.1 g = macroWord s.1 f.leg := by
    have := h.fresh_word (e := g) (a := s.1.address f.leg) (by simp [graftFresh]) gNew
    rw [List.append_nil] at this
    exact this
  have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
  have strandOld := T.strand_not_old s₀
  have physWord : ∀ e, macroWord s.1 e = [(T.L.host,false)] ∨ macroWord s.1 e = [(T.L.strand s₀,false)] →
      ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters := by
    intro e he a ha
    rcases he with he | he <;> rw [he, List.mem_singleton] at ha <;> rw [ha]
    · exact hostOld
    · exact strandOld
  refine h.newNodeStarts T listOne tsrc (fun _ => none) (fun _ _ _ _ _ _ _ hy => by simp at hy)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hy _ => by simp at hy) fun v hv' hvs x hx old _ => ?_
  exfalso
  have noOldAt : ∀ (ports : List (ℕ × Bool)), (∀ q ∈ ports, ∀ a ∈ macroWord s'.1 q.1, a.1 ∉ T.oldLetters) →
      v.2 = ports → False := fun ports hp hvp =>
    not_oldPlace_of_ports T listOne tsrc (fun q hq => hp q (hvp ▸ hq)) hx old
  rcases casesR' v hv' with rfl | rfl | rfl | rfl | hst | rfl
  · refine noOldAt _ (fun q hq a ha => ?_) rfl
    simp only [hvC', copyNode, List.mem_map, List.mem_cons] at hq
    obtain ⟨x, hx', rfl⟩ := hq
    rcases hx' with rfl | rfl | hxo
    · rw [wordPort vC' (memR' _ (by simp)) _ (by simp [hvC', copyNode])
        (port_in vC (mem_r _ (by simp)) (_, false) (by simp [hvC, copyNode]))] at ha
      exact physWord _ (Or.inr wn) a ha
    · simp only at ha
      rw [wg, wleg, List.mem_singleton] at ha
      rw [ha]
      exact T.strand_not_old f.shore
    · rw [wordPort vC' (memR' _ (by simp)) _ (by simp [hvC', copyNode, hxo])
        (port_in vC (mem_r _ (by simp)) (_, false) (by simp [hvC, copyNode, hxo]))] at ha
      exact physWord _ (Or.inr (wO _ hxo)) a ha
  · rw [nodeStartsAt_passage T listOne tsrc s' (l := T.strip s₀) rfl (Or.inr (by cases s₀ <;> simp))] at hx
    exact absurd hx List.not_mem_nil
  · refine noOldAt _ (fun q hq a ha => ?_) rfl
    simp only [hvH', cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [wordPort vH' (memR' _ (by simp)) _ (by simp [hvH', cornerNode])
        (port_in vA (mem_r _ (by simp)) (ℓA, false) (by simp [hvA, stripNode]))] at ha
      exact physWord ℓA (Or.inr wℓ) a ha
    · rw [wordPort vH' (memR' _ (by simp)) _ (by simp [hvH', cornerNode])
        (port_in vH (mem_r _ (by simp)) (hin, false) (by simp [hvH, cornerNode]))] at ha
      exact physWord hin (Or.inl whin) a ha
    · rw [wordPort vH' (memR' _ (by simp)) _ (by simp [hvH', cornerNode])
        (port_in vK (mem_r _ (by simp)) (hout, false) (by simp [hvK, cornerNode, fout]))] at ha
      exact physWord hout (Or.inl whout) a ha
  · exact hvs (h.nodes _ (mem_r _ (by simp)))
  · rw [nodeStartsAt_passage T listOne tsrc s' (l := T.strip f.shore) (linkNodes_label _ _ _ _ hst)
      (Or.inr (by cases f.shore <;> simp))] at hx
    exact absurd hx List.not_mem_nil
  · rw [nodeStartsAt_passage T listOne tsrc s' (l := T.strip f.shore) rfl
      (Or.inr (by cases f.shore <;> simp))] at hx
    exact absurd hx List.not_mem_nil

/-- **The new strips of a graft after the corner of `A` carry equal replays**: the strip of `A` reads `ym → y₂` and the
new strip of the leaf `y₁ → ym`; `ym` continues `y₁`, and the strip of `A` had equal replays on `y₁` and `y₂`. -/
theorem graftAfter_strips
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g))
    (ymNew : ym ∉ s.1.ribbonNames)
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y₁).length ≤ (macroWord s.1 y₁).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) (hs : StripLabels T s) :
    StripLabels T s' := by
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ s.1.2.2 := h.nodes _ (T.mem_graftAfterOld.mpr (Or.inr (Or.inl rfl)))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have yS₂ : y₂ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have y₁ym : y₁ ≠ ym := fun e => ymNew (e ▸ yS₁)
  have inS' : ∀ v ∈ T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others, v ∈ s'.1.2.2 :=
    fun v hv' => by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
  have vA's : stripNode (T.strip s₀) ℓA ym y₂ nA ∈ s'.1.2.2 := inS' _ (T.mem_graftAfterNew.mpr (Or.inr (Or.inl rfl)))
  have vNs : stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g ∈ s'.1.2.2 :=
    inS' _ (T.mem_graftAfterNew.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have rym := h.replay_continued hlen y₁ym hfresh
  have ry₁ := h.replay_both (h.wf'.ports _ vNs (y₁, false) (by simp [stripNode])) yS₁
  have ry₂ := h.replay_both (h.wf'.ports _ vA's (y₂, true) (by simp [stripNode])) yS₂
  have eqA := hs _ vAs s₀ ℓA y₁ y₂ nA rfl
  refine h.stripLabels hs fun v hv' hvs sh legIn yIn yOut legOut hst => ?_
  rcases T.mem_graftAfterNew.mp hv' with rfl | rfl | rfl | rfl | hl | rfl
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [copyNode, List.mem_map] at hq
      obtain ⟨_, _, rfl⟩ := hq
      rfl) _ _ _ _ _)
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    rw [rym, ry₂]
    exact eqA
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl) _ _ _ _ _)
  · exact absurd (h.nodes _ (T.mem_graftAfterOld.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))) hvs
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    rw [ry₁, rym]

end RegionItems

/-- **The graft of a leaf after the corner of `A` keeps the labels** (Section 14): the items of a writer step,
from the replay of `y₁` along its word and nothing on `ym`. -/
theorem graftAfter_labels (s : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (W : Word) (others : List ℕ) (wf : s.1.WellFormed)
    (sub : (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others).Subperm s.1.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames)
    (wℓ : macroWord s.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord s.1 nA = [(T.L.strand s₀,false)])
    (wO : ∀ o ∈ others, macroWord s.1 o = [(T.L.strand s₀,false)])
    (whin : macroWord s.1 hin = [(T.L.host,false)]) (whmid : macroWord s.1 hmid = [(T.L.host,false)])
    (whout : macroWord s.1 hout = [(T.L.host,false)])
    (wy₁ : macroWord s.1 y₁ = W) (wy₂ : macroWord s.1 y₂ = W) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord s.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord s.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (s.wiring ++ slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y₁).length ≤ (macroWord s.1 y₁).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) :
    RegionStep s (s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (nA :: ℓA :: hmid :: linkLegs f.leg f.links) (graftFresh s.1 f nA ℓA ym y₁ g) ∧
    LocalJoins T listOne tsrc s
      (s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)
      (T.graftAfterOld s₀ f ℓA nA y₁ y₂ hin hmid others) (T.graftAfterNew s₀ f ℓA nA y₁ y₂ ym hin hout g others)
      (graftFresh s.1 f nA ℓA ym y₁ g) ∧
    OriginsInDrawing T s
      (s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) ∧
    NewNodeStarts T listOne tsrc s
      (s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)) ∧
    (StripLabels T s → StripLabels T
      (s.afterMove (T.graftAfter s.1 s₀ f ℓA nA y₁ y₂ ym hin hmid hout g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))) := by
  have h := T.graftAfter_step s s₀ f hs ℓA nA y₁ y₂ ym hin hmid hout g W others wf sub fin fout nd othersOut ymNew gNew
    wℓ wn whin whmid whout wy₁ wy₂ oldW member flags chain oldInput rec
  have wleg : macroWord s.1 f.leg = [(T.L.strand f.shore,false)] := chain.1 f.leg (head_mem_linkLegs _ _)
  exact ⟨h, T.graftAfter_joins listOne tsrc h ymNew, T.graftAfter_origins h ymNew gNew wleg hlen hfresh,
    T.graftAfter_starts listOne tsrc h gNew fout wℓ wn wO whin whout wleg, T.graftAfter_strips h ymNew hlen hfresh⟩

end ReplayTable

end SymPlGH.Record.Direct
