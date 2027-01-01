module

public import SymPlGH.Even.Direct.RenameStepLabels
public import SymPlGH.Even.Direct.WriterStepLabels
public import SymPlGH.Even.Direct.StripLabels
public import SymPlGH.Even.Direct.SlidePlane
public import SymPlGH.Even.Direct.Bigon.BigonSlidePlanar

/-!
# The labels through the plane slides of the sweep

Lemmas 14.9 and 14.23. A plane slide of a leaf after the corner
of `A` (`ReplayTable.slideAfterPlane`) is a step in region form followed by a renaming
(`ReplayTable.slideAfterPlane_eq`). The region step (`ReplayTable.slideAfterRegion`) replaces the leaf, the COPY node,
the strip and the two corners, and moves the leaf before the corner of `B` with one more strip `y₁ → ym` at the end of
its chain; the strip of `A` now reads `ym`, and the continuation of the word of `y₁` onto `ym` carries its labels. The
renaming exchanges the fresh host ribbon `b₀` with `bin`.

The items of the region step (`ReplayTable.slideAfterRegion_labels`):
* it is a step in region form (`ReplayTable.slideAfterRegion_step`);
* the new region joins what the old one joined (`ReplayTable.slideAfterRegion_joins`): the strip of `A` joined the
  letters of `y₁` and `y₂`, the new strip of the leaf and the strip of `A` join them through `ym`, and the strips of the
  leaf stay;
* the letters of `ym` come from those of `y₁` with their labels (`ReplayTable.slideAfterRegion_origins`);
* the new nodes start no strand at an old letter (`ReplayTable.slideAfterRegion_starts`);
* the two new strips carry equal replays: `ym` continues `y₁`, whose strip partner `y₂` had its replay
  (`ReplayTable.slideAfterRegion_strips`).

The exchange of `b₀` and `bin` moves two host ribbons that only coupons other than strips read
(`ReplayTable.slideAfterPlane_exchange`, from `renameStep_labels` and `stripLabels_rename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace RegionStep

variable {s s' : MacroState} {E : List WiringEvent} {more : WordProgram} {R R' : List MacroVertex} {I : List ℕ}
  {fresh : List (ℕ × ℕ)}

/-- **The word of a new ribbon is the word at its address.** -/
theorem fresh_word (h : RegionStep s s' E more R R' I fresh) {e a : ℕ} (hm : (e, a) ∈ fresh)
    (hns : e ∉ s.1.ribbonNames) : macroWord s'.1 e = (s.1.1 ++ more).word a := by
  have nd : (fresh.map Prod.fst).Nodup := by
    have := h.wf'.names
    rw [h.drawing] at this
    simp only [Macro.replaceRegion, Macro.extendWords, Macro.ribbonNames, List.map_append] at this
    exact (List.nodup_append.mp this).2.1
  rw [h.drawing, macroWord_replaceRegion_fresh (s.1.extendWords more) R R' I fresh nd e a hm
    (fun h' => absurd h' hns)]
  rfl

end RegionStep

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The nodes of the region of a plane slide of a leaf after the corner of `A`. -/
theorem mem_slideAfterOld {s₀ : Bool} {f : FringeLeaf} {ℓA nA rB y₁ y₂ hin hmid bin bout : ℕ} {others : List ℕ}
    {v : MacroVertex} :
    v ∈ T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others ↔
      v = copyNode T.L (nA :: rB :: others) ∨ v = stripNode (T.strip s₀) ℓA y₁ y₂ nA ∨
        v = cornerNode (T.L.corner s₀) rB bin bout ∨ v = cornerNode (T.L.corner s₀) ℓA hin hmid ∨
        v = decoderNode f.decoder f.input f.leg ∨ v ∈ linkNodes (T.strip f.shore) f.leg f.links ∨
        v = cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut := by
  simp only [slideAfterOld, FringeLeaf.nodes, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false]

/-- The nodes written by a plane slide of a leaf after the corner of `A`: the leaf with one more strip `y₁ → ym` and its
corner on `bin → b₀`, the strip of `A` on `ym → y₂`. -/
theorem slideNewNodesAfterPlane_eq (s₀ : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g : ℕ)
    (others : List ℕ) :
    T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others =
      copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s₀) ℓA ym y₂ nA ::
        cornerNode (T.L.corner s₀) ℓA hin hout ::
        ((decoderNode f.decoder f.input f.leg :: (linkNodes (T.strip f.shore) f.leg f.links ++
          [stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g] ++
          [cornerNode (T.L.corner f.shore) g bin b₀])) ++ [cornerNode (T.L.corner s₀) rB b₀ bout]) := by
  simp only [slideNewNodesAfterPlane, FringeLeaf.nodes, slideLeafBefore, linkNodes_append_single,
    linkEnd_append_single]

/-- The nodes written by a plane slide of a leaf after the corner of `A`, one by one. -/
theorem mem_slideNewNodesAfterPlane {s₀ : Bool} {f : FringeLeaf} {ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g : ℕ}
    {others : List ℕ} {v : MacroVertex} :
    v ∈ T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others ↔
      v = copyNode T.L (nA :: rB :: others) ∨ v = stripNode (T.strip s₀) ℓA ym y₂ nA ∨
        v = cornerNode (T.L.corner s₀) ℓA hin hout ∨ v = decoderNode f.decoder f.input f.leg ∨
        v ∈ linkNodes (T.strip f.shore) f.leg f.links ∨
        v = stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g ∨
        v = cornerNode (T.L.corner f.shore) g bin b₀ ∨ v = cornerNode (T.L.corner s₀) rB b₀ bout := by
  rw [slideNewNodesAfterPlane_eq]
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, or_assoc]

/-- **The drawing after the region step of a plane slide of a leaf after the corner of `A`**: the slide before the
exchange of `b₀` and `bin`. -/
def slideAfterRegion (m : Macro) (s₀ : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ)
    (others : List ℕ) : Macro :=
  m.replaceRegion (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
    (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g)

/-- The plane slide after the corner of `A` is its region step followed by the exchange of `b₀` and `bin`. -/
theorem slideAfterPlane_eq (m : Macro) (s₀ : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    T.slideAfterPlane m s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others =
      (T.slideAfterRegion m s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).rename (Equiv.swap b₀ bin) :=
  rfl

/-- **The region step of a plane slide of a leaf after the corner of `A` is a step in region form**
(Section 14): the leaf, the COPY node, the strip and the two corners replaced, the legs of the
region written again at their
addresses, the cut piece `ym` new at the address of `y₁`, with the continuation of the word of `y₁` onto `ym`. -/
theorem slideAfterRegion_step (s : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ) (wf : s.1.WellFormed)
    (sub : (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others).Subperm s.1.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ s.1.ribbonNames) (b₀New : b₀ ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames)
    (wℓ : macroWord s.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord s.1 nA = [(T.L.strand s₀,false)])
    (wr : macroWord s.1 rB = [(T.L.strand s₀,false)])
    (whin : macroWord s.1 hin = [(T.L.host,false)]) (whmid : macroWord s.1 hmid = [(T.L.host,false)])
    (whout : macroWord s.1 hout = [(T.L.host,false)]) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (wbout : macroWord s.1 bout = [(T.L.host,false)])
    (wy₁ : macroWord s.1 y₁ = W) (wy₂ : macroWord s.1 y₂ = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord s.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord s.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (s.wiring ++ slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)) :
    RegionStep s (s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g) := by
  set R := T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others with hR
  set R' := T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others with hR'
  set legs := linkLegs f.leg f.links with hlegs
  set I := nA :: rB :: ℓA :: hmid :: legs with hI
  set fr := slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g with hfr
  set n := (macroWord s.1 y₁).length with hn
  set E := slideEvents (fun e => (macroWord s.1 e).length) y₁ ym with hEdef
  set s' := s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) E with hs'
  have hE : E = [(WiringEvent.continuation, [(y₁, 0, n), (ym, 0, n)])] := rfl
  -- distinct names
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  -- the drawing after the region is well formed: the slide is its exchange of `b₀` and `bin`
  obtain ⟨-, wfS⟩ := T.macroDenote_slideAfterPlane s.1 wf s₀ f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W
    others sub fin fout nd othersOut ymNew b₀New gNew wℓ wn wr whin whmid whout wbin wbout wy₁ wy₂ oldW basedW member
    flags chain oldInput
  have wf' : s'.1.WellFormed := by
    have := Macro.wellFormed_rename _ wfS (Equiv.swap b₀ bin) (Equiv.swap b₀ bin).injective
    rwa [slideAfterPlane_eq, Macro.rename_swap_swap] at this
  -- the names written again and the new ones
  have names : fr.map Prod.fst = nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g]) := by
    rw [hfr, slideFresh_names, linkLegs_append_single]
  have hv : ∀ v ∈ R, v ∈ s.1.2.2 := fun v hv => sub.subset hv
  have port_in : ∀ v ∈ R, ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames := fun v hv' q hq => wf.ports v (hv v hv') q hq
  -- the nodes of the region and of the new region
  set vC := copyNode T.L (nA :: rB :: others) with hvC
  set vA := stripNode (T.strip s₀) ℓA y₁ y₂ nA with hvA
  set vB := cornerNode (T.L.corner s₀) rB bin bout with hvB
  set vH := cornerNode (T.L.corner s₀) ℓA hin hmid with hvH
  set vD := decoderNode f.decoder f.input f.leg with hvD
  set vK := cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut with hvK
  set vA' := stripNode (T.strip s₀) ℓA ym y₂ nA with hvA'
  set vH' := cornerNode (T.L.corner s₀) ℓA hin hout with hvH'
  set vN := stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g with hvN
  set vK' := cornerNode (T.L.corner f.shore) g bin b₀ with hvK'
  set vB' := cornerNode (T.L.corner s₀) rB b₀ bout with hvB'
  set strips := linkNodes (T.strip f.shore) f.leg f.links with hstrips
  have mem_r : ∀ v, v = vC ∨ v = vA ∨ v = vB ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK → v ∈ R :=
    fun v hv' => T.mem_slideAfterOld.mpr hv'
  have memR' : ∀ v, v = vC ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN ∨ v = vK' ∨ v = vB' → v ∈ R' :=
    fun v hv' => T.mem_slideNewNodesAfterPlane.mpr hv'
  have casesR : ∀ v ∈ R, v = vC ∨ v = vA ∨ v = vB ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK :=
    fun v hv' => T.mem_slideAfterOld.mp hv'
  -- the names
  have legsI : ∀ e ∈ legs, e ∈ I := fun e he => by simp [hI, he]
  have endLeg : linkEnd f.leg f.links ∈ legs := linkEnd_mem _ _
  have legLeg : f.leg ∈ legs := head_mem_linkLegs _ _
  have dist := sub' [y₁, y₂, ym, nA, rB, ℓA, b₀, g, hmid] fun x => by
    simp only [List.count_cons, List.count_append, List.count_nil]
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at dist
  obtain ⟨⟨y₁y₂, y₁ym, y₁nA, y₁rB, y₁ℓA, y₁b₀, y₁g, y₁hmid⟩, ⟨y₂ym, -, -, -, -, -, -⟩,
    ⟨ymnA, ymrB, ymℓA, ymb₀, ymg, ymhmid⟩, -, -, -, -, -, -⟩ := dist
  have ymLegs : ym ∉ legs := fun h => by
    have := sub' (ym :: legs) fun x => by
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    exact (List.nodup_cons.mp this).1 h
  have y₁Legs : y₁ ∉ legs := fun h => by
    have := sub' (y₁ :: legs) fun x => by
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    exact (List.nodup_cons.mp this).1 h
  have y₁I : y₁ ∉ I := by
    simp only [hI, List.mem_cons, not_or]
    exact ⟨y₁nA, y₁rB, y₁ℓA, y₁hmid, y₁Legs⟩
  have yS₁ : y₁ ∈ s.1.ribbonNames := port_in vA (mem_r _ (by simp)) (y₁, false) (by simp [hvA, stripNode])
  have yS₂ : y₂ ∈ s.1.ribbonNames := port_in vA (mem_r _ (by simp)) (y₂, true) (by simp [hvA, stripNode])
  -- the region facts
  set Bd := others ++ (y₁ :: y₂ :: bin :: bout :: hin :: hout :: leafOld f) with hBd
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have portsR : (portList R).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR, slideAfterOld, portList_cons, portList_cons, portList_cons, portList_cons]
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
        rcases hx with h | h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI, List.count_cons, List.count_append, List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have twice : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x, List.count_append, List.count_append, List.count_eq_one_of_mem ndI hx,
      List.count_eq_zero_of_not_mem (IBd x hx)]
  have ndF : (fr.map Prod.fst).Nodup := by
    rw [names]
    exact sub' _ fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have outsE : ∀ e, e ≠ ym → ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e := by
    intro e he ev hev iv hiv
    rw [hE, List.mem_singleton] at hev
    subst hev
    simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
    rw [hiv]
    exact fun h => he h.symm
  have h : RegionStep s s' E [] R R' I fr := {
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
      rcases casesR v hvR with rfl | rfl | rfl | rfl | rfl | hvs | rfl
      · exact ⟨vC, memR' _ (by simp), hq⟩
      · simp only [hvA, stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vN, memR' _ (by simp), by simp [hvN, stripNode]⟩
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vA', memR' _ (by simp), by simp [hvA', stripNode]⟩
      · simp only [hvB, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vK', memR' _ (by simp), by simp [hvK', cornerNode]⟩
        · exact ⟨vB', memR' _ (by simp), by simp [hvB', cornerNode]⟩
      · simp only [hvH, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (by simp [hI]) hqI
        · exact ⟨vH', memR' _ (by simp), by simp [hvH', cornerNode]⟩
        · exact absurd (by simp [hI]) hqI
      · exact ⟨vD, memR' _ (by simp), hq⟩
      · exact ⟨v, memR' _ (by simp [hvs]), hq⟩
      · simp only [hvK, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (legsI _ endLeg) hqI
        · exact absurd (by simp [hI, fin]) hqI
        · exact ⟨vH', memR' _ (by simp), by simp [hvH', cornerNode, fout]⟩
    new := fun r hr => by
      simp only [hfr, slideFresh, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_map,
        List.not_mem_nil, or_false] at hr
      rcases hr with ((rfl | rfl | rfl | rfl | rfl) | ⟨e, he, rfl⟩) | rfl
      · exact Or.inr ⟨rfl, outsE nA (Ne.symm ymnA)⟩
      · exact Or.inr ⟨rfl, outsE rB (Ne.symm ymrB)⟩
      · exact Or.inr ⟨rfl, outsE ℓA (Ne.symm ymℓA)⟩
      · exact Or.inl ymNew
      · exact Or.inl b₀New
      · exact Or.inr ⟨rfl, outsE e fun h => ymLegs (h ▸ he)⟩
      · exact Or.inl gNew }
  exact h

section RegionItems

variable {s s' : MacroState} {s₀ : Bool} {f : FringeLeaf} {ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ}
  {others : List ℕ}

/-- The nodes written by a plane slide after the corner of `A` are coupons. -/
theorem slideNewNodesAfterPlane_coupons :
    ∀ v ∈ T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others, ∃ l, v.1 = .inl l := by
  intro v hv
  rcases T.mem_slideNewNodesAfterPlane.mp hv with rfl | rfl | rfl | rfl | hl | rfl | rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, linkNodes_label _ _ _ v hl⟩
  all_goals exact ⟨_, rfl⟩

/-- The cut piece `ym` of a plane slide after the corner of `A` has the word of `y₁` after the region step. -/
theorem slideAfterRegion_ym
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (ymNew : ym ∉ s.1.ribbonNames) : macroWord s'.1 ym = macroWord s.1 y₁ := by
  have := h.fresh_word (e := ym) (a := s.1.address y₁) (by simp [slideFresh]) ymNew
  rw [List.append_nil] at this
  exact this

/-- The host ribbons `b₀` and `bin` after the region step of a plane slide after the corner of `A`: the fresh `b₀` has
the word of `hmid`, and `bin`, read again by the corner of the leaf, keeps its word. -/
theorem slideAfterRegion_hosts
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (b₀New : b₀ ∉ s.1.ribbonNames) :
    macroWord s'.1 b₀ = macroWord s.1 hmid ∧ macroWord s'.1 bin = macroWord s.1 bin := by
  have vBs : cornerNode (T.L.corner s₀) rB bin bout ∈ s.1.2.2 :=
    h.nodes _ (T.mem_slideAfterOld.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have vK's : cornerNode (T.L.corner f.shore) g bin b₀ ∈ s'.1.2.2 := by
    rw [h.nodes_eq]
    exact List.mem_append_right _
      (T.mem_slideNewNodesAfterPlane.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have wb₀ := h.fresh_word (e := b₀) (a := s.1.address hmid) (by simp [slideFresh]) b₀New
  rw [List.append_nil] at wb₀
  exact ⟨wb₀, (h.both_ribbon (h.wf'.ports _ vK's (bin, false) (by simp [cornerNode]))
    (h.wf.ports _ vBs (bin, false) (by simp [cornerNode]))).1⟩

/-- **The new region of the region step of a plane slide after the corner of `A` joins what the old one joined**
(Section 14): the strip of `A` joined the letters of `y₁` and `y₂`; the new strip of the leaf joins those of `y₁` and
`ym`, the strip of `A` those of `ym` and `y₂`; the strips of the leaf stay, and the other nodes of the region pass no
letter. The letters of `ym` are joined to their origins on `y₁` by the new strip of the leaf. -/
theorem slideAfterRegion_joins
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (ymNew : ym ∉ s.1.ribbonNames) :
    LocalJoins T listOne tsrc s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g) := by
  set R := T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others with hR
  set R' := T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others with hR'
  set n := (macroWord s.1 y₁).length with hn
  have hE : slideEvents (fun e => (macroWord s.1 e).length) y₁ ym =
      [(WiringEvent.continuation, [(y₁, 0, n), (ym, 0, n)])] := rfl
  set vC := copyNode T.L (nA :: rB :: others) with hvC
  set vA := stripNode (T.strip s₀) ℓA y₁ y₂ nA with hvA
  set vB := cornerNode (T.L.corner s₀) rB bin bout with hvB
  set vH := cornerNode (T.L.corner s₀) ℓA hin hmid with hvH
  set vD := decoderNode f.decoder f.input f.leg with hvD
  set vK := cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut with hvK
  set vA' := stripNode (T.strip s₀) ℓA ym y₂ nA with hvA'
  set vH' := cornerNode (T.L.corner s₀) ℓA hin hout with hvH'
  set vN := stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g with hvN
  set vK' := cornerNode (T.L.corner f.shore) g bin b₀ with hvK'
  set vB' := cornerNode (T.L.corner s₀) rB b₀ bout with hvB'
  set strips := linkNodes (T.strip f.shore) f.leg f.links with hstrips
  have memR' : ∀ v, v = vC ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN ∨ v = vK' ∨ v = vB' → v ∈ R' :=
    fun v hv' => T.mem_slideNewNodesAfterPlane.mpr hv'
  have casesR : ∀ v ∈ R, v = vC ∨ v = vA ∨ v = vB ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK :=
    fun v hv' => T.mem_slideAfterOld.mp hv'
  -- the words of the new drawing
  have vAs : vA ∈ s.1.2.2 := h.nodes vA (T.mem_slideAfterOld.mpr (Or.inr (Or.inl rfl)))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports vA vAs (y₁, false) (by simp [hvA, stripNode])
  have yS₂ : y₂ ∈ s.1.ribbonNames := h.wf.ports vA vAs (y₂, true) (by simp [hvA, stripNode])
  have y₁ym : y₁ ≠ ym := fun e => ymNew (e ▸ yS₁)
  have inS' : ∀ v ∈ R', v ∈ s'.1.2.2 := fun v hv' => by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
  have portS' : ∀ v ∈ R', ∀ q ∈ v.2, q.1 ∈ s'.1.ribbonNames := fun v hv' q hq => h.wf'.ports v (inS' v hv') q hq
  have wordPort : ∀ v ∈ R', ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames → macroWord s'.1 q.1 = macroWord s.1 q.1 :=
    fun v hv' q hq hqs => (h.both_ribbon (portS' v hv' q hq) hqs).1
  have wym : macroWord s'.1 ym = macroWord s.1 y₁ := T.slideAfterRegion_ym h ymNew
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
  have unflagged : ∀ v, (v = vC ∨ v = vB ∨ v = vH ∨ v = vD ∨ v = vK) → ∀ a b,
      ¬ PassesAt T listOne tsrc s v a b := by
    intro v hv' a b
    rcases hv' with rfl | rfl | rfl | rfl | rfl
    · exact not_passesAt_of_unflagged T listOne tsrc (l := T.L.copy) rfl (fun q hq => by
        simp only [hvC, copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) a b
    · exact not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [hvB, cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) a b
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
    rcases casesR v hvR with rfl | rfl | rfl | rfl | rfl | hvs | rfl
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
    · exact absurd hp (unflagged _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) a b)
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
    · exact absurd hp (unflagged _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) a b)

/-- **The labelled old letters after the region step of a plane slide after the corner of `A` come from the drawing,
with their labels** (Section 14): the letters of `ym` from those of `y₁` by the continuation; the internal ribbons
written again are ribbons of the drawing, and `b₀` and `g` carry no old letter. -/
theorem slideAfterRegion_origins
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (ymNew : ym ∉ s.1.ribbonNames) (b₀New : b₀ ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames)
    (whmid : macroWord s.1 hmid = [(T.L.host,false)])
    (wleg : macroWord s.1 f.leg = [(T.L.strand f.shore,false)])
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y₁).length ≤ (macroWord s.1 y₁).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) :
    OriginsInDrawing T s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) := by
  set n := (macroWord s.1 y₁).length with hn
  have hE : slideEvents (fun e => (macroWord s.1 e).length) y₁ ym =
      [(WiringEvent.continuation, [(y₁, 0, n), (ym, 0, n)])] := rfl
  have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
  have hvR : ∀ v, v = copyNode T.L (nA :: rB :: others) ∨ v = stripNode (T.strip s₀) ℓA y₁ y₂ nA →
      v ∈ T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others := fun v hv' => by
    rcases hv' with rfl | rfl
    · exact T.mem_slideAfterOld.mpr (Or.inl rfl)
    · exact T.mem_slideAfterOld.mpr (Or.inr (Or.inl rfl))
  have vCs := h.nodes _ (hvR _ (Or.inl rfl))
  have vAs := h.nodes _ (hvR _ (Or.inr rfl))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have y₁ym : y₁ ≠ ym := fun e => ymNew (e ▸ yS₁)
  -- the words of the new ribbons
  have fresh : ∀ e a, (e, a) ∈ slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g → e ∉ s.1.ribbonNames →
      macroWord s'.1 e = s.1.1.word a := fun e a hm hns => by
    have := h.fresh_word hm hns
    rw [List.append_nil] at this
    exact this
  have wym : macroWord s'.1 ym = macroWord s.1 y₁ := fresh ym (s.1.address y₁) (by simp [slideFresh]) ymNew
  have wb₀ : macroWord s'.1 b₀ = macroWord s.1 hmid := fresh b₀ (s.1.address hmid) (by simp [slideFresh]) b₀New
  have wg : macroWord s'.1 g = macroWord s.1 f.leg := fresh g (s.1.address f.leg) (by simp [slideFresh]) gNew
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
    exact h.wf.ports v (h.nodes v (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ hv')) q hq'
  have names : (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g).map Prod.fst =
      nA :: rB :: ℓA :: ym :: b₀ :: (linkLegs f.leg f.links ++ [g]) := by
    rw [slideFresh_names, linkLegs_append_single]
  refine h.origins_in_drawing T fun x hx hs' old _ => ?_
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
  have hf := (h.names_sub he).resolve_left hs'
  rw [names] at hf
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hf
  obtain ⟨a, ha, hold⟩ := old
  simp only at hs' ha
  rcases hf with rfl | rfl | rfl | rfl | rfl | hl | rfl
  · exact absurd (h.wf.ports _ vCs (_, false) (by simp [copyNode])) hs'
  · exact absurd (h.wf.ports _ vCs (_, false) (by simp [copyNode])) hs'
  · exact absurd (h.wf.ports _ vAs (_, false) (by simp [stripNode])) hs'
  · have hjn : j < n := by
      have := List.mem_range.mp hjr
      rw [wym] at this
      exact this
    refine ⟨(y₁, j), ?_, mem_drawingPositions yS₁ hjn, ⟨a, by rw [← wym]; exact ha, hold⟩, label j⟩
    rw [hE]
    exact (moveOrigin_continuation y₁ym).mpr (Or.inr ⟨rfl, hjn, rfl⟩)
  · rw [wb₀, whmid] at ha
    rw [List.mem_singleton.mp (List.mem_of_getElem? ha)] at hold
    exact absurd hold hostOld
  · exact absurd (legS _ hl) hs'
  · rw [wg, wleg] at ha
    rw [List.mem_singleton.mp (List.mem_of_getElem? ha)] at hold
    exact absurd hold (T.strand_not_old f.shore)

/-- **The new nodes of the region step of a plane slide after the corner of `A` start no strand at an old letter**
(Section 14): the strips are passages, and the corners read strand and host letters only. -/
theorem slideAfterRegion_starts
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (b₀New : b₀ ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames) (fout : f.hostOut = hout)
    (wℓ : macroWord s.1 ℓA = [(T.L.strand s₀,false)]) (wr : macroWord s.1 rB = [(T.L.strand s₀,false)])
    (whin : macroWord s.1 hin = [(T.L.host,false)]) (whmid : macroWord s.1 hmid = [(T.L.host,false)])
    (whout : macroWord s.1 hout = [(T.L.host,false)]) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (wbout : macroWord s.1 bout = [(T.L.host,false)])
    (wleg : macroWord s.1 f.leg = [(T.L.strand f.shore,false)]) :
    NewNodeStarts T listOne tsrc s s' := by
  set R := T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others with hR
  set R' := T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others with hR'
  set vC := copyNode T.L (nA :: rB :: others) with hvC
  set vA := stripNode (T.strip s₀) ℓA y₁ y₂ nA with hvA
  set vB := cornerNode (T.L.corner s₀) rB bin bout with hvB
  set vH := cornerNode (T.L.corner s₀) ℓA hin hmid with hvH
  set vD := decoderNode f.decoder f.input f.leg with hvD
  set vK := cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut with hvK
  set vA' := stripNode (T.strip s₀) ℓA ym y₂ nA with hvA'
  set vH' := cornerNode (T.L.corner s₀) ℓA hin hout with hvH'
  set vN := stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g with hvN
  set vK' := cornerNode (T.L.corner f.shore) g bin b₀ with hvK'
  set vB' := cornerNode (T.L.corner s₀) rB b₀ bout with hvB'
  set strips := linkNodes (T.strip f.shore) f.leg f.links with hstrips
  have mem_r : ∀ v, v = vC ∨ v = vA ∨ v = vB ∨ v = vH ∨ v = vD ∨ v ∈ strips ∨ v = vK → v ∈ R :=
    fun v hv' => T.mem_slideAfterOld.mpr hv'
  have memR' : ∀ v, v = vC ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN ∨ v = vK' ∨ v = vB' → v ∈ R' :=
    fun v hv' => T.mem_slideNewNodesAfterPlane.mpr hv'
  have casesR' : ∀ v ∈ R', v = vC ∨ v = vA' ∨ v = vH' ∨ v = vD ∨ v ∈ strips ∨ v = vN ∨ v = vK' ∨ v = vB' :=
    fun v hv' => T.mem_slideNewNodesAfterPlane.mp hv'
  have port_in : ∀ v ∈ R, ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames := fun v hv' q hq => h.wf.ports v (h.nodes v hv') q hq
  have inS' : ∀ v ∈ R', v ∈ s'.1.2.2 := fun v hv' => by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
  have wordPort : ∀ v ∈ R', ∀ q ∈ v.2, q.1 ∈ s.1.ribbonNames → macroWord s'.1 q.1 = macroWord s.1 q.1 :=
    fun v hv' q hq hqs => (h.both_ribbon (h.wf'.ports v (inS' v hv') q hq) hqs).1
  have fresh : ∀ e a, (e, a) ∈ slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g → e ∉ s.1.ribbonNames →
      macroWord s'.1 e = s.1.1.word a := fun e a hm hns => by
    have := h.fresh_word hm hns
    rw [List.append_nil] at this
    exact this
  have wb₀ : macroWord s'.1 b₀ = macroWord s.1 hmid := fresh b₀ (s.1.address hmid) (by simp [slideFresh]) b₀New
  have wg : macroWord s'.1 g = macroWord s.1 f.leg := fresh g (s.1.address f.leg) (by simp [slideFresh]) gNew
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
  rcases casesR' v hv' with rfl | rfl | rfl | rfl | hst | rfl | rfl | rfl
  · exact hvs (h.nodes _ (mem_r _ (by simp)))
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
  · refine noOldAt _ (fun q hq a ha => ?_) rfl
    simp only [hvK', cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [wg, wleg, List.mem_singleton] at ha
      rw [ha]
      exact T.strand_not_old f.shore
    · rw [wordPort vK' (memR' _ (by simp)) _ (by simp [hvK', cornerNode])
        (port_in vB (mem_r _ (by simp)) (bin, false) (by simp [hvB, cornerNode]))] at ha
      exact physWord bin (Or.inl wbin) a ha
    · rw [wb₀] at ha
      exact physWord hmid (Or.inl whmid) a ha
  · refine noOldAt _ (fun q hq a ha => ?_) rfl
    simp only [hvB', cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [wordPort vB' (memR' _ (by simp)) _ (by simp [hvB', cornerNode])
        (port_in vB (mem_r _ (by simp)) (rB, false) (by simp [hvB, cornerNode]))] at ha
      exact physWord rB (Or.inr wr) a ha
    · rw [wb₀] at ha
      exact physWord hmid (Or.inl whmid) a ha
    · rw [wordPort vB' (memR' _ (by simp)) _ (by simp [hvB', cornerNode])
        (port_in vB (mem_r _ (by simp)) (bout, false) (by simp [hvB, cornerNode]))] at ha
      exact physWord bout (Or.inl wbout) a ha

/-- **The new strips of the region step of a plane slide after the corner of `A` carry equal replays**: the strip of
`A` reads `ym → y₂` and the new strip of the leaf `y₁ → ym`; `ym` continues `y₁`, and the strip of `A` had equal replays
on `y₁` and `y₂`. -/
theorem slideAfterRegion_strips
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (ymNew : ym ∉ s.1.ribbonNames)
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y₁).length ≤ (macroWord s.1 y₁).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) (hs : StripLabels T s) :
    StripLabels T s' := by
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ s.1.2.2 := h.nodes _ (T.mem_slideAfterOld.mpr (Or.inr (Or.inl rfl)))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have yS₂ : y₂ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have y₁ym : y₁ ≠ ym := fun e => ymNew (e ▸ yS₁)
  have inS' : ∀ v ∈ T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others, v ∈ s'.1.2.2 :=
    fun v hv' => by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
  have vA's : stripNode (T.strip s₀) ℓA ym y₂ nA ∈ s'.1.2.2 :=
    inS' _ (T.mem_slideNewNodesAfterPlane.mpr (Or.inr (Or.inl rfl)))
  have vNs : stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g ∈ s'.1.2.2 :=
    inS' _ (T.mem_slideNewNodesAfterPlane.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have rym := h.replay_continued hlen y₁ym hfresh
  have ry₁ := h.replay_both (h.wf'.ports _ vNs (y₁, false) (by simp [stripNode])) yS₁
  have ry₂ := h.replay_both (h.wf'.ports _ vA's (y₂, true) (by simp [stripNode])) yS₂
  have eqA := hs _ vAs s₀ ℓA y₁ y₂ nA rfl
  refine h.stripLabels hs fun v hv' hvs sh legIn yIn yOut legOut hst => ?_
  rcases T.mem_slideNewNodesAfterPlane.mp hv' with rfl | rfl | rfl | rfl | hl | rfl | rfl | rfl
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
  · exact absurd (h.nodes _ (T.mem_slideAfterOld.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))) hvs
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    rw [ry₁, rym]
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)

/-- **The exchange of `b₀` and `bin` after the region step of a plane slide keeps the labels**
(Section 14): it moves two host ribbons without old letters that coupons read, none of them at a `Y` port of a
strip. -/
theorem slideAfterPlane_exchange' {s'' : MacroState}
    (h : RegionStep s s' (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g))
    (hd : s''.1 = s'.1.rename (Equiv.swap b₀ bin)) (hst : s''.strands = s'.strands) (hw : s''.wiring = s'.wiring)
    (ymNew : ym ∉ s.1.ribbonNames) (b₀New : b₀ ∉ s.1.ribbonNames) (b₀ym : b₀ ≠ ym)
    (whmid : macroWord s.1 hmid = [(T.L.host,false)]) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (binCoupons : ∀ v ∈ s.1.2.2, ∀ q ∈ v.2, q.1 = bin → ∃ l, v.1 = .inl l)
    (binYs : ∀ v ∈ s.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut → yIn ≠ bin ∧ yOut ≠ bin) :
    OriginsInDrawing T s' s'' [] ∧ OriginJoins T listOne tsrc s' s'' [] ∧ NewNodeStarts T listOne tsrc s' s'' ∧
      (StripLabels T s' → StripLabels T s'') := by
  set R' := T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others with hR'
  have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
  have fix : ∀ e, e ≠ b₀ → e ≠ bin → Equiv.swap b₀ bin e = e := fun e h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  -- the ribbons of the drawing
  have vAs : stripNode (T.strip s₀) ℓA y₁ y₂ nA ∈ s.1.2.2 := h.nodes _ (T.mem_slideAfterOld.mpr (Or.inr (Or.inl rfl)))
  have vBs : cornerNode (T.L.corner s₀) rB bin bout ∈ s.1.2.2 :=
    h.nodes _ (T.mem_slideAfterOld.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have yS₁ : y₁ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₁, false) (by simp [stripNode])
  have yS₂ : y₂ ∈ s.1.ribbonNames := h.wf.ports _ vAs (y₂, true) (by simp [stripNode])
  have binS : bin ∈ s.1.ribbonNames := h.wf.ports _ vBs (bin, false) (by simp [cornerNode])
  -- no strip of the drawing reads `bin`
  have notBin := binYs
  -- the nodes of the new drawing outside the drawing are new nodes of the slide, all of them coupons
  have newNode : ∀ v ∈ s'.1.2.2, v ∉ s.1.2.2 → v ∈ R' := fun v hv hvS => by
    rw [h.nodes_eq, List.mem_append] at hv
    exact hv.resolve_left fun hv' => hvS ((eraseAll_sublist' _ _).subset hv')
  have coupons : ∀ v ∈ R', ∃ l, v.1 = .inl l := T.slideNewNodesAfterPlane_coupons
  -- the words of the two host ribbons
  obtain ⟨wb₀s, wbins⟩ := T.slideAfterRegion_hosts h b₀New
  have wbin' : macroWord s'.1 bin = [(T.L.host,false)] := by rw [wbins, wbin]
  have wb₀' : macroWord s'.1 b₀ = [(T.L.host,false)] := by rw [wb₀s, whmid]
  -- the moved ribbons carry no old letter and only coupons read them
  have moved : ∀ e, Equiv.swap b₀ bin e ≠ e → (∀ a ∈ macroWord s'.1 e, a.1 ∉ T.oldLetters) ∧
      ∀ v ∈ s'.1.2.2, ∀ q ∈ v.2, q.1 = e → ∃ l, v.1 = .inl l := by
    intro e he
    have eb : e = b₀ ∨ e = bin := by
      by_cases h₁ : e = b₀
      · exact Or.inl h₁
      by_cases h₂ : e = bin
      · exact Or.inr h₂
      exact absurd (fix e h₁ h₂) he
    refine ⟨fun a ha => ?_, fun v hv q hq hqe => ?_⟩
    · rcases eb with he' | he' <;> rw [he'] at ha
      · rw [wb₀', List.mem_singleton] at ha
        rw [ha]
        exact hostOld
      · rw [wbin', List.mem_singleton] at ha
        rw [ha]
        exact hostOld
    · by_cases hvS : v ∈ s.1.2.2
      · rcases eb with he' | he'
        · have := h.wf.ports v hvS q hq
          rw [hqe, he'] at this
          exact absurd this b₀New
        · exact binCoupons v hvS q hq (hqe.trans he')
      · exact coupons v (newNode v hv hvS)
  -- the exchange fixes the `Y` ribbons of every strip
  have fixY : ∀ v ∈ s'.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut →
        Equiv.swap b₀ bin yIn = yIn ∧ Equiv.swap b₀ bin yOut = yOut := by
    intro v hv sh legIn yIn yOut legOut hvs
    by_cases hvS : v ∈ s.1.2.2
    · have hIn : yIn ∈ s.1.ribbonNames := h.wf.ports v hvS (yIn, false) (by rw [hvs]; simp [stripNode])
      have hOut : yOut ∈ s.1.ribbonNames := h.wf.ports v hvS (yOut, true) (by rw [hvs]; simp [stripNode])
      obtain ⟨n₁, n₂⟩ := notBin v hvS sh legIn yIn yOut legOut hvs
      exact ⟨fix _ (fun e => b₀New (e ▸ hIn)) n₁, fix _ (fun e => b₀New (e ▸ hOut)) n₂⟩
    · have ymb₀ : ym ≠ b₀ := Ne.symm b₀ym
      have ymBin : ym ≠ bin := fun e => ymNew (e ▸ binS)
      obtain ⟨y₁Bin, y₂Bin⟩ := notBin _ vAs s₀ ℓA y₁ y₂ nA rfl
      rcases T.mem_slideNewNodesAfterPlane.mp (newNode v hv hvS) with rfl | rfl | rfl | rfl | hl | rfl | rfl | rfl
      · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
          simp only [copyNode, List.mem_map] at hq
          obtain ⟨_, _, rfl⟩ := hq
          rfl) _ _ _ _ _)
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
        obtain ⟨-, -, rfl, -, rfl⟩ := hvs
        exact ⟨fix _ ymb₀ ymBin, fix _ (fun e => b₀New (e ▸ yS₂)) y₂Bin⟩
      · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
      · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
          simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> rfl) _ _ _ _ _)
      · exact absurd (h.nodes _ (T.mem_slideAfterOld.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))))
          hvS
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
        obtain ⟨-, -, rfl, -, rfl⟩ := hvs
        exact ⟨fix _ (fun e => b₀New (e ▸ yS₁)) y₁Bin, fix _ ymb₀ ymBin⟩
      · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
      · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  obtain ⟨o, j, n⟩ := T.renameStep_labels listOne tsrc s' s'' (Equiv.swap b₀ bin) hd hst hw moved
  exact ⟨o, j, n, stripLabels_rename T (Equiv.swap b₀ bin) hd hst hw fixY⟩

end RegionItems

/-- **The region step of a plane slide of a leaf after the corner of `A` keeps the labels** (Section 14): the
items of a writer step, from the replay of `y₁` along its word and nothing on `ym`. -/
theorem slideAfterRegion_labels (s : MacroState) (s₀ : Bool) (f : FringeLeaf) (hs : f.shore = s₀)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (W : Word) (others : List ℕ) (wf : s.1.WellFormed)
    (sub : (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others).Subperm s.1.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ s.1.ribbonNames) (b₀New : b₀ ∉ s.1.ribbonNames) (gNew : g ∉ s.1.ribbonNames)
    (wℓ : macroWord s.1 ℓA = [(T.L.strand s₀,false)]) (wn : macroWord s.1 nA = [(T.L.strand s₀,false)])
    (wr : macroWord s.1 rB = [(T.L.strand s₀,false)])
    (whin : macroWord s.1 hin = [(T.L.host,false)]) (whmid : macroWord s.1 hmid = [(T.L.host,false)])
    (whout : macroWord s.1 hout = [(T.L.host,false)]) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (wbout : macroWord s.1 bout = [(T.L.host,false)])
    (wy₁ : macroWord s.1 y₁ = W) (wy₂ : macroWord s.1 y₂ = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (basedW : PathChain T.letterPath 1 W)
    (member : f.decoder ∈ T.decoders f.shore) (flags : ∀ l ∈ f.links, l.2.2.2 = true)
    (chain : ChainWords (macroWord s.1) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links)
    (oldInput : ∀ a ∈ macroWord s.1 f.input, a.1 ∈ T.oldLetters)
    (rec : WiringWellFormed (s.wiring ++ slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y₁).length ≤ (macroWord s.1 y₁).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring ym = []) :
    RegionStep s (s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) []
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g) ∧
    LocalJoins T listOne tsrc s
      (s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)
      (T.slideAfterOld s₀ f ℓA nA rB y₁ y₂ hin hmid bin bout others)
      (T.slideNewNodesAfterPlane s₀ f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
      (slideFresh s.1 f nA rB ℓA ym y₁ b₀ hmid g) ∧
    OriginsInDrawing T s
      (s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))
      (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym) ∧
    NewNodeStarts T listOne tsrc s
      (s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym)) ∧
    (StripLabels T s → StripLabels T
      (s.afterMove (T.slideAfterRegion s.1 s₀ f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
        (slideEvents (fun e => (macroWord s.1 e).length) y₁ ym))) := by
  have h := T.slideAfterRegion_step s s₀ f hs ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g W others wf sub fin fout nd
    othersOut ymNew b₀New gNew wℓ wn wr whin whmid whout wbin wbout wy₁ wy₂ oldW basedW member flags chain oldInput rec
  have wleg : macroWord s.1 f.leg = [(T.L.strand f.shore,false)] := chain.1 f.leg (head_mem_linkLegs _ _)
  exact ⟨h, T.slideAfterRegion_joins listOne tsrc h ymNew,
    T.slideAfterRegion_origins h ymNew b₀New gNew whmid wleg hlen hfresh,
    T.slideAfterRegion_starts listOne tsrc h b₀New gNew fout wℓ wr whin whmid whout wbin wbout wleg,
    T.slideAfterRegion_strips h ymNew hlen hfresh⟩

end ReplayTable

end SymPlGH.Record.Direct
