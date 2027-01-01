module

public import SymPlGH.Even.Direct.PassStepLabels
public import SymPlGH.Even.Direct.NodeStartLeaving

/-!
# The node starts of the corner pass

Lemmas 14.8 and 14.34 (a strand starts at a leg of a bounded coupon where it
leaves the coupon). The corner pass replaces the decoder of every passed leaf by one reading the renamed copy `σ e` of
its input `e`; the copy carries the labelled letters of `e`, so the decoder starts strands at the letters of `σ e`
exactly where the old decoder started them at the letters of `e` (`startsAtPort_rename`). The other new nodes start no
strand at an old letter: the junctions join every letter to its mirror, the strips are passages, and the corners read
strand and host letters only.

A letter at which a node starts a strand through a port carries the flag of the port (`leaving_flag`). The input of a
decoder is a ribbon of old letters with two ports, one with each flag (`flag_count`), so no other node of the drawing
reads it unflagged, and no node of both drawings starts a strand where the old decoder did. So the node starts of the
pass continue those of the state (`ReplayTable.passStep_starts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The starts of a coupon node at one of its ports. -/
def startsAtPort (p : MacroState) (q : ℕ × Bool) : List (ℕ × ℕ) :=
  ((portPlaces p q).zip (portLabels p q)).filterMap fun z => if z.2.2.2 then some z.1 else none

/-- **The starts at a port read again under another name** are renamed, when the places are renamed and the labelled
segments kept. -/
theorem startsAtPort_rename {p p' : MacroState} {q q' : ℕ × Bool} (r : ℕ)
    (hpl : portPlaces p' q' = (portPlaces p q).map fun x => (r, x.2)) (hlab : portLabels p' q' = portLabels p q) :
    startsAtPort p' q' = (startsAtPort p q).map fun x => (r, x.2) := by
  unfold startsAtPort
  rw [hpl, hlab, List.zip_map_left, List.filterMap_map, List.map_filterMap]
  congr 1
  funext z
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  split <;> rfl

/-- **A letter at which a node starts a strand through a port carries the flag of the port**: the labelled segment
leaves the node exactly where the letter is read with the flag of the port. -/
theorem leaving_flag {p : MacroState} {q : ℕ × Bool} (hlen : (portPlaces p q).length = (portLabels p q).length)
    {i : ℕ} {x : ℕ × ℕ} {z : LabelSeg} (hx : (portPlaces p q)[i]? = some x) (hz : (portLabels p q)[i]? = some z)
    (hl : z.2.2 = true) :
    x.1 = q.1 ∧ ∃ t, (replayRecord (startsLabelled p.strands) p.wiring x.1)[x.2]? = some t ∧ t.1.2 = q.2 := by
  obtain ⟨e, b⟩ := q
  have hi : i < (macroWord p.1 e).length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rwa [length_portPlaces] at this
  have hn : (macroWord p.1 e).length = (replayRecord (startsLabelled p.strands) p.wiring e).length := by
    rw [length_portPlaces, portLabels_eq_labelsAt, length_labelsAt] at hlen
    exact hlen
  cases b
  · simp only [portPlaces, Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_range hi,
      Option.map_some] at hx
    obtain rfl := Option.some.inj hx
    simp only [portLabels, Bool.false_eq_true, ↓reduceIte, List.getElem?_map] at hz
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨rfl, t, ht, by simpa using hl⟩
  · simp only [portPlaces, ↓reduceIte] at hx
    rw [List.getElem?_reverse' (j := (macroWord p.1 e).length - 1 - i) (by simp; omega), List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some] at hx
    obtain rfl := Option.some.inj hx
    simp only [portLabels, ↓reduceIte, dualLabels] at hz
    rw [List.getElem?_reverse' (j := (replayRecord (startsLabelled p.strands) p.wiring e).length - 1 - i)
      (by simp; omega), List.getElem?_map, List.getElem?_map, Option.map_map] at hz
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hz
    refine ⟨rfl, t, ?_, ?_⟩
    · show (replayRecord (startsLabelled p.strands) p.wiring e)[(macroWord p.1 e).length - 1 - i]? = some t
      rw [hn]
      exact ht
    · simpa [LabelSeg.dual] using hl

/-- The names of a list of ports count each name once for each of its two flags. -/
theorem count_fst_ports (P : List (ℕ × Bool)) (e : ℕ) :
    (P.map Prod.fst).count e = P.count (e, false) + P.count (e, true) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
      obtain ⟨a, b⟩ := q
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Prod.mk.injEq]
      by_cases ha : a = e
      · subst ha
        cases b <;> simp <;> omega
      · simp [ha]

/-- **A ribbon with a port of each flag has no third port**: two nodes at two places of a well-formed drawing reading a
ribbon with one flag, and a port of the ribbon with the other flag, are three ports. -/
theorem flag_count {m : Macro} (wf : m.WellFormed) {d u : MacroVertex} (sub : [d, u].Subperm m.2.2) {e : ℕ} {b : Bool}
    (hd : (e, b) ∈ d.2) (hu : (e, b) ∈ u.2) (hother : (e, !b) ∈ m.2.2.flatMap Prod.snd) : False := by
  have named : e ∈ m.ribbonNames := wf.ports d (sub.subset List.mem_cons_self) _ hd
  have two := wf.twice e named
  have hP : (m.2.2.flatMap fun v => v.2.map Prod.fst) = (m.2.2.flatMap Prod.snd).map Prod.fst := by
    rw [List.map_flatMap]
  rw [hP, count_fst_ports] at two
  have c₂ : 2 ≤ (m.2.2.flatMap Prod.snd).count (e, b) := by
    obtain ⟨l, hp, hs⟩ := sub
    have h₁ : ([d, u].flatMap Prod.snd).count (e, b) ≤ (m.2.2.flatMap Prod.snd).count (e, b) := by
      rw [← (hp.flatMap_right Prod.snd).count_eq]
      exact (hs.flatMap Prod.snd).count_le _
    have h₂ : 2 ≤ ([d, u].flatMap Prod.snd).count (e, b) := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      have := List.count_pos_iff.mpr hd
      have := List.count_pos_iff.mpr hu
      omega
    omega
  have c₁ : 1 ≤ (m.2.2.flatMap Prod.snd).count (e, !b) := List.count_pos_iff.mpr hother
  cases b <;> simp only [Bool.not_false, Bool.not_true] at c₁ <;> omega


/-- **The leaves of a shifted path** are leaves of the path with other host ribbons: the first starts at `a`, the last
ends at `h`, and the others keep their host ribbons. -/
theorem shiftPath_mem (h : ℕ) : ∀ (L : List FringeLeaf) (a : ℕ), ∀ f' ∈ shiftPath a h L, ∃ f ∈ L,
    f'.shore = f.shore ∧ f'.decoder = f.decoder ∧ f'.input = f.input ∧ f'.leg = f.leg ∧ f'.links = f.links ∧
      (f'.hostIn = a ∨ ∃ g ∈ L, f'.hostIn = g.hostIn) ∧ (f'.hostOut = h ∨ ∃ g ∈ L, f'.hostOut = g.hostOut)
  | [], _, _, hf => absurd hf List.not_mem_nil
  | [f], a, f', hf => by
      simp only [shiftPath, List.mem_singleton] at hf
      subst hf
      exact ⟨f, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  | f :: g :: rest, a, f', hf => by
      simp only [shiftPath, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨f, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr ⟨f, List.mem_cons_self, rfl⟩⟩
      · obtain ⟨f₀, hf₀, e₁, e₂, e₃, e₄, e₅, hin, hout⟩ :=
          shiftPath_mem h (g :: rest) g.hostIn f' hf
        refine ⟨f₀, List.mem_cons_of_mem _ hf₀, e₁, e₂, e₃, e₄, e₅, ?_, ?_⟩
        · rcases hin with hin | ⟨g', hg', hin⟩
          · exact Or.inr ⟨g, List.mem_cons_of_mem _ List.mem_cons_self, hin⟩
          · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hin⟩
        · rcases hout with hout | ⟨g', hg', hout⟩
          · exact Or.inl hout
          · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hout⟩

/-- The leg at the end of a chain does not depend on its `Y` ribbons. -/
theorem linkEnd_renameYs (σ : ℕ → ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    linkEnd prev (links.map fun l => (σ l.1, σ l.2.1, l.2.2.1, l.2.2.2)) = linkEnd prev links
  | _, [] => rfl
  | _, (_, _, nx, _) :: rest => by
      simp only [List.map_cons, linkEnd]
      exact linkEnd_renameYs σ nx rest

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The renamed decoder starts strands at its renamed input where the old decoder started them at its input**, its
leg carrying a strand letter only. -/
theorem decoderStarts_rename {p p' : MacroState} (d e e' leg : ℕ) (strand : ℕ) (hst : strand ∉ T.oldLetters)
    (hw : macroWord p'.1 e' = macroWord p.1 e)
    (hrep : replayRecord (startsLabelled p'.strands) p'.wiring e' = replayRecord (startsLabelled p.strands) p.wiring e)
    (hleg : macroWord p'.1 leg = [(strand, false)]) {x : ℕ × ℕ}
    (hx : x ∈ nodeStartsAt T listOne tsrc p' (decoderNode d e' leg)) (old : OldPlace T p' x) :
    ∃ k, x = (e', k) ∧ (e, k) ∈ nodeStartsAt T listOne tsrc p (decoderNode d e leg) := by
  have hpl : portPlaces p' (e', false) = (portPlaces p (e, false)).map fun x => (e', x.2) := by
    simp only [portPlaces, Bool.false_eq_true, ↓reduceIte, List.map_map]
    rw [hw]
    rfl
  have hlab : portLabels p' (e', false) = portLabels p (e, false) := by
    simp only [portLabels, Bool.false_eq_true, ↓reduceIte]
    rw [hrep]
  have hre := startsAtPort_rename e' hpl hlab
  simp only [nodeStartsAt, decoderNode] at hx ⊢
  split_ifs at hx ⊢ with hl
  · exact absurd hx List.not_mem_nil
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · have hx' : x ∈ startsAtPort p' (e', false) := hx
    rw [hre] at hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
    have hy1 : y.1 = e := by
      obtain ⟨z, hz, hzy⟩ := List.mem_filterMap.mp hy
      split_ifs at hzy
      obtain rfl := Option.some.inj hzy
      exact (mem_portPlaces (List.of_mem_zip hz).1).1
    obtain ⟨y₁, y₂⟩ := y
    simp only at hy1
    subst hy1
    exact ⟨y₂, rfl, Or.inl hy⟩
  · exfalso
    obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
    split_ifs at hzx
    obtain rfl := Option.some.inj hzx
    have hxl := (mem_portPlaces (List.of_mem_zip hz).1).1
    obtain ⟨c, hc, hold⟩ := old
    rw [hxl, hleg] at hc
    rw [List.mem_singleton.mp (List.mem_of_getElem? hc)] at hold
    exact hst hold


/-- **An element left after erasing a list it belongs to occurs twice.** -/
theorem pair_subperm_of_eraseAll {α : Type} [DecidableEq α] {v : α} : ∀ (l R : List α), v ∈ eraseAll l R →
    v ∈ R → [v, v].Subperm l
  | _, [], _, hR => absurd hR List.not_mem_nil
  | l, r :: rs, hl, hR => by
      rw [eraseAll] at hl
      by_cases hv : v ∈ rs
      · exact (pair_subperm_of_eraseAll (l.erase r) rs hl hv).trans (List.erase_sublist ..).subperm
      · have hvr : v = r := by simpa [hv] using hR
        subst hvr
        have h₁ : v ∈ l.erase v := (eraseAll_sublist' _ _).subset hl
        exact ((List.subperm_cons v).mpr (List.singleton_subperm_iff.mpr h₁)).trans
          (List.perm_cons_erase (List.mem_of_mem_erase h₁)).symm.subperm

section Pass

variable {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B B' e₀ : ℕ}
  {tmp : ℕ → ℕ}

/-- **The old decoders are no new nodes of the pass**: a decoder of the shifted path reads a renamed input. -/
theorem passStep_oldDecoder_not_new
    (σNew : ∀ e ∈ fs.flatMap leafOld, σ e ∉ st.1.ribbonNames) {f : FringeLeaf} (inS : f.input ∈ st.1.ribbonNames)
    (w : ℕ) :
    decoderNode f.decoder f.input f.leg ∉ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w := by
  intro hm
  unfold bundlePassNodes at hm
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.mem_flatMap] at hm
  rcases hm with (hm | hm | hm) | ⟨f', hf', hm⟩ | hm
  · exact absurd (congrArg Prod.fst hm) (by simp [decoderNode, bundleNode])
  · exact absurd (congrArg (fun v => v.2.length) hm) (by simp [decoderNode, stripNode])
  · exact absurd (congrArg Prod.fst hm) (by simp [decoderNode, unbundleNode])
  · obtain ⟨f₁, hf₁, -, -, ein, -, -, -, -⟩ := shiftPath_mem h₀ _ a f' hf'
    obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hf₁
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hm
    rcases hm with hm | hm | hm
    · have hp := congrArg (fun v => v.2) hm
      simp only [decoderNode, List.cons.injEq, Prod.mk.injEq, and_true] at hp
      rw [hp.1, ein] at inS
      exact σNew f₂.input (List.mem_flatMap.mpr ⟨f₂, hf₂, List.mem_cons_self⟩) inS
    · obtain ⟨l, -, legIn, legOut, e, -⟩ := linkNodes_strip_rename (T.strip f'.shore) id f'.leg f'.links _ hm
      exact absurd (congrArg (fun v => v.2.length) e) (by simp [decoderNode, stripNode])
    · exact absurd (congrArg (fun v => v.2.length) hm) (by simp [decoderNode, cornerNode])
  · exact absurd (congrArg (fun v => v.2.length) hm) (by simp [decoderNode, cornerNode])

/-- **No node of both drawings starts a strand where an old decoder did** (Section 14): the decoder input has a port of
each flag, the decoder leaves it unflagged at the letter, and a node starting a strand there reads it unflagged too,
which makes three ports. -/
theorem passStep_keptStarts
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (σNew : ∀ e ∈ fs.flatMap leafOld, σ e ∉ st.1.ribbonNames)
    (hlen_owners : ∀ u ∈ st.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2,
      (portPlaces st q).length = (portLabels st q).length)
    {f : FringeLeaf} (hf : f ∈ fs)
    (lensIn : (replayRecord (startsLabelled st.strands) st.wiring f.input).length = (macroWord st.1 f.input).length)
    (opp : (f.input, true) ∈ st.1.2.2.flatMap Prod.snd) (legNe : f.leg ≠ f.input)
    {k : ℕ} (hk : (f.input, k) ∈ nodeStartsAt T listOne tsrc st (decoderNode f.decoder f.input f.leg)) :
    ∀ u ∈ st'.1.2.2, u ∈ st.1.2.2 → (f.input, k) ∉ nodeStartsAt T listOne tsrc st u := by
  have d₀R : decoderNode f.decoder f.input f.leg ∈
      cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T) :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩)
  have d₀s := h.nodes _ d₀R
  have inS : f.input ∈ st.1.ribbonNames := h.wf.ports _ d₀s (f.input, false) (by simp [decoderNode])
  -- the ports on the decoder input carry as many labelled segments as places
  have hlenAt : ∀ q : ℕ × Bool, q.1 = f.input → (portPlaces st q).length = (portLabels st q).length := fun q hq => by
    rw [length_portPlaces, portLabels_eq_labelsAt, length_labelsAt, hq, lensIn]
  -- the decoder leaves the letter through its unflagged input
  obtain ⟨q₀, hq₀, i₀, z₀, hx₀, hz₀, hl₀⟩ := mem_nodeStartsAt_leaving_of_owners T listOne tsrc
    (fun recipe hr => by simp [decoderNode] at hr) hk
  obtain ⟨e₀', t₀, ht₀, hb₀⟩ := leaving_flag (hlenAt q₀ (mem_portPlaces (List.mem_of_getElem? hx₀)).1.symm) hx₀ hz₀ hl₀
  have hq₀' : q₀ = (f.input, false) := by
    simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq₀
    rcases hq₀ with rfl | rfl
    · rfl
    · exact absurd e₀'.symm legNe
  intro u hu' hus hku
  obtain ⟨q, hq, i, z, hx, hz, hl⟩ := mem_nodeStartsAt_leaving_of_owners T listOne tsrc (hlen_owners u hus) hku
  obtain ⟨e₁, t, ht, hb⟩ := leaving_flag (hlenAt q (mem_portPlaces (List.mem_of_getElem? hx)).1.symm) hx hz hl
  have htt : t = t₀ := Option.some.inj (ht.symm.trans ht₀)
  subst htt
  rw [hq₀'] at hb₀
  have hqf : q = (f.input, false) := by
    obtain ⟨q₁, q₂⟩ := q
    simp only at e₁ hb hb₀
    rw [← e₁, ← hb, hb₀]
  rw [hqf] at hq
  -- the decoder and the node are two places of the drawing
  have sub : [decoderNode f.decoder f.input f.leg, u].Subperm st.1.2.2 := by
    by_cases hud : u = decoderNode f.decoder f.input f.leg
    · subst hud
      have hR' : decoderNode f.decoder f.input f.leg ∉
          bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)) :=
        T.passStep_oldDecoder_not_new σNew inS _
      rw [h.nodes_eq, List.mem_append] at hu'
      exact pair_subperm_of_eraseAll _ _ (hu'.resolve_right hR') d₀R
    · exact (List.nodup_cons.mpr ⟨by simpa using Ne.symm hud, List.nodup_singleton _⟩).subperm (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact d₀s
        · exact hus)
  exact flag_count h.wf sub (by simp [decoderNode]) hq opp

/-- **The new nodes of the corner pass start strands at old letters only at the renamed inputs of the decoders**, where
the old decoders started them at the inputs: the junctions join every letter to its mirror, the strips are passages,
and the corners read strand and host letters only. -/
theorem passStep_newStarts
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e)
    (repσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (startsLabelled st'.strands) st'.wiring (σ e) =
      replayRecord (startsLabelled st.strands) st.wiring e)
    (gWord : macroWord st'.1 g = macroWord st.1 ℓ) (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)])
    (wa : macroWord st.1 a = [(T.L.host,false)]) (wh₀ : macroWord st.1 h₀ = [(T.L.host,false)])
    (hostWords : ∀ f ∈ fs, macroWord st.1 f.hostIn = [(T.L.host,false)] ∧ macroWord st.1 f.hostOut = [(T.L.host,false)])
    (legWords : ∀ f ∈ fs, ∀ e ∈ linkLegs f.leg f.links, macroWord st.1 e = [(T.L.strand f.shore,false)])
    {v : MacroVertex} (hv : v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)))
    {x : ℕ × ℕ} (hx : x ∈ nodeStartsAt T listOne tsrc st' v) (old : OldPlace T st' x) :
    ∃ f ∈ fs, ∃ k, x = (σ f.input, k) ∧
      (f.input, k) ∈ nodeStartsAt T listOne tsrc st (decoderNode f.decoder f.input f.leg) := by
  obtain ⟨kept, wB, wB'⟩ := T.passStep_bundleWords h BNew B'New
  have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
  have inS' : ∀ u ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)), u ∈ st'.1.2.2 :=
    fun u hu => by rw [h.nodes_eq]; exact List.mem_append_right _ hu
  have hR : ∀ u ∈ cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T), u ∈ st.1.2.2 := h.nodes
  have inI := T.passStep_internalIn st.1 h.wf s ℓ a h₀ fs hR
  -- the ribbons of the region keep their words
  have keptWord : ∀ e, e ∈ st.1.ribbonNames → e ∈ st'.1.ribbonNames → macroWord st'.1 e = macroWord st.1 e :=
    fun e hs hs' => (h.both_ribbon hs' hs).1
  have aIn : a ∈ st.1.ribbonNames := h.wf.ports _ (hR _ List.mem_cons_self) (a, false) (by simp [cornerNode])
  have hostIn' : ∀ f ∈ fs, f.hostIn ∈ st.1.ribbonNames := fun f hf =>
    inI _ (hostIn_mem_pathInternal fs h₀ b pathOld f hf)
  have hostOut' : ∀ f ∈ fs, f.hostOut ∈ st.1.ribbonNames := fun f hf => by
    obtain ⟨v₀, hv₀, hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f f.hostOut List.mem_cons_self)
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    exact hqe ▸ h.wf.ports v₀ (hR _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f, hf, hv₀⟩))) q hq
  obtain ⟨fL, hfL, hfLb⟩ : ∃ f ∈ fs, f.hostOut = b := by
    rcases List.eq_nil_or_concat fs with h' | ⟨L, f, hfs⟩
    · exact absurd h' fsne
    · have hb := pathFinish_of_hostPath fs h₀ b pathOld
      rw [hfs] at hb
      simp only [pathFinish, List.concat_eq_append, List.getLast?_concat, Option.map_some,
        Option.getD_some] at hb
      exact ⟨f, by rw [hfs]; simp, hb⟩
  have bIn : b ∈ st.1.ribbonNames := hfLb ▸ hostOut' fL hfL
  have wb : macroWord st.1 b = [(T.L.host,false)] := hfLb ▸ (hostWords fL hfL).2
  -- no old letter on a port read only with strand and host words
  have no_old : ∀ (w : MacroVertex), (∀ q ∈ w.2, ∀ c ∈ macroWord st'.1 q.1, c.1 ∉ T.oldLetters) →
      x ∈ nodeStartsAt T listOne tsrc st' w → False := fun w hw hxw =>
    not_oldPlace_of_ports T listOne tsrc hw hxw old
  have hostNo : ∀ e, e ∈ st.1.ribbonNames → e ∈ st'.1.ribbonNames → macroWord st.1 e = [(T.L.host,false)] →
      ∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters := fun e hs hs' hw c hc => by
    rw [keptWord e hs hs', hw, List.mem_singleton] at hc
    rw [hc]
    exact hostOld
  have strandNo : ∀ e t, e ∈ st.1.ribbonNames → e ∈ st'.1.ribbonNames → macroWord st.1 e = [(T.L.strand t,false)] →
      ∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters := fun e t hs hs' hw c hc => by
    rw [keptWord e hs hs', hw, List.mem_singleton] at hc
    rw [hc]
    exact T.strand_not_old t
  -- the lengths of the junctions
  have ww : st'.1.1.word (st.1.crossAt (pathCrossings fs)) = crossWord (macroWord st.1) (pathCrossings fs) := by
    rw [h.drawing]
    exact st.1.word_crossAt h.wf _ (fun x hx => (kept x ((pathCrossings_perm fs).subset hx)).1)
  have cpLen : (crossPlaces st' (pathCrossings fs)).length =
      (crossWord (macroWord st.1) (pathCrossings fs)).length := by
    rw [crossPlaces_eq, crossPos_congr (len := fun e => (macroWord st.1 e).length) fun q hq =>
      by rw [(kept q.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))).2.2.1],
      length_crossPos, length_crossWord]
  have cpσLen : (crossPlaces st' ((pathCrossings fs).map fun q => (σ q.1, q.2))).length =
      (crossWord (macroWord st.1) (pathCrossings fs)).length := by
    rw [crossPlaces_eq, crossPos_rename (fun e => (macroWord st.1 e).length) _ σ _ fun q hq =>
      by rw [σWord q.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))],
      List.length_map, length_crossPos, length_crossWord]
  unfold bundlePassNodes at hv
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.mem_flatMap] at hv
  rcases hv with (rfl | rfl | rfl) | ⟨f', hf', hvf⟩ | rfl
  · exfalso
    have hl : ((bundleNode e₀ (st.1.crossAt (pathCrossings fs)) B' (pathCrossings fs)).2.flatMap
        (portPlaces st')).length = 2 * (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length := by
      rw [bundleNode_places, List.length_append, List.length_reverse, length_portPlaces, cpLen, ww]
      simp only [wB']
      omega
    rw [show bundleNode e₀ (st.1.crossAt (pathCrossings fs)) B' (pathCrossings fs) =
      (.inr (junctionRecipe e₀ (st.1.crossAt (pathCrossings fs))),
        (bundleNode e₀ (st.1.crossAt (pathCrossings fs)) B' (pathCrossings fs)).2) from rfl,
      nodeStartsAt_junction T listOne tsrc st' _ _ _ hl] at hx
    exact absurd hx List.not_mem_nil
  · exfalso
    rw [nodeStartsAt_passage T listOne tsrc st' (l := T.strip s) rfl (Or.inr (by cases s <;> simp))] at hx
    exact absurd hx List.not_mem_nil
  · exfalso
    have hl : ((unbundleNode e₀ (st.1.crossAt (pathCrossings fs)) B σ (pathCrossings fs)).2.flatMap
        (portPlaces st')).length = 2 * (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length := by
      rw [unbundleNode_places, List.length_append, List.length_reverse, length_portPlaces, cpσLen, ww]
      simp only [wB]
      omega
    rw [show unbundleNode e₀ (st.1.crossAt (pathCrossings fs)) B σ (pathCrossings fs) =
      (.inr (junctionRecipe e₀ (st.1.crossAt (pathCrossings fs))),
        (unbundleNode e₀ (st.1.crossAt (pathCrossings fs)) B σ (pathCrossings fs)).2) from rfl,
      nodeStartsAt_junction T listOne tsrc st' _ _ _ hl] at hx
    exact absurd hx List.not_mem_nil
  · obtain ⟨f₁, hf₁, es, ed, ein, el, elk, hin, hout⟩ := shiftPath_mem h₀ _ a f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf₁
    simp only [renameLeaf] at es ed ein el elk
    have legS : ∀ e ∈ linkLegs f.leg f.links, e ∈ st.1.ribbonNames := fun e he =>
      inI _ (List.mem_cons_of_mem _ (legs_internal fs f hf e he))
    have hvf' : v ∈ FringeLeaf.nodes T f' := hvf
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hvf'
    rcases hvf' with rfl | hvs | rfl
    · -- the renamed decoder
      rw [ed, ein, el] at hx
      have legIn' : f.leg ∈ st'.1.ribbonNames := by
        have hm : decoderNode f'.decoder f'.input f'.leg ∈
            bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)) := by
          unfold bundlePassNodes
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f', hf', by
            simp [FringeLeaf.nodes]⟩))
        have := h.wf'.ports _ (inS' _ hm) (f'.leg, false) (by simp [decoderNode])
        rwa [el] at this
      have hleg : macroWord st'.1 f.leg = [(T.L.strand f.shore,false)] := by
        rw [keptWord _ (legS _ (head_mem_linkLegs _ _)) legIn', legWords f hf _ (head_mem_linkLegs _ _)]
      obtain ⟨k, rfl, hk⟩ := decoderStarts_rename T listOne tsrc f.decoder f.input (σ f.input) f.leg
        (T.L.strand f.shore) (T.strand_not_old f.shore) (σWord _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩))
        (repσ _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩)) hleg hx old
      exact ⟨f, hf, k, rfl, hk⟩
    · -- a strip is a passage
      exfalso
      rw [nodeStartsAt_passage T listOne tsrc st' (l := T.strip f'.shore) (linkNodes_label _ _ _ _ hvs)
        (Or.inr (by cases f'.shore <;> simp))] at hx
      exact absurd hx List.not_mem_nil
    · -- the corner reads strand and host letters
      exfalso
      refine no_old _ (fun q hq c hc => ?_) hx
      have hqS' : q.1 ∈ st'.1.ribbonNames := h.wf'.ports _ (inS' _ (by
        unfold bundlePassNodes
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f', hf', by
          simp [FringeLeaf.nodes]⟩)))) q hq
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [el, elk, linkEnd_renameYs] at hqS' hc
        exact strandNo _ f.shore (legS _ (linkEnd_mem _ _)) hqS' (legWords f hf _ (linkEnd_mem _ _)) c hc
      · rcases hin with hin | ⟨g', hg', hin⟩
        · rw [hin] at hqS' hc
          exact hostNo a aIn hqS' wa c hc
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
          simp only [renameLeaf] at hin
          rw [hin] at hqS' hc
          exact hostNo _ (hostIn' g₀ hg₀) hqS' (hostWords g₀ hg₀).1 c hc
      · rcases hout with hout | ⟨g', hg', hout⟩
        · rw [hout] at hqS' hc
          exact hostNo h₀ (inI h₀ List.mem_cons_self) hqS' wh₀ c hc
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
          simp only [renameLeaf] at hout
          rw [hout] at hqS' hc
          exact hostNo _ (hostOut' g₀ hg₀) hqS' (hostWords g₀ hg₀).2 c hc
  · -- the corner after the path reads the new leg and two host ribbons
    exfalso
    refine no_old _ (fun q hq c hc => ?_) hx
    have hqS' : q.1 ∈ st'.1.ribbonNames :=
      h.wf'.ports _ (inS' _ (by unfold bundlePassNodes; simp)) q hq
    simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [gWord, wℓ, List.mem_singleton] at hc
      rw [hc]
      exact T.strand_not_old s
    · exact hostNo h₀ (inI h₀ List.mem_cons_self) hqS' wh₀ c hc
    · exact hostNo b bIn hqS' wb c hc

/-- **The node starts of the corner pass continue those of the state** (Section 14): a renamed decoder starts strands at
its renamed input where the old decoder started them at its input, with their labels; distinct starts continue distinct
ones; the other new nodes start no strand at an old letter, and no node of both drawings starts a strand where an old
decoder did. -/
theorem passStep_starts
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (σNew : ∀ e ∈ fs.flatMap leafOld, σ e ∉ st.1.ribbonNames) (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e)
    (repσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (startsLabelled st'.strands) st'.wiring (σ e) =
      replayRecord (startsLabelled st.strands) st.wiring e)
    (gWord : macroWord st'.1 g = macroWord st.1 ℓ) (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)])
    (wa : macroWord st.1 a = [(T.L.host,false)]) (wh₀ : macroWord st.1 h₀ = [(T.L.host,false)])
    (hostWords : ∀ f ∈ fs, macroWord st.1 f.hostIn = [(T.L.host,false)] ∧ macroWord st.1 f.hostOut = [(T.L.host,false)])
    (legWords : ∀ f ∈ fs, ∀ e ∈ linkLegs f.leg f.links, macroWord st.1 e = [(T.L.strand f.shore,false)])
    (legNe : ∀ f ∈ fs, f.leg ≠ f.input)
    (hlen_owners : ∀ u ∈ st.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2,
      (portPlaces st q).length = (portLabels st q).length)
    (lens : ∀ e ∈ fs.flatMap leafOld,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length)
    (opp : ∀ f ∈ fs, (f.input, true) ∈ st.1.2.2.flatMap Prod.snd) :
    NewNodeStarts T listOne tsrc st st' := by
  let gfun : ℕ × ℕ → Option (ℕ × ℕ) := fun x =>
    ((fs.flatMap leafOld).find? fun e => σ e == x.1).map fun e => (e, x.2)
  have gσ : ∀ e ∈ fs.flatMap leafOld, ∀ k, gfun (σ e, k) = some (e, k) := by
    intro e he k
    have hs : ((fs.flatMap leafOld).find? fun e' => σ e' == σ e).isSome :=
      List.find?_isSome.mpr ⟨e, he, by simp⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hs
    have h₁ := List.find?_some he'
    have h₂ := List.mem_of_find?_eq_some he'
    simp only [beq_iff_eq] at h₁
    have h₃ : e' = e := List.inj_on_of_nodup_map ndσ h₂ he h₁
    show (((fs.flatMap leafOld).find? fun e' => σ e' == (σ e, k).1).map fun e' => (e', (σ e, k).2)) = some (e, k)
    simp only
    rw [he', h₃]
    rfl
  have newStarts := fun {v : MacroVertex} (hv : v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀
      (st.1.crossAt (pathCrossings fs))) {x : ℕ × ℕ} (hx : x ∈ nodeStartsAt T listOne tsrc st' v)
      (old : OldPlace T st' x) =>
    T.passStep_newStarts listOne tsrc h fsne pathOld BNew B'New σWord repσ gWord wℓ wa wh₀ hostWords legWords hv hx
      old
  have inOld : ∀ f ∈ fs, f.input ∈ fs.flatMap leafOld := fun f hf =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
  refine h.newNodeStarts T listOne tsrc gfun ?_ ?_ ?_
  · intro v hv _ x hx old y hy
    obtain ⟨f, hf, k, rfl, hk⟩ := newStarts hv hx old
    rw [gσ _ (inOld f hf) k] at hy
    obtain rfl := Option.some.inj hy
    refine ⟨List.mem_filter.mpr ⟨?_, ?_⟩, ?_,
      T.passStep_keptStarts listOne tsrc h σNew hlen_owners hf (lens _ (inOld f hf)) (opp f hf) (legNe f hf) hk⟩
    · rw [nodeStartPlaces_eq]
      exact List.mem_flatMap.mpr ⟨_, h.nodes _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩)), hk⟩
    · obtain ⟨c, hc, hold⟩ := old
      simp only [decide_eq_true_eq]
      exact ⟨c, by rw [show (f.input, k).1 = f.input from rfl, ← σWord _ (inOld f hf)]; exact hc, hold⟩
    · show ((replayRecord (startsLabelled st'.strands) st'.wiring (σ f.input))[k]?).map Prod.snd =
        ((replayRecord (startsLabelled st.strands) st.wiring f.input)[k]?).map Prod.snd
      rw [repσ _ (inOld f hf)]
  · intro v hv _ x hx v' hv' _ x' hx' old old' y hy hy'
    obtain ⟨f, hf, k, rfl, -⟩ := newStarts hv hx old
    obtain ⟨f', hf', k', rfl, -⟩ := newStarts hv' hx' old'
    rw [gσ _ (inOld f hf) k] at hy
    rw [gσ _ (inOld f' hf') k'] at hy'
    have e := hy.trans hy'.symm
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    rw [e.1, e.2]
  · intro v hv _ x hx old hnone
    obtain ⟨f, hf, k, rfl, -⟩ := newStarts hv hx old
    rw [gσ _ (inOld f hf) k] at hnone
    exact absurd hnone (by simp)

end Pass

end ReplayTable

end SymPlGH.Record.Direct
