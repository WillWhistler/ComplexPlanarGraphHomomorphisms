module

public import SymPlGH.Even.Direct.StemClearLabels
public import SymPlGH.Even.Direct.StepCarries
public import SymPlGH.Even.Direct.StemBundleStep

/-!
# The labels through the bundling of a chain of strips

See Section 14. The bundling of a chain
of strips into one strip (`ReplayTable.bundleChainStep`), with the events of a clearing without moved strips
(`clearEvents` on the empty chain), is one step in region form (`ReplayTable.bundleChainStep_regionStep`): the strips of
the chain are replaced by the bundling junction, the strip of the bundled wires and the unbundling junction
(`ReplayTable.bundleNodes`), the internal legs are removed and the two bundled wires are new.

It carries the labels as the clearing does (`ReplayTable.bundleChainStep_carriesOwners`): the `Y` ribbons of the chain
keep their words and the bundled wires carry the concatenated word of the crossings (`ReplayTable.bundleStep_words`);
every letter of the new region is joined to its one origin, and a strip of the chain joined the letters of its two `Y`
ribbons, which the bundling junction, the strip of the bundled wires and the unbundling junction join again
(`ReplayTable.bundleStep_joins`); the labelled old letters come from the crossings with their labels
(`ReplayTable.bundleStep_origins`); the new nodes start no strand at an old letter (`ReplayTable.bundleStep_starts`);
the new strip carries equal replays (`ReplayTable.bundleStep_strips`); and the two junctions are typed by the labels of
their ports (`clearJunctions_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The new ribbons of a bundling with their word addresses: the two bundled wires at the concatenated word. -/
def bundleFresh (m : Macro) (links : List StripLink) (B B' : ℕ) : List (ℕ × ℕ) :=
  [(B, m.crossAt (chainCross links)), (B', m.crossAt (chainCross links))]

/-- The fresh ribbons of a bundled chain are the two bundle names. -/
theorem bundleFresh_names (m : Macro) (links : List StripLink) (B B' : ℕ) :
    (bundleFresh m links B B').map Prod.fst = [B, B'] := rfl

/-- A leg of a nonempty chain off its internal legs is its root or its end. -/
theorem linkLegs_outer (root : ℕ) (links : List StripLink) (ne : links ≠ []) :
    ∀ x ∈ linkLegs root links, x ∉ (linkLegs root links).tail.dropLast → x = root ∨ x = linkEnd root links := by
  intro x hx hI
  rw [linkLegs_split root links ne] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · rcases List.mem_append.mp hx with hx | hx
    · exact absurd hx hI
    · exact Or.inr (List.mem_singleton.mp hx)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The new nodes of a bundling: the bundling junction, the strip of the bundled wires and the unbundling junction. -/
def bundleNodes (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ w : ℕ) : List MacroVertex :=
  [bundleNode e₀ w B' (chainCross links), stripNode (T.strip s) root B B' (linkEnd root links),
    unbundleNode e₀ w B (chainPartner links) (chainCross links)]

/-- **The internal legs of a chain have both ports at its strips.** -/
theorem bundleRegion_count (s : Bool) (root : ℕ) (links : List StripLink) (ne : links ≠ [])
    (nd : (linkLegs root links ++ chainYs links).Nodup) :
    ∀ x ∈ (linkLegs root links).tail.dropLast, (portList (linkNodes (T.strip s) root links)).count x = 2 := by
  have Lfull := linkLegs_split root links ne
  set L := linkLegs root links with hL
  set I := L.tail.dropLast with hI
  set ℓ := linkEnd root links with hℓ
  have dropEq : L.dropLast = root :: I := by
    rw [Lfull, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]
  have tailEq : L.tail = I ++ [ℓ] := by rw [Lfull]; rfl
  obtain ⟨ndL, ndY, disjLY⟩ := List.nodup_append.mp nd
  have ndL' : (root :: (I ++ [ℓ])).Nodup := Lfull ▸ ndL
  obtain ⟨rootNot, ndIℓ⟩ := List.nodup_cons.mp ndL'
  have ndI : I.Nodup := (List.nodup_append.mp ndIℓ).1
  have rI : root ∉ I := fun h => rootNot (List.mem_append_left _ h)
  have ndRI : (root :: I).Nodup := List.nodup_cons.mpr ⟨rI, ndI⟩
  have perm := List.perm_iff_count.mp (linkNodes_portList (T.strip s) root links)
  intro x hx
  have xL : x ∈ L := by rw [Lfull]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have xY : x ∉ chainYs links := fun h => disjLY x xL x h rfl
  have xr : x ≠ root := fun e => rI (e ▸ hx)
  rw [perm x, ← hL, dropEq, tailEq, List.count_append, List.count_append, List.count_append]
  have c₁ : (root :: I).count x = 1 := List.count_eq_one_of_mem ndRI (List.mem_cons_of_mem _ hx)
  have c₂ : I.count x = 1 := List.count_eq_one_of_mem ndI hx
  have c₃ : [ℓ].count x = 0 := List.count_eq_zero.mpr fun h =>
    (List.nodup_append.mp ndIℓ).2.2 x hx ℓ (List.mem_singleton_self ℓ) (List.mem_singleton.mp h)
  have c₄ : (links.flatMap fun l => [l.1, l.2.1]).count x = 0 := List.count_eq_zero.mpr xY
  omega

/-- **Every port of the strips of a chain off its internal legs is a port of the new nodes of its bundling**, with its
flag: the root and the end at the strip of the bundled wires, the outer `Y` ribbon of a link at the bundling junction,
the inner one at the unbundling junction. -/
theorem bundleRegion_ports (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ w : ℕ) (ne : links ≠ [])
    (ndOuter : (links.map linkOuter).Nodup) :
    ∀ v ∈ linkNodes (T.strip s) root links, ∀ q ∈ v.2, q.1 ∉ (linkLegs root links).tail.dropLast →
      ∃ v' ∈ T.bundleNodes s root links B B' e₀ w, q ∈ v'.2 := by
  have nB : bundleNode e₀ w B' (chainCross links) ∈ T.bundleNodes s root links B B' e₀ w := by
    simp [bundleNodes]
  have nS : stripNode (T.strip s) root B B' (linkEnd root links) ∈ T.bundleNodes s root links B B' e₀ w := by
    simp [bundleNodes]
  have nU : unbundleNode e₀ w B (chainPartner links) (chainCross links) ∈ T.bundleNodes s root links B B' e₀ w := by
    simp [bundleNodes]
  have inB : ∀ p ∈ chainCross links, (p.1, !p.2) ∈ (bundleNode e₀ w B' (chainCross links)).2 := fun p hp =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩)
  have inU : ∀ p ∈ chainCross links, (chainPartner links p.1, p.2) ∈
      (unbundleNode e₀ w B (chainPartner links) (chainCross links)).2 := fun p hp =>
    List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have legS : ∀ x ∈ linkLegs root links, x ∉ (linkLegs root links).tail.dropLast →
      ∃ v' ∈ T.bundleNodes s root links B B' e₀ w, (x, false) ∈ v'.2 := fun x hx hI => by
    rcases linkLegs_outer root links ne x hx hI with rfl | rfl
    · exact ⟨_, nS, by simp [stripNode]⟩
    · exact ⟨_, nS, by simp [stripNode]⟩
  intro v hv q hq hqI
  obtain ⟨⟨y₁, y₂, nx, fr⟩, hl, legIn, legOut, hIn, hOut, rfl⟩ := mem_linkNodes (T.strip s) root links v hv
  have cross : (linkOuter (y₁, y₂, nx, fr), !fr) ∈ chainCross links :=
    List.mem_map_of_mem (f := fun l => (linkOuter l, !l.2.2.2)) hl
  have partner := chainPartner_outer links ndOuter _ hl
  simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact legS legIn hIn hqI
  · cases fr
    · exact ⟨_, nB, by simpa [linkOuter] using inB _ cross⟩
    · have cross' : (y₂, false) ∈ chainCross links := by simpa [linkOuter] using cross
      have partner' : chainPartner links y₂ = y₁ := by simpa [linkOuter, linkInner] using partner
      exact ⟨_, nU, by rw [← partner']; exact inU _ cross'⟩
  · exact legS legOut hOut hqI
  · cases fr
    · have cross' : (y₁, true) ∈ chainCross links := by simpa [linkOuter] using cross
      have partner' : chainPartner links y₁ = y₂ := by simpa [linkOuter, linkInner] using partner
      exact ⟨_, nU, by rw [← partner']; exact inU _ cross'⟩
    · exact ⟨_, nB, by simpa [linkOuter] using inB _ cross⟩

/-- **The bundling of a chain is a step in region form** (Section 14): the strips of the chain
replaced by the bundling junction, the strip of the bundled wires and the unbundling junction, the internal legs
removed, the bundled wires new, with the events of a clearing without moved strips. -/
theorem bundleChainStep_regionStep (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ)
    (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed) (ne : links ≠ [])
    (hn : st.1.2.2.Perm (linkNodes (T.strip s) root links ++ X))
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames) (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B')
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')) :
    RegionStep st (st.afterMove (T.bundleChainStep st.1 s root links B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B'))
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (linkNodes (T.strip s) root links)
      (T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links))) (linkLegs root links).tail.dropLast
      (bundleFresh st.1 links B B') := by
  set E := clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B' with hE
  obtain ⟨-, wf', -⟩ := T.bundleChain_layout st.1 wf s root links ne X hn nd cw B B' e₀ BNew B'New BB' empty helen
  have subR : (linkNodes (T.strip s) root links).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have deq : (st.afterMove (T.bundleChainStep st.1 s root links B B' e₀) E).1 =
      (st.1.extendWords (crossNodes st.1.address st.1.1.length (chainCross links))).replaceRegion
        (linkNodes (T.strip s) root links) (T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)))
        (linkLegs root links).tail.dropLast (bundleFresh st.1 links B B') := rfl
  have names' : ∀ x ∈ (st.afterMove (T.bundleChainStep st.1 s root links B B' e₀) E).1.ribbonNames,
      x ∈ st.1.ribbonNames ∨ x ∈ [B, B'] := fun x hx => by
    rw [deq] at hx
    rcases (mem_names_replaceRegion _ _ _ _ _ _).mp hx with ⟨h₁, -⟩ | h₁
    · exact Or.inl h₁
    · exact Or.inr h₁
  have ndC := (List.nodup_append.mp nd).2.1
  have outerNd : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp ndC)).1
  have ndOut : (B :: (chainMiddles [] ++ [B'])).Nodup := by
    simp only [chainMiddles, List.nil_append]
    exact List.nodup_cons.mpr ⟨by simpa using BB', List.nodup_singleton _⟩
  exact {
    drawing := deq
    strands := rfl
    wiring := rfl
    record := rec
    once := writesOnce_of_outNames (clearEvents_outNames_nodup _ tmp links [] B B' inj
      (fun j => ⟨(tmpNe j).1, fun hj => by
        simp only [chainMiddles, List.nil_append, List.mem_singleton] at hj
        exact (tmpNe j).2 hj⟩) ndOut)
    wf := wf
    wf' := wf'
    nodes := fun v hv => subR.subset hv
    outside := fun v hvs hvR q hq hqI =>
      eraseAll_away st.1 wf _ subR q.1 (T.bundleRegion_count s root links ne nd q.1 hqI) v
        (mem_eraseAll_keep _ _ hvs hvR) (List.mem_map_of_mem hq)
    outputs := fun ev hev iv hiv hin => by
      rw [bundleFresh_names]
      rcases clearEvents_outputs _ _ _ _ _ _ ev hev iv hiv with h₁ | ⟨j, h₁⟩
      · simp only [chainMiddles, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at h₁ ⊢
        exact h₁
      · exfalso
        rw [h₁] at hin
        rcases names' _ hin with h₂ | h₂
        · exact tmpNew j h₂
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h₂
          rcases h₂ with h₂ | h₂
          · exact (tmpNe j).1 h₂
          · exact (tmpNe j).2 h₂
    inputs := fun ev hev iv hiv => by
      have hiv' : iv ∈ ev.2 := WiringEvent.mem_of_mem_inputs hiv
      rcases List.mem_append.mp hev with hev | hev
      · rcases bundleEvents_names _ tmp B _ ev hev iv hiv' with h₁ | ⟨p, hp, h₁⟩ | ⟨j, h₁⟩
        · exact Or.inr (Or.inr (h₁ ▸ BNew))
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
          obtain ⟨legIn, legOut, hmem⟩ := linkNodes_of_link (T.strip s) root links l hl
          refine Or.inr (Or.inl ⟨_, hmem, ?_⟩)
          rcases linkOuter_mem l with h₂ | h₂
          · exact ⟨(l.1, false), by simp [stripNode], by rw [h₁, h₂]⟩
          · exact ⟨(l.2.1, true), by simp [stripNode], by rw [h₁, h₂]⟩
        · exact Or.inr (Or.inr (h₁ ▸ tmpNew j))
      · simp only [contEvents, List.mem_map] at hev
        obtain ⟨w, -, rfl⟩ := hev
        simp only [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
        simp at hiv
        rw [hiv]
        exact Or.inr (Or.inr BNew)
    ports := T.bundleRegion_ports s root links B B' e₀ _ ne outerNd
    new := fun r hr => by
      left
      simp only [bundleFresh, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact BNew
      · exact B'New }

/-- **A bundling in region form**: the region step of `bundleChainStep_regionStep`. -/
abbrev BundleStep (st st' : MacroState) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ)
    (tmp : ℕ → ℕ) : Prop :=
  RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')
    (crossNodes st.1.address st.1.1.length (chainCross links)) (linkNodes (T.strip s) root links)
    (T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links))) (linkLegs root links).tail.dropLast
    (bundleFresh st.1 links B B')

section Bundle

variable {T} {st st' : MacroState} {s : Bool} {root : ℕ} {links : List StripLink} {B B' e₀ : ℕ} {tmp : ℕ → ℕ}

/-- **The words after the bundling** (Section 14): the `Y` ribbons of the chain are ribbons of both drawings that keep
their words and that no event writes, and the two bundled wires carry the concatenated word of the crossings. -/
theorem bundleStep_words (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup) (BNew : B ∉ st.1.ribbonNames)
    (B'New : B' ∉ st.1.ribbonNames) :
    (∀ e ∈ chainYs links, e ∈ st.1.ribbonNames ∧ e ∈ st'.1.ribbonNames ∧ macroWord st'.1 e = macroWord st.1 e ∧
      ∀ ev ∈ clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B', ∀ iv ∈ ev.outputs, iv.1 ≠ e) ∧
    ∀ y ∈ [B, B'], macroWord st'.1 y = crossWord (macroWord st.1) (chainCross links) := by
  have disLY := (List.nodup_append.mp nd).2.2
  have kept : ∀ e ∈ chainYs links, e ∈ st.1.ribbonNames ∧ e ∈ st'.1.ribbonNames := fun e he => by
    obtain ⟨l, hl, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨legIn, legOut, hmem⟩ := linkNodes_of_link (T.strip s) root links l hl
    obtain ⟨q, hq, hqe⟩ : ∃ q ∈ (stripNode (T.strip s) legIn l.1 l.2.1 legOut).2, q.1 = e := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl
      · exact ⟨(l.1, false), by simp [stripNode], rfl⟩
      · exact ⟨(l.2.1, true), by simp [stripNode], rfl⟩
    have off : q.1 ∉ (linkLegs root links).tail.dropLast := fun hI =>
      disLY _ (List.mem_of_mem_tail ((List.dropLast_sublist _).subset hI)) _ (hqe ▸ he) rfl
    obtain ⟨v', hv', hq'⟩ := h.ports _ hmem q hq off
    have hv's : v' ∈ st'.1.2.2 := by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
    exact ⟨hqe ▸ h.wf.ports _ (h.nodes _ hmem) q hq, hqe ▸ h.wf'.ports v' hv's q hq'⟩
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ st.1.2.1.map Prod.fst := fun e he => by
    simp only [chainCross, List.map_map, Function.comp_def, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    refine (kept _ (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)).1
    rcases linkOuter_mem l with h₁ | h₁ <;> rw [h₁] <;> simp
  have cwd : (st.1.1 ++ crossNodes st.1.address st.1.1.length (chainCross links)).word
      (st.1.crossAt (chainCross links)) = crossWord (macroWord st.1) (chainCross links) :=
    st.1.word_crossAt h.wf _ crossIn
  refine ⟨fun e he => ⟨(kept e he).1, (kept e he).2, (h.both_ribbon (kept e he).2 (kept e he).1).1,
    (h.both_ribbon (kept e he).2 (kept e he).1).2⟩, fun y hy => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · rw [h.fresh_word (e := y) (a := st.1.crossAt (chainCross links)) (by simp [bundleFresh]) BNew]
    exact cwd
  · rw [h.fresh_word (e := y) (a := st.1.crossAt (chainCross links)) (by simp [bundleFresh]) B'New]
    exact cwd

/-- **No event of the bundling writes a place of the crossings**: it is a letter of a `Y` ribbon of the chain. -/
theorem bundleStep_placeOff (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup) (BNew : B ∉ st.1.ribbonNames)
    (B'New : B' ∉ st.1.ribbonNames) :
    ∀ (i : ℕ) (z : ℕ × ℕ), (crossPos (fun e => (macroWord st.1 e).length) (chainCross links))[i]? = some z →
      z.1 ∈ chainYs links ∧
        ∀ ev ∈ clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B', ∀ iv ∈ ev.outputs, iv.1 ≠ z.1 := by
  intro i z hz
  obtain ⟨⟨q, hq, hqz⟩, -⟩ := crossPos_mem (List.mem_of_getElem? hz)
  simp only [chainCross, List.mem_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  have hY : z.1 ∈ chainYs links := by
    rw [← hqz]
    refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
    rcases linkOuter_mem l with h₁ | h₁ <;> rw [h₁] <;> simp
  exact ⟨hY, ((bundleStep_words h nd BNew B'New).1 _ hY).2.2.2⟩

/-- **The places of the junctions of a bundling**: the concatenated word is at its address, the crossings keep their
places, and the inner ribbons read by the unbundling junction have the places of the outer ones. -/
theorem bundleStep_places (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) :
    st'.1.1.word (st.1.crossAt (chainCross links)) = crossWord (macroWord st.1) (chainCross links) ∧
      crossPlaces st' (chainCross links) = crossPos (fun e => (macroWord st.1 e).length) (chainCross links) ∧
      crossPlaces st' ((chainCross links).map fun q => (chainPartner links q.1, q.2)) =
        (crossPos (fun e => (macroWord st.1 e).length) (chainCross links)).map
          fun x => (chainPartner links x.1, x.2) := by
  obtain ⟨kept, -⟩ := bundleStep_words h nd BNew B'New
  have ndC := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp ndC)).1
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ st.1.2.1.map Prod.fst := fun e he => by
    simp only [chainCross, List.map_map, Function.comp_def, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    exact (kept _ (link_outer_inner cw hl).1).1
  refine ⟨by rw [h.drawing]; exact st.1.word_crossAt h.wf _ crossIn, ?_, ?_⟩
  · rw [crossPlaces_eq]
    refine crossPos_congr fun q hq => ?_
    simp only [chainCross, List.mem_map] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    rw [(kept _ (link_outer_inner cw hl).1).2.2.1]
  · rw [crossPlaces_eq]
    refine crossPos_rename _ _ (chainPartner links) _ fun q hq => ?_
    simp only [chainCross, List.mem_map] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    obtain ⟨-, hIn, io⟩ := link_outer_inner cw hl
    show (macroWord st'.1 (chainPartner links (linkOuter l))).length = (macroWord st.1 (linkOuter l)).length
    rw [chainPartner_outer links ndOuter l hl, (kept _ hIn).2.2.1, io]

/-- **The joins at a place of the crossings of a bundling** (Lemma 14.23): through the new nodes,
the bundling junction joins
the letter of `B'` at the place to the letter of the crossings there, the new strip joins the letters of `B` and `B'`,
and the unbundling junction joins the letter of `B` to the letter of the inner ribbon. -/
theorem bundleStep_placeJoins (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    {i : ℕ} {z : ℕ × ℕ} (hi : (crossPos (fun e => (macroWord st.1 e).length) (chainCross links))[i]? = some z)
    (old : OldPlace T st z) :
    let rel := fun x y => OldPlace T st' x ∧ OldPlace T st' y ∧
      ∃ v ∈ T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)),
        PassesAt T listOne tsrc st' v x y
    (∀ y ∈ [B, B'], Relation.EqvGen rel (y, i) z) ∧ Relation.EqvGen rel (chainPartner links z.1, z.2) z := by
  intro rel
  obtain ⟨kept, wds⟩ := bundleStep_words h nd BNew B'New
  obtain ⟨ww, cpEq, cpσ⟩ := bundleStep_places h nd cw BNew B'New
  have ndC := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp ndC)).1
  have lenξ : (crossPlaces st' (chainCross links)).length =
      (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
    rw [cpEq, ww, length_crossPos, length_crossWord]
  have lenσ : (crossPlaces st' ((chainCross links).map fun q => (chainPartner links q.1, q.2))).length =
      (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
    rw [cpσ, List.length_map, ww, length_crossPos, length_crossWord]
  have lenW : ∀ y ∈ [B, B'], (macroWord st'.1 y).length =
      (st'.1.1.word (st.1.crossAt (chainCross links))).length := fun y hy => by rw [wds y hy, ww]
  obtain ⟨⟨q, hq, hqz⟩, -⟩ := crossPos_mem (List.mem_of_getElem? hi)
  simp only [chainCross, List.mem_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  simp only at hqz
  obtain ⟨a₀, ha₀, hold⟩ := old
  have hfst : ((crossWord (macroWord st.1) (chainCross links))[i]?).map Prod.fst = some a₀.1 := by
    rw [crossWord_fst (macroWord st.1) (chainCross links) i z hi, ha₀]
    rfl
  obtain ⟨c, hc', hcfst⟩ := Option.map_eq_some_iff.mp hfst
  have oY : ∀ y ∈ [B, B'], OldPlace T st' (y, i) := fun y hy =>
    ⟨c, by rw [show (y, i).1 = y from rfl, wds y hy]; exact hc', hcfst ▸ hold⟩
  obtain ⟨hOut, hIn, io⟩ := link_outer_inner cw hl
  have oZ : OldPlace T st' z :=
    ⟨a₀, by rw [← hqz, (kept _ hOut).2.2.1, hqz]; exact ha₀, hold⟩
  have hpart : chainPartner links z.1 = linkInner l := by rw [← hqz, chainPartner_outer links ndOuter l hl]
  have oP : OldPlace T st' (chainPartner links z.1, z.2) :=
    ⟨a₀, by rw [show (chainPartner links z.1, z.2).1 = chainPartner links z.1 from rfl, hpart,
      (kept _ hIn).2.2.1, io, hqz]; exact ha₀, hold⟩
  have mB : bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links) ∈
      T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)) := by simp [bundleNodes]
  have mS : stripNode (T.strip s) root B B' (linkEnd root links) ∈
      T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)) := by simp [bundleNodes]
  have mU : unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links) ∈
      T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)) := by simp [bundleNodes]
  have pB : PassesAt T listOne tsrc st' (bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links))
      (B', i) z :=
    passesAt_bundle T listOne tsrc st' e₀ _ B' _ (lenW B' (by simp)) lenξ (by rw [cpEq]; exact hi)
  have pU : PassesAt T listOne tsrc st'
      (unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links))
      (chainPartner links z.1, z.2) (B, i) :=
    passesAt_unbundle T listOne tsrc st' e₀ _ B (chainPartner links) _ (lenW B List.mem_cons_self) lenσ
      (by rw [cpσ, List.getElem?_map, hi]; rfl)
  have hiB : i < (macroWord st'.1 B).length := by
    rw [wds B List.mem_cons_self]
    exact (List.getElem?_eq_some_iff.mp hc').1
  have pS : PassesAt T listOne tsrc st' (stripNode (T.strip s) root B B' (linkEnd root links)) (B, i) (B', i) :=
    passesAt_strip T listOne tsrc st' s root B B' (linkEnd root links) hiB
  have j₁ : Relation.EqvGen rel (B', i) z := Relation.EqvGen.rel _ _ ⟨oY B' (by simp), oZ, _, mB, pB⟩
  have jB : Relation.EqvGen rel (B, i) z :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨oY B List.mem_cons_self, oY B' (by simp), _, mS, pS⟩) j₁
  refine ⟨fun y hy => ?_, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
    ⟨oP, oY B List.mem_cons_self, _, mU, pU⟩) jB⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact jB
  · exact j₁

/-- **A letter of an outer ribbon of the bundled chain is joined to the letter of its inner ribbon at its place.** -/
theorem bundleStep_crossJoin (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    {l : StripLink} (hl : l ∈ links) {k : ℕ} (old : OldPlace T st (linkOuter l, k)) :
    Relation.EqvGen (fun x y => OldPlace T st' x ∧ OldPlace T st' y ∧
      ∃ v ∈ T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)),
        PassesAt T listOne tsrc st' v x y) (linkOuter l, k) (linkInner l, k) := by
  have ndC := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp ndC)).1
  have hk : k < (macroWord st.1 (linkOuter l)).length := by
    obtain ⟨a₀, ha₀, -⟩ := old
    exact (List.getElem?_eq_some_iff.mp ha₀).1
  obtain ⟨i, hi⟩ := crossPos_index (fun e => (macroWord st.1 e).length) (chainCross links)
    (linkOuter l, !l.2.2.2) (List.mem_map_of_mem (f := fun l => (linkOuter l, !l.2.2.2)) hl) k hk
  have j := (bundleStep_placeJoins listOne tsrc h nd cw BNew B'New hi old).2
  simp only [chainPartner_outer links ndOuter l hl] at j
  exact Relation.EqvGen.symm _ _ j

/-- **The new region of a bundling joins what the old one joined** (Section 14): every letter of the new region is
joined to its one origin, the letters of the bundled wires through the crossing at their place, and every strip of the
chain joins the letters of its two `Y` ribbons through the junctions and the new strip. -/
theorem bundleStep_joins (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (tmpOut : ∀ j, tmp j ∉ st'.1.ribbonNames)
    (outsNodup : (outNames (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')).Nodup) :
    LocalJoins T listOne tsrc st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')
      (linkNodes (T.strip s) root links) (T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)))
      (bundleFresh st.1 links B B') := by
  obtain ⟨-, wds⟩ := bundleStep_words h nd BNew B'New
  have placeOff := bundleStep_placeOff h nd BNew B'New
  refine localJoins_of_rep T listOne tsrc id (fun x hxR z hz => ?_) (fun a' b' oa ob hab => ?_)
  · obtain ⟨hxD, oX, -⟩ := hxR
    by_cases hw : ∀ ev ∈ clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B', ∀ iv ∈ ev.outputs,
        iv.1 ≠ x.1
    · have e := moveOrigin_unique outsNodup hz (Or.inl ⟨hw, rfl⟩)
      subst e
      exact Relation.EqvGen.refl _
    · push Not at hw
      obtain ⟨ev, hev, iv, hiv, hx1⟩ := hw
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨e₁, he₁, hj₁⟩ := List.mem_flatMap.mp hxD
      obtain ⟨j₁, -, hj₁e⟩ := List.mem_map.mp hj₁
      simp only [Prod.mk.injEq] at hj₁e
      obtain ⟨rfl, rfl⟩ := hj₁e
      simp only at hx1
      rcases clearEvents_outputs _ _ _ _ _ _ ev hev iv hiv with h₁ | ⟨j, h₁⟩
      · have hy : e₁ ∈ [B, B'] := hx1 ▸ h₁
        obtain ⟨z₀, hz₀, oz₀⟩ := bundle_place T (wds e₁ hy) oX
        have e := moveOrigin_unique outsNodup hz
          (Or.inr ⟨clearEvents_strands _ tmp links [] B B' hz₀ e₁ hy, (placeOff j₁ z₀ hz₀).2⟩)
        subst e
        exact (bundleStep_placeJoins listOne tsrc h nd cw BNew B'New hz₀ oz₀).1 e₁ hy
      · rw [h₁] at hx1
        subst hx1
        exact absurd he₁ (tmpOut j)
  · obtain ⟨v, hvR, hp⟩ := hab
    obtain ⟨⟨y₁, y₂, nx, fr⟩, hl, legIn, legOut, -, -, rfl⟩ := mem_linkNodes (T.strip s) root links v hvR
    rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, -⟩
    · simp [stripNode] at hrec
    rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
      obtain ⟨-, -, e₃, -, e₅⟩ := hst
      subst e₃
      subst e₅
      cases fr
      · exact bundleStep_crossJoin listOne tsrc h nd cw BNew B'New hl oa
      · exact Relation.EqvGen.symm _ _ (bundleStep_crossJoin listOne tsrc h nd cw BNew B'New hl ob)
    · simp [stripNode, hostPassNode] at hg'

/-- **The labelled old letters after the bundling come from the drawing, with their labels** (Section 14): a letter of
`B` or `B'` from the crossing at its place. -/
theorem bundleStep_origins (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup) (BNew : B ∉ st.1.ribbonNames)
    (B'New : B' ∉ st.1.ribbonNames)
    (lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length)
    (rep : ∀ y ∈ [B, B'], replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') y =
        (chainCross links).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring))) :
    OriginsInDrawing T st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') := by
  obtain ⟨kept, wds⟩ := bundleStep_words h nd BNew B'New
  have placeOff := bundleStep_placeOff h nd BNew B'New
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  have zIn : ∀ i z, (crossPos (fun e => (macroWord st.1 e).length) (chainCross links))[i]? = some z →
      z ∈ drawingPositions st.1 := fun i z hz =>
    mem_drawingPositions (kept _ (placeOff i z hz).1).1 (crossPos_mem (List.mem_of_getElem? hz)).2
  refine h.origins_in_drawing T fun x hx hs old _ => ?_
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
  have hy : e ∈ [B, B'] := by
    have hf := (h.names_sub he).resolve_left hs
    rwa [bundleFresh_names] at hf
  obtain ⟨z, hz, oz⟩ := bundle_place T (wds e hy) old
  refine ⟨z, Or.inr ⟨clearEvents_strands _ tmp links [] B B' hz e hy, (placeOff j z hz).2⟩, zIn j z hz, oz, ?_⟩
  show ((replayRecord (startsLabelled st'.strands) st'.wiring e)[j]?).map Prod.snd =
    ((replayRecord (startsLabelled st.strands) st.wiring z.1)[z.2]?).map Prod.snd
  rw [rep' e, rep e hy]
  exact crossLabelled_crossPos _ _ _ lens j z hz

/-- **The new nodes of a bundling start no strand at an old letter**: the junctions join every letter to its mirror,
and the new strip is a passage. So the node starts of the bundling are those of the nodes it keeps. -/
theorem bundleStep_starts (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) :
    NewNodeStarts T listOne tsrc st st' := by
  obtain ⟨-, wds⟩ := bundleStep_words h nd BNew B'New
  obtain ⟨ww, cpEq, cpσ⟩ := bundleStep_places h nd cw BNew B'New
  have cpLen : (crossPlaces st' (chainCross links)).length =
      (crossWord (macroWord st.1) (chainCross links)).length := by
    rw [cpEq, length_crossPos, length_crossWord]
  have cpσLen : (crossPlaces st' ((chainCross links).map fun q => (chainPartner links q.1, q.2))).length =
      (crossWord (macroWord st.1) (chainCross links)).length := by
    rw [cpσ, List.length_map, length_crossPos, length_crossWord]
  have noStart : ∀ v ∈ T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)),
      ∀ x ∈ nodeStartsAt T listOne tsrc st' v, OldPlace T st' x → False := by
    intro v hv x hx _
    simp only [bundleNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · have hl : ((bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links)).2.flatMap
          (portPlaces st')).length = 2 * (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
        rw [bundleNode_places, List.length_append, List.length_reverse, length_portPlaces, cpLen, ww]
        simp only [wds B' (by simp)]
        omega
      rw [show bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links) =
        (.inr (junctionRecipe e₀ (st.1.crossAt (chainCross links))),
          (bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links)).2) from rfl,
        nodeStartsAt_junction T listOne tsrc st' _ _ _ hl] at hx
      exact absurd hx List.not_mem_nil
    · rw [nodeStartsAt_strip] at hx
      exact absurd hx List.not_mem_nil
    · have hl : ((unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links)).2.flatMap
          (portPlaces st')).length = 2 * (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
        rw [unbundleNode_places, List.length_append, List.length_reverse, length_portPlaces, cpσLen, ww]
        simp only [wds B List.mem_cons_self]
        omega
      rw [show unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links) =
        (.inr (junctionRecipe e₀ (st.1.crossAt (chainCross links))),
          (unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links)).2) from rfl,
        nodeStartsAt_junction T listOne tsrc st' _ _ _ hl] at hx
      exact absurd hx List.not_mem_nil
  exact h.newNodeStarts T listOne tsrc (fun _ => none) (fun _ _ _ _ _ _ _ hy => by simp at hy)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hy _ => by simp at hy) fun v hv _ x hx old _ => (noStart v hv x hx old).elim

/-- **The strips carry equal replays after the bundling**: the new strip reads `B` and `B'`, which carry one labelled
word. -/
theorem bundleStep_strips (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (rep : ∀ y ∈ [B, B'], replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') y =
        (chainCross links).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)))
    (hs : StripLabels T st) : StripLabels T st' := by
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  refine h.stripLabels hs fun v hv' _ sh legIn yIn yOut legOut hst => ?_
  simp only [bundleNodes, List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl | rfl
  · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    rw [rep', rep', rep _ List.mem_cons_self, rep _ (by simp)]
  · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])

/-- **The new owners of a bundling read ribbons of old letters**: its two junctions read the concatenated word of the
crossings, of old letters, and the crossed `Y` ribbons, kept with their old words. -/
theorem bundleStep_newOwners (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) :
    ∀ v ∈ T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)), ∀ recipe,
      v.1 = .inr recipe → ∀ q ∈ v.2, ∀ a ∈ macroWord st'.1 q.1, a.1 ∈ T.oldLetters := by
  obtain ⟨kept, bw⟩ := bundleStep_words h nd BNew B'New
  have oldCross : ∀ a ∈ crossWord (macroWord st.1) (chainCross links), a.1 ∈ T.oldLetters :=
    old_crossWord _ _ _ (chainCross_old cw)
  have wB : ∀ a ∈ macroWord st'.1 B, a.1 ∈ T.oldLetters := fun a ha =>
    oldCross a (by rw [← bw B List.mem_cons_self]; exact ha)
  have wB' : ∀ a ∈ macroWord st'.1 B', a.1 ∈ T.oldLetters := fun a ha =>
    oldCross a (by rw [← bw B' (by simp)]; exact ha)
  have ysOld : ∀ e ∈ chainYs links, ∀ a ∈ macroWord st'.1 e, a.1 ∈ T.oldLetters := fun e he a ha => by
    rw [(kept e he).2.2.1] at ha
    obtain ⟨l, hl, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨wl, ol, -⟩ := cw.2 l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · exact ol a ha
    · rw [wl] at ha; exact ol a ha
  have ndY : (chainYs links).Nodup := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup := ((chainYs_outer_inner links).nodup_iff.mp ndY).of_append_left
  intro v hv recipe hr q hq a ha
  simp only [bundleNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hq
    rcases hq with rfl | ⟨p, hp, rfl⟩
    · exact wB' a ha
    · simp only [chainCross, List.mem_map] at hp
      obtain ⟨l, hl, rfl⟩ := hp
      exact ysOld _ (link_outer_inner cw hl).1 a ha
  · exact absurd hr (by simp [stripNode])
  · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨p, hp, rfl⟩ | rfl
    · simp only [chainCross, List.mem_map] at hp
      obtain ⟨l, hl, rfl⟩ := hp
      simp only [chainPartner_outer links ndOuter l hl] at ha
      exact ysOld _ (link_outer_inner cw hl).2.1 a ha
    · exact wB a ha

/-- **The new strip of a bundling reads old letters on its `Y` ribbons**: `B` and `B'` carry the concatenated word of
the crossings. -/
theorem bundleStep_newStripYs (h : T.BundleStep st st' s root links B B' e₀ tmp)
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) :
    ∀ v ∈ T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)), ∀ (sh : Bool)
      (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord st'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord st'.1 yOut, a.1 ∈ T.oldLetters := by
  obtain ⟨-, bw⟩ := bundleStep_words h nd BNew B'New
  have oldCross : ∀ a ∈ crossWord (macroWord st.1) (chainCross links), a.1 ∈ T.oldLetters :=
    old_crossWord _ _ _ (chainCross_old cw)
  intro v hv sh legIn yIn yOut legOut hst
  simp only [bundleNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    exact ⟨fun a ha => oldCross a (by rw [← bw B List.mem_cons_self]; exact ha),
      fun a ha => oldCross a (by rw [← bw B' (by simp)]; exact ha)⟩
  · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])

end Bundle

/-- **The bundling of a chain carries the labels and the owner labels and keeps the replay facts** (Section 14): the
hypotheses of the bundling, the labelled letters empty on the names its events write, and the replay of the new
drawing. -/
theorem bundleChainStep_carriesOwners (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink)
    (B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed) (ne : links ≠ [])
    (hn : st.1.2.2.Perm (linkNodes (T.strip s) root links ++ X))
    (nd : (linkLegs root links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames) (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B')
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B'))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (replays : ReplaysOn T.oldLetters (T.bundleChainStep st.1 s root links B B' e₀)
      (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B'))) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.bundleChainStep st.1 s root links B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')) ∧
      LabelReplay T (st.afterMove (T.bundleChainStep st.1 s root links B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B'))
        (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B'))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.bundleChainStep st.1 s root links B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')) := by
  have h := T.bundleChainStep_regionStep st s root links B B' e₀ tmp X wf ne hn nd cw BNew B'New BB' empty helen inj
    tmpNew tmpNe rec
  set st' := st.afterMove (T.bundleChainStep st.1 s root links B B' e₀)
    (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') with hst'
  obtain ⟨kept, wds⟩ := bundleStep_words h nd BNew B'New
  have ysIn : ∀ y ∈ chainYs links, y ∈ st.1.ribbonNames := fun y hy => (kept y hy).1
  have crossIn : ∀ p ∈ chainCross links, p.1 ∈ st.1.ribbonNames := fun p hp => by
    simp only [chainCross, List.mem_map] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    exact ysIn _ (link_outer_inner cw hl).1
  have lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length :=
    fun p hp => lr.lens (crossIn p hp) (chainCross_old cw p.1 (List.mem_map_of_mem hp))
  have fT := fun j => lr.nil (freshT j)
  have fB := lr.nil freshB
  have fB' := lr.nil freshB'
  have ndO : (chainMiddles [] ++ [B']).Nodup := List.nodup_singleton _
  have BO : B ∉ chainMiddles [] ++ [B'] := by
    simp only [chainMiddles, List.nil_append, List.mem_singleton]
    exact BB'
  have tmpNe' : ∀ j, tmp j ≠ B ∧ (∀ p ∈ chainCross links, tmp j ≠ p.1) ∧ ∀ x ∈ chainMiddles [] ++ [B'], tmp j ≠ x :=
    fun j => ⟨(tmpNe j).1, fun p hp e => tmpNew j (e ▸ crossIn p hp), fun x hx e => by
      simp only [chainMiddles, List.nil_append, List.mem_singleton] at hx
      exact (tmpNe j).2 (e.trans hx)⟩
  have Bξ : ∀ p ∈ chainCross links, B ≠ p.1 := fun p hp e => BNew (e ▸ crossIn p hp)
  have fO : ∀ w ∈ chainMiddles [] ++ [B'], replayRecord (startsLabelled st.strands) st.wiring w = [] := by
    intro w hw
    simp only [chainMiddles, List.nil_append, List.mem_singleton] at hw
    rw [hw]; exact fB'
  obtain ⟨rep, -⟩ := replay_clearEvents_labels (fun e => (macroWord st.1 e).length) tmp inj links [] B B'
    (replayRecord (startsLabelled st.strands) st.wiring) lens fT fB fO ndO BO tmpNe' Bξ
  have rep₂ : ∀ y ∈ [B, B'], replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') y =
        (chainCross links).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)) :=
    fun y hy => rep y hy
  have tmpOut : ∀ j, tmp j ∉ st'.1.ribbonNames := fun j hin => by
    rcases h.names_sub hin with h₁ | h₁
    · exact tmpNew j h₁
    · rw [bundleFresh_names] at h₁
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h₁
      rcases h₁ with h₁ | h₁
      · exact (tmpNe j).1 h₁
      · exact (tmpNe j).2 h₁
  have outsNodup := clearEvents_outNames_nodup (fun e => (macroWord st.1 e).length) tmp links [] B B' inj
    (fun j => ⟨(tmpNe j).1, fun hj => by
      simp only [chainMiddles, List.nil_append, List.mem_singleton] at hj
      exact (tmpNe j).2 hj⟩) (List.nodup_cons.mpr ⟨BO, ndO⟩)
  have items : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (linkNodes (T.strip s) root links)
      (T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links))) (linkLegs root links).tail.dropLast
      (bundleFresh st.1 links B B') ∧
    LocalJoins T listOne tsrc st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B')
      (linkNodes (T.strip s) root links) (T.bundleNodes s root links B B' e₀ (st.1.crossAt (chainCross links)))
      (bundleFresh st.1 links B B') ∧
    OriginsInDrawing T st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links [] B B') ∧
    NewNodeStarts T listOne tsrc st st' ∧ (StripLabels T st → StripLabels T st') :=
    ⟨h, bundleStep_joins listOne tsrc h nd cw BNew B'New tmpOut outsNodup,
      bundleStep_origins h nd BNew B'New lens rep₂, bundleStep_starts listOne tsrc h nd cw BNew B'New,
      bundleStep_strips h rep₂⟩
  -- the owners
  have emptyD : (T.bundleChainStep st.1 s root links B B' e₀).1.word e₀ = [] := (h.word_cross_old helen).trans empty
  have hw : ((T.bundleChainStep st.1 s root links B B' e₀).1.word (st.1.crossAt (chainCross links))).length =
      (crossWord (macroWord st.1) (chainCross links)).length :=
    congrArg List.length (h.word_crossAt (by omega))
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp (List.nodup_append.mp nd).2.1)).1
  have outerNe : ∀ l ∈ links, linkOuter l ∉ chainMiddles [] ++ [B'] := fun l hl hm => by
    simp only [chainMiddles, List.nil_append, List.mem_singleton] at hm
    exact B'New (hm ▸ ysIn _ (link_outer_inner cw hl).1)
  have innerNe : ∀ l ∈ links, linkInner l ≠ B ∧ linkInner l ∉ chainMiddles [] ++ [B'] ∧ ∀ j, linkInner l ≠ tmp j :=
    fun l hl => by
      have hin := ysIn _ (link_outer_inner cw hl).2.1
      refine ⟨fun e => BNew (e ▸ hin), fun hm => ?_, fun j e => tmpNew j (e ▸ hin)⟩
      simp only [chainMiddles, List.nil_append, List.mem_singleton] at hm
      exact B'New (hm ▸ hin)
  refine ⟨⟨CarriesLabels.of_items items, lr.step items.1 replays (bundleStep_newOwners h nd cw BNew B'New)
    (bundleStep_newStripYs h nd cw BNew B'New)⟩, fun I3 hs => ?_⟩
  refine h.ownerLabels hs fun v hv recipe hrec => ?_
  simp only [bundleNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact clearJunctions_ownerLabels listOne tsrc T st (T.bundleChainStep st.1 s root links B B' e₀) tmp inj s root
      links [] B B' e₀ (st.1.crossAt (chainCross links)) emptyD hw I3
      (fun v hv => hn.symm.subset (List.mem_append_left _ hv)) lens fT fB fO ndO BO tmpNe' Bξ ndOuter outerNe innerNe
      _ List.mem_cons_self recipe hrec
  · cases hrec
  · exact clearJunctions_ownerLabels listOne tsrc T st (T.bundleChainStep st.1 s root links B B' e₀) tmp inj s root
      links [] B B' e₀ (st.1.crossAt (chainCross links)) emptyD hw I3
      (fun v hv => hn.symm.subset (List.mem_append_left _ hv)) lens fT fB fO ndO BO tmpNe' Bξ ndOuter outerNe innerNe
      _ (by simp) recipe hrec

end ReplayTable

end SymPlGH.Record.Direct
