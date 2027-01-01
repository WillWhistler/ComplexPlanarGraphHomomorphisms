module

public import SymPlGH.Even.Direct.StemClearLabels
public import SymPlGH.Even.Direct.LabelCarry
public import SymPlGH.Even.Direct.LabelReplayFacts
public import SymPlGH.Even.Direct.OwnerCarry
public import SymPlGH.Even.Direct.StepOwnersAt

/-!
# The physical steps and the clearing carry the label invariants and the replay facts

Lemmas 14.7, 14.8, 14.23 and 14.34. Each step
of a writer carries the label invariants (`ReplayTable.CarriesLabels`) and keeps the replay facts the label lemmas read
(`ReplayTable.LabelReplay`), with the labelled letters replayed along its events:

* the insertion of a two-leg COPY node before a corner (`ReplayTable.insertHostCopy_carries`), the reordering of the
  legs of a COPY node (`ReplayTable.permCopy_carries`) and the strip on the empty word
  (`ReplayTable.insertStrip_carries`) write no event, and their new owners read empty ribbons only;
* the clearing step (`ReplayTable.clearStep_carries`): its two grouping junctions read the concatenated word of the
  crossings and the crossed ribbons, all of old letters (`ReplayTable.clearStep_newOwners`);
* the clearing of a stem (`ReplayTable.clearOpt_carries`): the reordering of its COPY node, the clearing step along the
  reversed chain, whose events are those of the chain (`clearEvents_revChain`), and the reordering of the new legs.

The clearing step and the clearing of a stem also carry the owner labels (`ReplayTable.CarriesOwners`), from the same
derivation (`ReplayTable.clearStep_carriesOwners`, `ReplayTable.clearOpt_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

/-- The events of a clearing read the chain only through its middle wires. -/
theorem clearEvents_revChain (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) :
    clearEvents len tmp links (revChain ts) B B' = clearEvents len tmp links ts B B' := by
  unfold clearEvents
  rw [chainMiddles_of_outs _ _ (revChain_out ts)]

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- A reordered COPY node keeps the ribbons with their words, so labelled letters reproducing the ribbons of old letters
after the reordering reproduce them before it. -/
theorem replaysOn_of_permCopy (m : Macro) (l l' : List ℕ) {L : ℕ → LabelledWord}
    (rep : ReplaysOn T.oldLetters (T.permCopy m l l') L) : ReplaysOn T.oldLetters m L := by
  intro e he old
  have he' : e ∈ (T.permCopy m l l').2.1.map Prod.fst := by rw [T.permCopy_names_eq]; exact he
  have h := rep e he' (by rw [T.permCopy_word]; exact old)
  rwa [T.permCopy_word] at h

/-- **The reordering of the legs of a COPY node carries the labels and keeps the replay facts.** -/
theorem permCopy_carries (st : MacroState) (l l' : List ℕ) (p : l.Perm l') (rec : WiringWellFormed st.wiring)
    (wf : st.1.WellFormed) (X : List MacroVertex) (hn : st.1.2.2.Perm ([copyNode T.L l] ++ X))
    (phys : ∀ e ∈ l, ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    CarriesLabels T listOne tsrc st (st.afterMove (T.permCopy st.1 l l') []) ∧
      LabelReplay T (st.afterMove (T.permCopy st.1 l l') []) L := by
  have items := T.permCopy_labels listOne tsrc st l l' p rec wf X hn phys
  exact ⟨CarriesLabels.of_items items, lr.step items.1 (T.replaysOn_permCopy st.1 l l' lr.replays)
    (newOwners_of_inl fun v hv => ⟨T.L.copy, by rw [List.mem_singleton.mp hv]; rfl⟩)
    (newStripYs_of_unflagged fun v hv q hq => by
      rw [List.mem_singleton.mp hv] at hq
      simp only [copyNode, List.mem_map] at hq
      obtain ⟨_, _, rfl⟩ := hq
      rfl)⟩

/-- **The insertion of a two-leg COPY node before a corner carries the labels and keeps the replay facts.** -/
theorem insertHostCopy_carries (st : MacroState) (more : WordProgram) (label r bin bout u : ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed) (X : List MacroVertex)
    (hn : st.1.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord st.1 bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ st.1.ribbonNames)
    (phys : ∀ e ∈ [r, bout], ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) :
    CarriesLabels T listOne tsrc st (st.afterMove (T.insertHostCopy (st.1.extendWords more) label r bin bout u) []) ∧
      LabelReplay T (st.afterMove (T.insertHostCopy (st.1.extendWords more) label r bin bout u) []) L := by
  have items := T.insertHostCopy_labels listOne tsrc st more label r bin bout u rec wf X hn wbin nd new phys
  have hv : cornerNode label r bin bout ∈ st.1.2.2 := hn.symm.subset List.mem_cons_self
  have binIn : bin ∈ st.1.ribbonNames := wf.ports _ hv (bin,false) (by simp [cornerNode])
  have rep := T.replaysOn_insertHostCopy (st.1.extendWords more) (st.1.wellFormed_extendWords wf more) label r bin
    bout u X hn (by rw [macroWord_extendWords _ wf _ _ binIn]; exact wbin) nd new
    (lr.replays.extendWords (NamesOK.of_wellFormed wf) more)
  refine ⟨CarriesLabels.of_items items, lr.step items.1 rep (newOwners_of_inl fun v hv => ?_)
    (newStripYs_of_unflagged fun v hv q hq => ?_)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨label, rfl⟩
    · exact ⟨T.L.copy, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    · simp only [copyNode, List.mem_map] at hq
      obtain ⟨_, _, rfl⟩ := hq
      rfl

/-- **The insertion of a two-leg COPY node before a corner of the drawing itself carries the labels and keeps the
replay facts.** -/
theorem insertHostCopy_self_carries (st : MacroState) (label r bin bout u : ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed) (X : List MacroVertex)
    (hn : st.1.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord st.1 bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ st.1.ribbonNames)
    (phys : ∀ e ∈ [r, bout], ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) :
    CarriesLabels T listOne tsrc st (st.afterMove (T.insertHostCopy st.1 label r bin bout u) []) ∧
      LabelReplay T (st.afterMove (T.insertHostCopy st.1 label r bin bout u) []) L := by
  have e : st.afterMove (T.insertHostCopy (st.1.extendWords []) label r bin bout u) [] =
      st.afterMove (T.insertHostCopy st.1 label r bin bout u) [] := by
    rw [Macro.extendWords_nil]
  obtain ⟨c, l⟩ := T.insertHostCopy_carries listOne tsrc st [] label r bin bout u rec wf X hn wbin nd new phys lr
  exact ⟨c.of_eq e, l.of_eq e⟩

/-- **The strip on the empty word carries the labels and keeps the replay facts** when the labelled letters are empty
on its two wires. -/
theorem insertStrip_carries (st : MacroState) (sh : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed) (X : List MacroVertex)
    (hn : st.1.2.2.Perm (copyNode T.L (ra :: others) :: X)) (wra : macroWord st.1 ra = [(T.L.strand sh,false)])
    (new : ∀ e ∈ [ra',y,y'], e ∉ st.1.ribbonNames) (nd : [ra',y,y'].Nodup) (empty : st.1.1.word e₀ = [])
    (helen : e₀ < st.1.1.length) (phys : ∀ e ∈ others, ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fy : L y = []) (fy' : L y' = []) :
    CarriesLabels T listOne tsrc st (st.afterMove (T.insertStrip st.1 sh ra ra' y y' e₀ others) []) ∧
      LabelReplay T (st.afterMove (T.insertStrip st.1 sh ra ra' y y' e₀ others) []) L := by
  have items := T.insertStrip_labels listOne tsrc st sh ra ra' y y' e₀ others rec wf X hn wra new nd empty helen phys
    (lr.nil fy) (lr.nil fy')
  obtain ⟨-, -, -, -, -, -, wy, wy', -⟩ := T.insertStrip_spec st.1 wf sh ra ra' y y' e₀ others X hn wra new nd
    empty helen
  have rep := T.replaysOn_insertStrip st.1 wf sh ra ra' y y' e₀ others X hn wra new nd empty helen lr.replays fy fy'
  refine ⟨CarriesLabels.of_items items, lr.step items.1 rep (fun v hv recipe hr q hq a ha => ?_)
    fun v hv sh' legIn yIn yOut legOut hvs => ?_⟩
  swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd hvs (ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _)
    · exact absurd (congrArg Prod.fst hvs) (by simp [bundleNode, stripNode])
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      have wy₁ : macroWord (st.afterMove (T.insertStrip st.1 sh ra ra' y y' e₀ others) []).1 y = [] := wy
      have wy₂ : macroWord (st.afterMove (T.insertStrip st.1 sh ra ra' y y' e₀ others) []).1 y' = [] := wy'
      rw [wy₁, wy₂]
      exact ⟨fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil⟩
    · exact absurd (congrArg Prod.fst hvs) (by simp [unbundleNode, stripNode])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact absurd hr (by simp [copyNode])
  · simp only [bundleNode, List.reverse_nil, List.map_nil, List.mem_singleton] at hq
    rw [hq] at ha
    have ha' : a ∈ macroWord (T.insertStrip st.1 sh ra ra' y y' e₀ others) y' := ha
    rw [wy'] at ha'
    exact absurd ha' List.not_mem_nil
  · exact absurd hr (by simp [stripNode])
  · simp only [unbundleNode, List.map_nil, List.nil_append, List.mem_singleton] at hq
    rw [hq] at ha
    have ha' : a ∈ macroWord (T.insertStrip st.1 sh ra ra' y y' e₀ others) y := ha
    rw [wy] at ha'
    exact absurd ha' List.not_mem_nil

variable {T}

/-- **The new owners of a clearing read ribbons of old letters**: its two grouping junctions read the concatenated word
of the crossings, of old letters, and the crossed `Y` ribbons, kept with their old words. -/
theorem clearStep_newOwners {st st' : MacroState} {s : Bool} {root : ℕ} {links : List StripLink}
    {ts : List (ℕ × ℕ × ℕ)} {B B' e₀ : ℕ} {tmp : ℕ → ℕ}
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) :
    ∀ v ∈ T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)), ∀ recipe,
      v.1 = .inr recipe → ∀ q ∈ v.2, ∀ a ∈ macroWord st'.1 q.1, a.1 ∈ T.oldLetters := by
  obtain ⟨kept, bw⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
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
  have ndY : (chainYs links).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
  have ndOuter : (links.map linkOuter).Nodup := ((chainYs_outer_inner links).nodup_iff.mp ndY).of_append_left
  intro v hv recipe hr q hq a ha
  simp only [stemClearNodes, List.cons_append, List.nil_append, List.mem_cons] at hv
  rcases hv with rfl | rfl | rfl | hv
  · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hq
    rcases hq with rfl | ⟨p, hp, rfl⟩
    · exact wB' a ha
    · simp only [chainCross, List.mem_map] at hp
      obtain ⟨l, hl, rfl⟩ := hp
      exact ysOld _ (link_outer_inner cw hl).1 a ha
  · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨p, hp, rfl⟩ | rfl
    · simp only [chainCross, List.mem_map] at hp
      obtain ⟨l, hl, rfl⟩ := hp
      simp only [chainPartner_outer links ndOuter l hl] at ha
      exact ysOld _ (link_outer_inner cw hl).2.1 a ha
    · exact wB a ha
  · exact absurd hr (by simp [copyNode])
  · obtain ⟨t, -, y, -, rfl⟩ := mem_stripChain (T.strip s) B ts v hv
    exact absurd hr (by simp [stripNode])

/-- **The new strips of a clearing read old letters on their `Y` ribbons**: the moved strips read the bundled wire and
the middle wires, which carry the concatenated word of the crossings. -/
theorem clearStep_newStripYs {st st' : MacroState} {s : Bool} {root : ℕ} {links : List StripLink}
    {ts : List (ℕ × ℕ × ℕ)} {B B' e₀ : ℕ} {tmp : ℕ → ℕ}
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) (tsne : ts ≠ []) (tsOut : chainOut B ts = B') :
    ∀ v ∈ T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)), ∀ (sh : Bool)
      (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord st'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord st'.1 yOut, a.1 ∈ T.oldLetters := by
  obtain ⟨-, bw⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  have oldCross : ∀ a ∈ crossWord (macroWord st.1) (chainCross links), a.1 ∈ T.oldLetters :=
    old_crossWord _ _ _ (chainCross_old cw)
  have outs : ts.map (·.2.2) = chainMiddles ts ++ [B'] := by rw [chainOuts_eq B ts tsne, tsOut]
  intro v hv sh legIn yIn yOut legOut hst
  simp only [stemClearNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (rfl | rfl) | rfl | hv
  · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
  · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hq
      rfl) _ _ _ _ _)
  · obtain ⟨t, ht, y, hy, rfl⟩ := mem_stripChain (T.strip s) B ts v hv
    simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    have hyIn : y ∈ B :: (chainMiddles ts ++ [B']) := by rw [← outs]; exact hy
    have hyOut : t.2.2 ∈ B :: (chainMiddles ts ++ [B']) :=
      List.mem_cons_of_mem _ (by rw [← outs]; exact List.mem_map_of_mem ht)
    exact ⟨fun a ha => oldCross a (by rw [← bw _ hyIn]; exact ha),
      fun a ha => oldCross a (by rw [← bw _ hyOut]; exact ha)⟩

variable (T)

/-- **The clearing step carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.8, 14.23 and 14.34): the hypotheses of the clearing, the labelled letters empty on
the names its events write, and the
replay of the new drawing. -/
theorem clearStep_carriesOwners (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed)
    (ne : links ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ ts.map (·.1), macroWord st.1 o = [(T.L.strand s,false)])
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord st.1 l.1)) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ st.1.ribbonNames ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ∉ ts.map (·.2.1) ++ chainMiddles ts)
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshO : ∀ w ∈ chainMiddles ts ++ [B'], L w = [])
    (replays : ReplaysOn T.oldLetters (T.clearStep st.1 s root links ts B B' e₀)
      (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) ∧
      LabelReplay T (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
        (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) := by
  have lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length :=
    fun p hp => lr.lens (T.clearStep_crossIn st s root links ts X wf hn cw p hp)
      (chainCross_old cw p.1 (List.mem_map_of_mem hp))
  have fT := fun j => lr.nil (freshT j)
  have fB := lr.nil freshB
  have fO := fun w hw => lr.nil (freshO w hw)
  have items := T.clearStep_labels listOne tsrc st s root links ts B B' e₀ tmp X wf ne hn nd cw wOthers BNew B'New BB'
    empty helen mates tsne tsOut tsFresh ndts inj tmpNew tmpNe rec lens fT fB fO
  have midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames := fun x hx =>
    (tsFresh x (List.mem_append_right _ hx)).1
  exact ⟨⟨CarriesLabels.of_items items, lr.step items.1 replays (clearStep_newOwners items.1 nd cw BNew B'New midNew)
    (clearStep_newStripYs items.1 nd cw BNew B'New midNew tsne tsOut)⟩, fun I3 hs =>
    T.clearStep_owners listOne tsrc st s root links ts B B' e₀ tmp X wf ne hn nd cw wOthers BNew B'New BB' empty helen
      mates tsne tsOut tsFresh ndts inj tmpNew tmpNe rec lens fT fB fO I3 hs⟩

/-- **The clearing of a stem carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.8, 14.23 and 14.34): the reordering of its COPY node from the last other leg, the
clearing step along the
reversed chain, whose events are those of the chain, and the reordering of the new legs. -/
theorem clearOpt_carriesOwners (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed)
    (ne : links ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ ts.map (·.1), macroWord st.1 o = [(T.L.strand s,false)])
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (tsne : ts ≠ [])
    (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ st.1.ribbonNames ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ∉ ts.map (·.2.1) ++ chainMiddles ts)
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshO : ∀ w ∈ chainMiddles ts ++ [B'], L w = [])
    (replays : ReplaysOn T.oldLetters (T.clearOpt st.1 s root links ts B B' e₀)
      (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.clearOpt st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) ∧
      LabelReplay T (st.afterMove (T.clearOpt st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
        (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.clearOpt st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) := by
  have strandOld := T.strand_notOld s
  have rootW : macroWord st.1 root = [(T.L.strand s,false)] := cw.1 root (head_mem_linkLegs root links)
  have legsNd : (linkLegs root links).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have rootIn : root ∈ st.1.ribbonNames :=
    wf.ports _ (hn.symm.subset (List.mem_append_left _ List.mem_cons_self)) (root,false) (by simp [copyNode])
  -- the reordering of the COPY node from its last other leg
  have p₀ : (root :: ts.map (·.1)).Perm (root :: (ts.map (·.1)).reverse) :=
    List.Perm.cons _ (List.reverse_perm _).symm
  have hn₀ : st.1.2.2.Perm ([copyNode T.L (root :: ts.map (·.1))] ++ (linkNodes (T.strip s) root links ++ X)) :=
    hn.trans (by simp)
  have phys₀ : ∀ e ∈ root :: ts.map (·.1), ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters := fun e he a ha => by
    have hw : macroWord st.1 e = [(T.L.strand s,false)] := by
      rcases List.mem_cons.mp he with rfl | he
      · exact rootW
      · exact wOthers e he
    rw [hw, List.mem_singleton] at ha
    rw [ha]
    exact strandOld
  have rec₀ : WiringWellFormed st.wiring := wiringWellFormed_of_append_left rec
  obtain ⟨c₁, lr₁⟩ := T.permCopy_carries listOne tsrc st _ _ p₀ rec₀ wf _ hn₀ phys₀ lr
  -- the facts of the clearing step on the reordered drawing
  obtain ⟨-, wf₁, hn₁, w₁, names₁, nd₁, cw₁, wO₁, rne, out₁, mid₁, fresh₁, ndR⟩ :=
    T.clearOpt_reorder st.1 wf s root links X ts B B' hn nd cw wOthers tsne tsOut tsFresh ndts
  set m₁ := T.permCopy st.1 (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  set st₁ := st.afterMove m₁ [] with hst₁
  have o₁ : CarriesOwners T listOne tsrc st st₁ := fun _ hs =>
    T.permCopy_owners listOne tsrc st _ _ p₀ rec₀ wf _ hn₀ phys₀ hs
  have rib₁ : m₁.ribbonNames = st.1.ribbonNames := by
    show m₁.2.1.map Prod.fst = st.1.2.1.map Prod.fst
    rw [names₁]
  have BNew₁ : B ∉ m₁.ribbonNames := by rw [rib₁]; exact BNew
  have B'New₁ : B' ∉ m₁.ribbonNames := by rw [rib₁]; exact B'New
  have tmpNe₁ : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ∉ (revChain ts).map (·.2.1) ++ chainMiddles (revChain ts) :=
    fun j => by
      rw [revChain_new, mid₁]
      refine ⟨(tmpNe j).1, (tmpNe j).2.1, fun h => (tmpNe j).2.2 ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_reverse.mp h)
      · exact List.mem_append_right _ h
  have lenEq : (fun e => (macroWord m₁ e).length) = fun e => (macroWord st.1 e).length :=
    funext fun e => by rw [w₁]
  have E₁ : clearEvents (fun e => (macroWord m₁ e).length) tmp links (revChain ts) B B' =
      clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B' := by
    rw [lenEq, clearEvents_revChain]
  have rec₁ : WiringWellFormed ((st.wiring ++ []) ++
      clearEvents (fun e => (macroWord m₁ e).length) tmp links (revChain ts) B B') := by
    rw [List.append_nil, E₁]; exact rec
  have hO : T.clearOpt st.1 s root links ts B B' e₀ = T.permCopy (T.clearStep m₁ s root links (revChain ts) B B' e₀)
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1)) := by
    simp only [clearOpt, ne, ↓reduceIte]
    rfl
  have replays₂ : ReplaysOn T.oldLetters (T.clearStep m₁ s root links (revChain ts) B B' e₀)
      (replayRecord L (clearEvents (fun e => (macroWord m₁ e).length) tmp links (revChain ts) B B')) := by
    rw [E₁]
    rw [hO] at replays
    exact T.replaysOn_of_permCopy _ _ _ replays
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := T.clearStep_carriesOwners listOne tsrc st₁ s root links (revChain ts) B B' e₀ tmp X wf₁ ne
    hn₁ nd₁ cw₁ wO₁ BNew₁ B'New₁ BB' empty helen
    (fun l hl => show T.MatesOn (macroWord m₁ l.1) by rw [w₁]; exact mates _ (cw.2 l hl).2.1) rne out₁ fresh₁ ndR
    inj (fun j => show tmp j ∉ m₁.ribbonNames by rw [rib₁]; exact tmpNew j) tmpNe₁ rec₁
    lr₁ freshT freshB (by rw [mid₁]; exact freshO) replays₂
  -- the reordering of the new legs
  obtain ⟨-, wf₂, n₂, keep₂, -, -, -⟩ := T.clearStep_full m₁ wf₁ s root ((revChain ts).map (·.1)) links ne X hn₁
    nd₁ cw₁ wO₁ B B' e₀ BNew₁ B'New₁ BB' empty helen mates (revChain ts) rne rfl out₁ fresh₁ ndR
  rw [revChain_new] at n₂
  have endIn : linkEnd root links ∈ st.1.ribbonNames := by
    obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp
      (linkLegs_mem_portList (T.strip s) root links ne _ (linkEnd_mem root links))
    obtain ⟨q, hq', e⟩ := List.mem_map.mp hq
    rw [← e]
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) q hq'
  have endOut : linkEnd root links ∉ root :: (linkLegs root links).tail.dropLast := by
    have nd' := legsNd
    rw [linkLegs_split root links ne] at nd'
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp nd'
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact h₁ (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _))
    · exact (List.nodup_append.mp h₂).2.2 _ h _ (List.mem_singleton_self _) rfl
  have endW : macroWord (T.clearStep m₁ s root links (revChain ts) B B' e₀) (linkEnd root links) =
      [(T.L.strand s,false)] := by
    rw [(keep₂ _ (by rw [names₁]; exact endIn) endOut).2, w₁]
    exact cw.1 _ (linkEnd_mem root links)
  have newL := T.clearOpt_newLegs st.1 wf s root links ne ts B B' e₀ legsNd BNew B'New rootIn tsFresh ndts
  have legW : ∀ x ∈ (ts.map (·.2.1)).reverse,
      macroWord (T.clearStep m₁ s root links (revChain ts) B B' e₀) x = [(T.L.strand s,false)] := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    rw [← T.permCopy_word (T.clearStep m₁ s root links (revChain ts) B B' e₀)
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1)), ← hO, newL t ht, rootW]
  have phys₂ : ∀ e ∈ linkEnd root links :: (ts.map (·.2.1)).reverse,
      ∀ a ∈ macroWord (T.clearStep m₁ s root links (revChain ts) B B' e₀) e, a.1 ∉ T.oldLetters :=
    fun e he a ha => by
      have hw : macroWord (T.clearStep m₁ s root links (revChain ts) B B' e₀) e = [(T.L.strand s,false)] := by
        rcases List.mem_cons.mp he with rfl | he
        · exact endW
        · exact legW e he
      rw [hw, List.mem_singleton] at ha
      rw [ha]
      exact strandOld
  have hn₂ : (T.clearStep m₁ s root links (revChain ts) B B' e₀).2.2.Perm
      ([copyNode T.L (linkEnd root links :: (ts.map (·.2.1)).reverse)] ++
        (X ++ ([bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
          unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] ++
          stripChain (T.strip s) B (revChain ts)))) := by
    refine n₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  set st₂ := st₁.afterMove (T.clearStep st₁.1 s root links (revChain ts) B B' e₀)
    (clearEvents (fun e => (macroWord st₁.1 e).length) tmp links (revChain ts) B B') with hst₂
  have p₂ : (linkEnd root links :: (ts.map fun t : ℕ × ℕ × ℕ => t.2.1).reverse).Perm
      (linkEnd root links :: ts.map fun t : ℕ × ℕ × ℕ => t.2.1) := List.Perm.cons _ (List.reverse_perm _)
  obtain ⟨c₃, lr₃⟩ := T.permCopy_carries listOne tsrc st₂ _ _ p₂ rec₁ wf₂ _ hn₂ phys₂ lr₂
  have o₃ : CarriesOwners T listOne tsrc st₂ (st₂.afterMove (T.permCopy st₂.1
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1))) []) := fun _ hs =>
    T.permCopy_owners listOne tsrc st₂ _ _ p₂ rec₁ wf₂ _ hn₂ phys₂ hs
  -- the three steps are the clearing
  have e₃ : st₂.afterMove (T.permCopy st₂.1 (linkEnd root links :: (ts.map (·.2.1)).reverse)
      (linkEnd root links :: ts.map (·.2.1))) [] = st.afterMove (T.clearOpt st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') := by
    simp only [hst₂, hst₁, MacroState.afterMove_afterMove, List.nil_append, List.append_nil]
    congr 1
    exact hO.symm
  have hE : clearEvents (fun e => (macroWord st₁.1 e).length) tmp links (revChain ts) B B' =
      clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B' := E₁
  rw [hE, e₃] at lr₃
  exact ⟨⟨(c₁.trans (c₂.trans c₃)).of_eq e₃, lr₃⟩, (CarriesOwners.trans c₁ o₁ (CarriesOwners.trans c₂ o₂ o₃)).of_eq e₃⟩

end ReplayTable

end SymPlGH.Record.Direct
