module

public import SymPlGH.Even.Direct.RegionStepJoins
public import SymPlGH.Even.Direct.Bigon.BigonSetup
public import SymPlGH.Even.Direct.Bigon.BigonHostCopy
public import SymPlGH.Even.Direct.SlideJunction
public import SymPlGH.Even.Direct.ClearOpt
public import SymPlGH.Even.Direct.Degree.DegreeTwoHistoryA
public import SymPlGH.Even.Direct.StripLabels

/-!
# The labels through the physical steps of the writers

Lemma 14.9. The writers of the moves
are sequences of steps in region form (`RegionStep`). Four of them are listed here with the items of the per-writer
template: the step in region form, the new region joining what the old one joined (`LocalJoins`), the labelled old
letters coming from the drawing (`OriginsInDrawing`), the node starts continuing those of the state (`NewNodeStarts`)
and the equal replays of the strips (`StripLabels`).

* The insertion of a two-leg COPY node before a corner (`insertHostCopy_labels`), the reordering of the legs of a COPY
  node (`permCopy_labels`) and the insertion of a strip on the empty word (`insertStrip_labels`) have no events and
  write no old letter: they keep everything (`RegionStep.no_old`). The new strip on the empty word has empty replays.
* The grouping junction after a strip (`junctionAfter_labels`) continues the word of the wire `y` onto the fresh
  ribbon `yo` that the strip now writes: the strip joins the letters of `yIn` and `yo`, the junction those of `yo` and
  `y`, the letters of `yo` come from those of `y`, and neither node starts a strand. The strip keeps equal replays: `yo`
  continues `y`, the partner of `yIn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Extending by no words leaves the drawing unchanged. -/
theorem Macro.extendWords_nil (m : Macro) : m.extendWords [] = m := by
  simp [Macro.extendWords]

/-- **A step without events in region form**, from the region facts of its drawing: the record of the state and both
drawings well formed, the region among the nodes, no outside port on `I`, every port of the region on a kept ribbon a
port of the new nodes, the fresh names new. -/
theorem regionStep_noEvents {s : MacroState} {d' : Macro} {more : WordProgram} {R R' : List MacroVertex}
    {I : List ℕ} {fresh : List (ℕ × ℕ)} (hd : d' = (s.1.extendWords more).replaceRegion R R' I fresh)
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (wf' : d'.WellFormed) (nodes : ∀ v ∈ R, v ∈ s.1.2.2)
    (outside : ∀ v ∈ s.1.2.2, v ∉ R → ∀ q ∈ v.2, q.1 ∉ I) (ports : ∀ v ∈ R, ∀ q ∈ v.2, q.1 ∉ I → ∃ v' ∈ R', q ∈ v'.2)
    (new : ∀ e ∈ fresh.map Prod.fst, e ∉ s.1.ribbonNames) :
    RegionStep s (s.afterMove d' []) [] more R R' I fresh where
  drawing := hd
  strands := rfl
  wiring := rfl
  record := by rw [List.append_nil]; exact rec
  once := by simp [WritesOnce]
  wf := wf
  wf' := wf'
  nodes := nodes
  outside := outside
  outputs := fun _ h => absurd h List.not_mem_nil
  inputs := fun _ h => absurd h List.not_mem_nil
  ports := ports
  new := fun r hr => Or.inl (new r.1 (List.mem_map_of_mem hr))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The insertion of a two-leg COPY node before a corner keeps the labels** (Section 14): a step in region form
without events, writing host and strand letters only. -/
theorem insertHostCopy_labels (s : MacroState) (more : WordProgram) (label r bin bout u : ℕ)
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (X : List MacroVertex)
    (hn : s.1.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ s.1.ribbonNames)
    (phys : ∀ e ∈ [r, bout], ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) :
    RegionStep s (s.afterMove (T.insertHostCopy (s.1.extendWords more) label r bin bout u) []) [] more
        [cornerNode label r bin bout] [cornerNode label r u bout, copyNode T.L [bin,u]] []
        [(u, (s.1.extendWords more).address bin)] ∧
      LocalJoins T listOne tsrc s (s.afterMove (T.insertHostCopy (s.1.extendWords more) label r bin bout u) []) []
        [cornerNode label r bin bout] [cornerNode label r u bout, copyNode T.L [bin,u]]
        [(u, (s.1.extendWords more).address bin)] ∧
      OriginsInDrawing T s (s.afterMove (T.insertHostCopy (s.1.extendWords more) label r bin bout u) []) [] ∧
      NewNodeStarts T listOne tsrc s (s.afterMove (T.insertHostCopy (s.1.extendWords more) label r bin bout u) []) ∧
      (StripLabels T s →
        StripLabels T (s.afterMove (T.insertHostCopy (s.1.extendWords more) label r bin bout u) [])) := by
  set m := s.1.extendWords more with hm
  have wfm : m.WellFormed := s.1.wellFormed_extendWords wf more
  have hv : cornerNode label r bin bout ∈ s.1.2.2 := hn.symm.subset List.mem_cons_self
  have binIn : bin ∈ s.1.ribbonNames := wf.ports _ hv (bin,false) (by simp [cornerNode])
  have spec := T.insertHostCopy_spec m wfm label r bin bout u X hn
    (by rw [hm, macroWord_extendWords _ wf _ _ binIn]; exact wbin) nd new
  obtain ⟨-, wf', -, keep, -, wu, -⟩ := spec
  have h : RegionStep s (s.afterMove (T.insertHostCopy m label r bin bout u) []) [] more
      [cornerNode label r bin bout] [cornerNode label r u bout, copyNode T.L [bin,u]] [] [(u, m.address bin)] :=
    regionStep_noEvents rfl rec wf wf' (fun v hv' => by rw [List.mem_singleton.mp hv']; exact hv)
      (fun _ _ _ _ _ h => absurd h List.not_mem_nil)
      (fun v hv' q hq _ => by
        rw [List.mem_singleton.mp hv'] at hq
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, by simp [cornerNode]⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [copyNode]⟩
        · exact ⟨_, List.mem_cons_self, by simp [cornerNode]⟩)
      (fun e he => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at he; rw [he]; exact new)
  have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
  have keptNoOld : ∀ e ∈ [r, bin, bout], ∀ a ∈ macroWord (s.afterMove (T.insertHostCopy m label r bin bout u) []).1 e,
      a.1 ∉ T.oldLetters := by
    intro e he a ha
    have eIn : e ∈ s.1.ribbonNames := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | he | he <;> rw [he]
      · exact wf.ports _ hv (r,false) (by simp [cornerNode])
      · exact binIn
      · exact wf.ports _ hv (bout,false) (by simp [cornerNode])
    have hw : macroWord (s.afterMove (T.insertHostCopy m label r bin bout u) []).1 e = macroWord s.1 e := by
      show macroWord (T.insertHostCopy m label r bin bout u) e = _
      rw [(keep e eIn).2, hm, macroWord_extendWords _ wf _ _ eIn]
    rw [hw] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he
    · exact phys e (by simp [he]) a ha
    · rw [he, wbin, List.mem_singleton] at ha
      rw [ha]
      exact hostOld
    · exact phys e (by simp [he]) a ha
  have uNoOld : ∀ a ∈ macroWord (s.afterMove (T.insertHostCopy m label r bin bout u) []).1 u, a.1 ∉ T.oldLetters :=
    fun a ha => by
      have hu : macroWord (s.afterMove (T.insertHostCopy m label r bin bout u) []).1 u = [(T.L.host,false)] := wu
      rw [hu, List.mem_singleton] at ha
      rw [ha]
      exact hostOld
  have portsNoOld : ∀ v ∈ [cornerNode label r u bout, copyNode T.L [bin,u]], ∀ q ∈ v.2,
      ∀ a ∈ macroWord (s.afterMove (T.insertHostCopy m label r bin bout u) []).1 q.1, a.1 ∉ T.oldLetters := by
    intro v hv' q hq a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl
    · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact keptNoOld _ (by simp) a ha
      · exact uNoOld a ha
      · exact keptNoOld _ (by simp) a ha
    · simp only [copyNode, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact keptNoOld _ (by simp) a ha
      · exact uNoOld a ha
  have freshNoOld : ∀ e ∈ [(u, m.address bin)].map Prod.fst,
      ∀ a ∈ macroWord (s.afterMove (T.insertHostCopy m label r bin bout u) []).1 e, a.1 ∉ T.oldLetters := by
    intro e he a ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
    subst he
    exact uNoOld a ha
  -- the new nodes are no strips
  have strips : StripLabels T s → StripLabels T (s.afterMove (T.insertHostCopy m label r bin bout u) []) :=
    fun hs => h.stripLabels hs fun v hv' _ _ _ _ _ _ hst => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
      · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
          simp only [copyNode, List.mem_map] at hq
          obtain ⟨_, _, rfl⟩ := hq
          rfl) _ _ _ _ _)
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc portsNoOld freshNoOld
  exact ⟨h, j, o, n, strips⟩

/-- **The reordering of the legs of a COPY node keeps the labels** (Section 14): a step in region form without
events on legs without old letters. -/
theorem permCopy_labels (s : MacroState) (l l' : List ℕ) (p : l.Perm l')
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (X : List MacroVertex)
    (hn : s.1.2.2.Perm ([copyNode T.L l] ++ X)) (phys : ∀ e ∈ l, ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) :
    RegionStep s (s.afterMove (T.permCopy s.1 l l') []) [] [] [copyNode T.L l] [copyNode T.L l'] [] [] ∧
      LocalJoins T listOne tsrc s (s.afterMove (T.permCopy s.1 l l') []) [] [copyNode T.L l] [copyNode T.L l'] [] ∧
      OriginsInDrawing T s (s.afterMove (T.permCopy s.1 l l') []) [] ∧
      NewNodeStarts T listOne tsrc s (s.afterMove (T.permCopy s.1 l l') []) ∧
      (StripLabels T s → StripLabels T (s.afterMove (T.permCopy s.1 l l') [])) := by
  obtain ⟨-, wf', -⟩ := T.permCopy_spec s.1 wf l l' p X hn
  have hv : copyNode T.L l ∈ s.1.2.2 := hn.symm.subset (List.mem_append_left _ (List.mem_singleton_self _))
  have h : RegionStep s (s.afterMove (T.permCopy s.1 l l') []) [] [] [copyNode T.L l] [copyNode T.L l'] [] [] :=
    regionStep_noEvents (by rw [Macro.extendWords_nil]; rfl) rec wf wf'
      (fun v hv' => by rw [List.mem_singleton.mp hv']; exact hv) (fun _ _ _ _ _ h => absurd h List.not_mem_nil)
      (fun v hv' q hq _ => by
        rw [List.mem_singleton.mp hv'] at hq
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        simp only [copyNode, List.mem_map] at hq ⊢
        obtain ⟨e, he, rfl⟩ := hq
        exact ⟨e, p.subset he, rfl⟩)
      (fun _ h => absurd h List.not_mem_nil)
  have portsNoOld : ∀ v ∈ [copyNode T.L l'], ∀ q ∈ v.2,
      ∀ a ∈ macroWord (s.afterMove (T.permCopy s.1 l l') []).1 q.1, a.1 ∉ T.oldLetters := by
    intro v hv' q hq a ha
    rw [List.mem_singleton.mp hv'] at hq
    simp only [copyNode, List.mem_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    have hw : macroWord (s.afterMove (T.permCopy s.1 l l') []).1 e = macroWord s.1 e := T.permCopy_word s.1 l l' e
    rw [hw] at ha
    exact phys e (p.symm.subset he) a ha
  -- the COPY node is no strip
  have strips : StripLabels T s → StripLabels T (s.afterMove (T.permCopy s.1 l l') []) :=
    fun hs => h.stripLabels hs fun v hv' _ _ _ _ _ _ hst => by
      rw [List.mem_singleton.mp hv'] at hst
      exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _)
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc portsNoOld (fun _ h => absurd h List.not_mem_nil)
  exact ⟨h, j, o, n, strips⟩

/-- **The insertion of a strip on the empty word keeps the labels** (Section 14): a step in region form without
events; the new leg reads a strand letter and the two wires the empty word. -/
theorem insertStrip_labels (s : MacroState) (sh : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (X : List MacroVertex)
    (hn : s.1.2.2.Perm (copyNode T.L (ra :: others) :: X)) (wra : macroWord s.1 ra = [(T.L.strand sh,false)])
    (new : ∀ e ∈ [ra',y,y'], e ∉ s.1.ribbonNames) (nd : [ra',y,y'].Nodup) (empty : s.1.1.word e₀ = [])
    (helen : e₀ < s.1.1.length) (phys : ∀ e ∈ others, ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters)
    (hy : replayRecord (startsLabelled s.strands) s.wiring y = [])
    (hy' : replayRecord (startsLabelled s.strands) s.wiring y' = []) :
    RegionStep s (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) [] [] [copyNode T.L (ra :: others)]
        [copyNode T.L (ra' :: others), bundleNode e₀ e₀ y' [], stripNode (T.strip sh) ra y y' ra',
          unbundleNode e₀ e₀ y (fun e => e) []] [] [(ra', s.1.address ra), (y, e₀), (y', e₀)] ∧
      LocalJoins T listOne tsrc s (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) []
        [copyNode T.L (ra :: others)]
        [copyNode T.L (ra' :: others), bundleNode e₀ e₀ y' [], stripNode (T.strip sh) ra y y' ra',
          unbundleNode e₀ e₀ y (fun e => e) []] [(ra', s.1.address ra), (y, e₀), (y', e₀)] ∧
      OriginsInDrawing T s (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) [] ∧
      NewNodeStarts T listOne tsrc s (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) ∧
      (StripLabels T s → StripLabels T (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) [])) := by
  obtain ⟨-, wf', -, keep, -, wra', wy, wy', -⟩ := T.insertStrip_spec s.1 wf sh ra ra' y y' e₀ others X hn wra new nd
    empty helen
  have hv : copyNode T.L (ra :: others) ∈ s.1.2.2 := hn.symm.subset List.mem_cons_self
  have h : RegionStep s (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) [] []
      [copyNode T.L (ra :: others)]
      [copyNode T.L (ra' :: others), bundleNode e₀ e₀ y' [], stripNode (T.strip sh) ra y y' ra',
        unbundleNode e₀ e₀ y (fun e => e) []] [] [(ra', s.1.address ra), (y, e₀), (y', e₀)] :=
    regionStep_noEvents (by rw [Macro.extendWords_nil]; rfl) rec wf wf'
      (fun v hv' => by rw [List.mem_singleton.mp hv']; exact hv) (fun _ _ _ _ _ h => absurd h List.not_mem_nil)
      (fun v hv' q hq _ => by
        rw [List.mem_singleton.mp hv'] at hq
        simp only [copyNode, List.map_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp [stripNode]⟩
        · exact ⟨_, List.mem_cons_self, by simp [copyNode]; exact Or.inr (by simpa using hq)⟩)
      (fun e he => new e (by simpa using he))
  have strandOld := T.strand_not_old sh
  -- the words of the ports of the new nodes and of the fresh ribbons carry no old letter
  have no_old : ∀ e ∈ ra :: ra' :: y :: y' :: others,
      ∀ a ∈ macroWord (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []).1 e, a.1 ∉ T.oldLetters := by
    intro e he a ha
    change a ∈ macroWord (T.insertStrip s.1 sh ra ra' y y' e₀ others) e at ha
    simp only [List.mem_cons] at he
    rcases he with he | he | he | he | he
    · have hra : ra ∈ s.1.ribbonNames := wf.ports _ hv (ra,false) (by simp [copyNode])
      rw [he, (keep ra hra).2, wra, List.mem_singleton] at ha
      rw [ha]
      exact strandOld
    · rw [he, wra', List.mem_singleton] at ha
      rw [ha]
      exact strandOld
    · rw [he, wy] at ha
      exact absurd ha List.not_mem_nil
    · rw [he, wy'] at ha
      exact absurd ha List.not_mem_nil
    · have eIn : e ∈ s.1.ribbonNames := wf.ports _ hv (e,false) (by simp [copyNode, he])
      rw [(keep e eIn).2] at ha
      exact phys e he a ha
  have ports_in : ∀ v ∈ [copyNode T.L (ra' :: others), bundleNode e₀ e₀ y' [], stripNode (T.strip sh) ra y y' ra',
      unbundleNode e₀ e₀ y (fun e => e) []], ∀ q ∈ v.2, q.1 ∈ ra :: ra' :: y :: y' :: others := by
    intro v hv' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl | rfl
    · simp only [copyNode, List.map_cons, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨e, he, rfl⟩
      · simp
      · simp [he]
    · simp only [bundleNode, List.reverse_nil, List.map_nil, List.mem_singleton] at hq
      rw [hq]
      simp
    · simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp
    · simp only [unbundleNode, List.map_nil, List.nil_append, List.mem_singleton] at hq
      rw [hq]
      simp
  have freshIn : ∀ e ∈ [(ra', s.1.address ra), (y, e₀), (y', e₀)].map Prod.fst, e ∈ ra :: ra' :: y :: y' :: others := by
    intro e he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  -- the new strip reads two ribbons with empty replays; the other new nodes are no strips
  have strips : StripLabels T s → StripLabels T (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) := by
    intro hs
    have rep : ∀ e, replayRecord (startsLabelled s.strands) s.wiring e = [] →
        replayRecord (startsLabelled (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []).strands)
          (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []).wiring e = [] := fun e he => by
      rw [h.strands, h.wiring, List.append_nil, he]
    refine h.stripLabels hs fun v hv' _ sh' legIn yIn yOut legOut hst => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl | rfl
    · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        rfl) _ _ _ _ _)
    · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
      obtain ⟨-, -, rfl, -, rfl⟩ := hst
      rw [rep y hy, rep y' hy']
    · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc (fun v hv' q hq a ha => no_old q.1 (ports_in v hv' q hq) a ha)
    (fun e he a ha => no_old e (freshIn e he) a ha)
  exact ⟨h, j, o, n, strips⟩

/-- **The grouping junction after a strip keeps the labels** (Section 14): the strip on `yIn → y` writes
the fresh ribbon `yo` and a junction passes its word on to `y`, with the continuation of the word of `y` onto `yo`. The
new region joins what the strip joined, the letters of `yo` come from those of `y` with their labels (the replay reads
the word of `y` at its length and nothing on `yo`), and neither node starts a strand. -/
theorem junctionAfter_labels (s : MacroState) (sh : Bool) (legIn yIn y legOut yo e₀ : ℕ)
    (rec : WiringWellFormed (s.wiring ++ slideEvents (fun e => (macroWord s.1 e).length) y yo))
    (wf : s.1.WellFormed) (X : List MacroVertex) (hn : s.1.2.2.Perm (stripNode (T.strip sh) legIn yIn y legOut :: X))
    (new : yo ∉ s.1.ribbonNames) (empty : s.1.1.word e₀ = []) (helen : e₀ < s.1.1.length)
    (wlen : (macroWord s.1 yIn).length = (macroWord s.1 y).length)
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y).length ≤ (macroWord s.1 y).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring yo = []) :
    RegionStep s (s.afterMove (s.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord s.1 e).length) y yo)) (slideEvents (fun e => (macroWord s.1 e).length) y yo)
        [] [stripNode (T.strip sh) legIn yIn y legOut]
        [stripNode (T.strip sh) legIn yIn yo legOut, bundleNode e₀ (s.1.address y) yo [(y,false)]] []
        [(yo, s.1.address y)] ∧
      LocalJoins T listOne tsrc s (s.afterMove (s.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord s.1 e).length) y yo)) (slideEvents (fun e => (macroWord s.1 e).length) y yo)
        [stripNode (T.strip sh) legIn yIn y legOut]
        [stripNode (T.strip sh) legIn yIn yo legOut, bundleNode e₀ (s.1.address y) yo [(y,false)]]
        [(yo, s.1.address y)] ∧
      OriginsInDrawing T s (s.afterMove (s.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord s.1 e).length) y yo)) (slideEvents (fun e => (macroWord s.1 e).length) y yo) ∧
      NewNodeStarts T listOne tsrc s (s.afterMove (s.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord s.1 e).length) y yo)) ∧
      (StripLabels T s → StripLabels T (s.afterMove (s.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀)
        (slideEvents (fun e => (macroWord s.1 e).length) y yo))) := by
  set n := (macroWord s.1 y).length with hn'
  set E := slideEvents (fun e => (macroWord s.1 e).length) y yo with hEdef
  set s' := s.afterMove (s.1.junctionAfter (T.strip sh) legIn yIn y legOut yo e₀) E with hs'
  obtain ⟨-, wf', -, -, -, wyo⟩ :=
    T.junctionAfter_spec s.1 wf (T.strip sh) legIn yIn y legOut yo e₀ X hn new empty helen
  have hv : stripNode (T.strip sh) legIn yIn y legOut ∈ s.1.2.2 := hn.symm.subset List.mem_cons_self
  have yS : y ∈ s.1.ribbonNames := wf.ports _ hv (y,true) (by simp [stripNode])
  have yInS : yIn ∈ s.1.ribbonNames := wf.ports _ hv (yIn,false) (by simp [stripNode])
  have hne : y ≠ yo := fun e => new (e ▸ yS)
  have hne' : yIn ≠ yo := fun e => new (e ▸ yInS)
  have hE : E = [(WiringEvent.continuation, [(y, 0, n), (yo, 0, n)])] := rfl
  -- the words of the new drawing
  have prog : s'.1.1 = s.1.1 := rfl
  have wy' : macroWord s'.1 y = macroWord s.1 y := Macro.junctionAfter_word _ _ _ _ _ _ _ _ _ hne
  have wyIn' : macroWord s'.1 yIn = macroWord s.1 yIn := Macro.junctionAfter_word _ _ _ _ _ _ _ _ _ hne'
  have wyo' : macroWord s'.1 yo = macroWord s.1 y := wyo
  have ww : s'.1.1.word (s.1.address y) = macroWord s.1 y := by rw [prog]; rfl
  have h : RegionStep s s' E [] [stripNode (T.strip sh) legIn yIn y legOut]
      [stripNode (T.strip sh) legIn yIn yo legOut, bundleNode e₀ (s.1.address y) yo [(y,false)]] []
      [(yo, s.1.address y)] := {
    drawing := by rw [Macro.extendWords_nil]; rfl
    strands := rfl
    wiring := rfl
    record := rec
    once := by rw [hE]; exact writesOnce_continuation _ _ _
    wf := wf
    wf' := wf'
    nodes := fun v hv' => by rw [List.mem_singleton.mp hv']; exact hv
    outside := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    outputs := fun ev hev iv hiv _ => by
      rw [hE, List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
      rw [hiv]
      simp
    inputs := fun ev hev iv hiv => by
      rw [hE, List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
      exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, (y,true), by simp [stripNode], by rw [hiv]⟩)
    ports := fun v hv' q hq _ => by
      rw [List.mem_singleton.mp hv'] at hq
      simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, by simp [stripNode]⟩
      · exact ⟨_, List.mem_cons_self, by simp [stripNode]⟩
      · exact ⟨_, List.mem_cons_self, by simp [stripNode]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [bundleNode]⟩
    new := fun r hr => by
      rw [List.mem_singleton] at hr
      rw [hr]
      exact Or.inl new }
  -- the junction joins the letters of `yo` and `y`
  have junction : ∀ i < n, PassesAt T listOne tsrc s' (bundleNode e₀ (s.1.address y) yo [(y,false)]) (yo, i) (y, i) :=
    fun i hi => passesAt_bundleOne T listOne tsrc s' e₀ (s.1.address y) yo y (by rw [wyo', ww])
      (by rw [wy', ww]) (by rw [ww]; exact hi)
  -- the old letters of `yo` and `y` at one place are those of `y` in the drawing
  have oldYo : ∀ i, OldPlace T s' (yo, i) ↔ OldPlace T s (y, i) := fun i => by
    unfold OldPlace
    rw [show (yo, i).1 = yo from rfl, wyo']
  have oldY : ∀ i, OldPlace T s' (y, i) ↔ OldPlace T s (y, i) := fun i => by
    unfold OldPlace
    rw [show (y, i).1 = y from rfl, wy']
  have oldYIn : ∀ i, OldPlace T s' (yIn, i) ↔ OldPlace T s (yIn, i) := fun i => by
    unfold OldPlace
    rw [show (yIn, i).1 = yIn from rfl, wyIn']
  have newRel : ∀ i < n, OldPlace T s (y, i) → Relation.EqvGen (fun a b => OldPlace T s' a ∧ OldPlace T s' b ∧
      ∃ v ∈ [stripNode (T.strip sh) legIn yIn yo legOut, bundleNode e₀ (s.1.address y) yo [(y,false)]],
        PassesAt T listOne tsrc s' v a b) (yo, i) (y, i) :=
    fun i hi ho => Relation.EqvGen.rel _ _ ⟨(oldYo i).mpr ho, (oldY i).mpr ho,
      _, List.mem_cons_of_mem _ List.mem_cons_self, junction i hi⟩
  -- the replay of the new record writes the labels of `y` onto `yo`
  have hrep := h.replay_continued hlen hne hfresh
  have label : ∀ j, positionLabel s' (yo, j) = positionLabel s (y, j) := by
    intro j
    show ((replayRecord (startsLabelled s'.strands) s'.wiring yo)[j]?).map Prod.snd =
      ((replayRecord (startsLabelled s.strands) s.wiring y)[j]?).map Prod.snd
    rw [hrep]
  refine ⟨h, localJoins_of_rep T listOne tsrc id (fun x hxR z hz => ?_) (fun a b oa ob hab => ?_), ?_, ?_, ?_⟩
  · -- every letter of the new region is joined to its origin
    rw [hE, moveOrigin_continuation hne] at hz
    rcases hz with ⟨-, rfl⟩ | ⟨h₁, h₂, rfl⟩
    · exact Relation.EqvGen.refl _
    · obtain ⟨x₁, x₂⟩ := x
      simp only at h₁ h₂
      subst h₁
      exact newRel x₂ h₂ ((oldYo x₂).mp hxR.2.1)
  · -- the passages of the strip are joined through the new strip and the junction
    obtain ⟨v, hv', hp⟩ := hab
    rw [List.mem_singleton] at hv'
    subst hv'
    rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, hk⟩
    · simp [stripNode] at hrec
    · rcases hvk with ⟨s₀, lI, lO, hst⟩ | ⟨g, -, -, hg⟩
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
        obtain ⟨-, -, e₃, -, e₅⟩ := hst
        subst e₃
        subst e₅
        have hk' : k < n := by rw [← wlen]; exact hk
        refine Relation.EqvGen.trans _ (yo, k) _ (Relation.EqvGen.rel _ _ ⟨(oldYIn k).mpr oa, (oldYo k).mpr ob,
          _, List.mem_cons_self, ?_⟩) (newRel k hk' ob)
        exact passesAt_strip T listOne tsrc s' sh legIn yIn yo legOut (by rw [wyIn']; exact hk)
      · simp [stripNode, hostPassNode] at hg
  · -- the letters of `yo` come from those of `y`, with their labels
    refine h.origins_in_drawing T fun x hx hs old _ => ?_
    obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
    have ey : e = yo := by
      rcases h.names_sub he with h₁ | h₁
      · exact absurd h₁ hs
      · simpa using h₁
    subst ey
    have hjn : j < n := by
      have := List.mem_range.mp hjr
      rw [wyo'] at this
      exact this
    refine ⟨(y, j), ?_, mem_drawingPositions yS hjn, ?_, label j⟩
    · rw [hE]
      exact (moveOrigin_continuation hne).mpr (Or.inr ⟨rfl, hjn, rfl⟩)
    · obtain ⟨a, ha, hold⟩ := old
      exact ⟨a, by rw [← wyo']; exact ha, hold⟩
  · -- neither node starts a strand
    refine h.newNodeStarts T listOne tsrc (fun _ => none) (fun _ _ _ _ _ _ _ hy => by simp at hy)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hy _ => by simp at hy) fun v hv' _ x hx _ _ => ?_
    exfalso
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl
    · rw [nodeStartsAt_strip] at hx
      exact absurd hx List.not_mem_nil
    · have hl : ((bundleNode e₀ (s.1.address y) yo [(y,false)]).2.flatMap (portPlaces s')).length =
          2 * (s'.1.1.word (s.1.address y)).length := by
        rw [bundleOne_places]
        simp only [List.length_append, List.length_reverse, List.length_map, List.length_range, wyo', wy', ww]
        omega
      have := nodeStartsAt_junction T listOne tsrc s' e₀ (s.1.address y) _ hl
      rw [show bundleNode e₀ (s.1.address y) yo [(y,false)] =
        (.inr (junctionRecipe e₀ (s.1.address y)), (bundleNode e₀ (s.1.address y) yo [(y,false)]).2) from rfl,
        this] at hx
      exact absurd hx List.not_mem_nil
  · -- the strip keeps equal replays: `yo` continues `y`, the partner of `yIn`
    intro hs
    have vs' : stripNode (T.strip sh) legIn yIn yo legOut ∈ s'.1.2.2 := by
      rw [h.nodes_eq]
      exact List.mem_append_right _ List.mem_cons_self
    have rIn : replayRecord (startsLabelled s'.strands) s'.wiring yIn =
        replayRecord (startsLabelled s.strands) s.wiring yIn :=
      h.replay_both (h.wf'.ports _ vs' (yIn, false) (by simp [stripNode])) yInS
    have eq₀ := hs _ hv sh legIn yIn y legOut rfl
    refine h.stripLabels hs fun v hv' _ _ _ _ _ _ hst => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
      obtain ⟨-, -, rfl, -, rfl⟩ := hst
      rw [rIn, hrep]
      exact eq₀
    · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])

end ReplayTable

end SymPlGH.Record.Direct
