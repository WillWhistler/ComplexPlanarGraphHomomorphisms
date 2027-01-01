module

public import SymPlGH.Even.Direct.UnglueLabels
public import SymPlGH.Even.Direct.GatherExitStep

/-!
# The labels through the exit of a vacuum

Theorem 14.10 and Lemma 14.23. The exit of a vacuum through
the last strip of a stem (`ReplayTable.exitVac`), with the continuation of the wire of the vacuum onto the new wire
(`exitEvents`), is a step in region form (`ReplayTable.exitVac_regionStep`): the last strip and the vacuum are replaced
by the last strip read from the new strand ribbon, the strip of the wire and the vacuum on the new wire. It carries the
labels (`ReplayTable.exitVac_carriesOwners`): the letters of the new wire come from those of the wire with their labels,
the strip of the wire joins them, the last strip still joins its two `Y` ribbons, the vacuum on the new wire starts its
strands where the vacuum on the wire did, the strips carry equal replays, and the step writes no owner.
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

/-- The new ribbons of an exit with their word addresses: the new strand ribbon at the word of the corner leg, the new
wire at the word of the wire. -/
def exitFresh (m : Macro) (ℓ r x r'' : ℕ) : List (ℕ × ℕ) := [(x, m.address ℓ), (r'', m.address r)]

/-- The event of an exit writes the new wire only. -/
theorem outNames_exitEvents (r n r'' : ℕ) : outNames (exitEvents r n r'') = [r''] := by
  simp [outNames, exitEvents, contEvents, WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation,
    WiringEvent.join]

/-- **The exit is a step in region form** (Section 14): the last strip and the vacuum replaced by
the last strip from the new strand ribbon, the strip of the wire and the vacuum on the new wire, the new strand ribbon
and the new wire new, with the continuation of the wire onto the new wire. -/
theorem exitVac_regionStep (st : MacroState) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) (X : List MacroVertex)
    (rec : WiringWellFormed (st.wiring ++ exitEvents r (macroWord st.1 r).length r'')) (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ X)) (hω : ω ∈ T.vacua (!s))
    (oldR : ∀ a ∈ macroWord st.1 r, a.1 ∈ T.oldLetters) (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)])
    (wprev : macroWord st.1 prev = [(T.L.strand s,false)]) (wy : macroWord st.1 y₂ = macroWord st.1 y₁)
    (new : ∀ e ∈ [x,r''], e ∉ st.1.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    RegionStep st (st.afterMove (T.exitVac st.1 s ℓ prev y₁ y₂ ω r x r'') (exitEvents r (macroWord st.1 r).length r''))
      (exitEvents r (macroWord st.1 r).length r'') [] (T.exitOld s ℓ prev y₁ y₂ ω r)
      (T.exitNew s ℓ prev y₁ y₂ ω r x r'') [] (exitFresh st.1 ℓ r x r'') := by
  obtain ⟨-, wf', -⟩ := T.exitVac_spec st.1 wf s ℓ prev y₁ y₂ ω r x r'' X hn hω oldR wℓ wprev wy new xr''
  have sub : (T.exitOld s ℓ prev y₁ y₂ ω r).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have rIn : r ∈ st.1.ribbonNames :=
    wf.ports (.inl ω,[(r,false)]) (sub.subset (by simp [exitOld])) (r,false) (by simp)
  exact {
    drawing := by rw [Macro.extendWords_nil]; rfl
    strands := rfl
    wiring := rfl
    record := rec
    once := writesOnce_of_outNames (by rw [outNames_exitEvents]; exact List.nodup_singleton _)
    wf := wf
    wf' := wf'
    nodes := fun v hv => sub.subset hv
    outside := fun _ _ _ _ _ hq => absurd hq List.not_mem_nil
    outputs := fun ev hev iv hiv _ => by
      have h₁ : iv.1 ∈ outNames (exitEvents r (macroWord st.1 r).length r'') :=
        mem_outNames.mpr ⟨ev, hev, iv, hiv, rfl⟩
      rw [outNames_exitEvents, List.mem_singleton] at h₁
      rw [h₁]
      simp [exitFresh]
    inputs := fun ev hev iv hiv => by
      simp only [exitEvents, contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
      subst hev
      simp only [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
      simp at hiv
      rw [hiv]
      exact Or.inr (Or.inl ⟨(.inl ω, [(r, false)]), by simp [exitOld], (r, false), List.mem_singleton_self _, rfl⟩)
    ports := fun v hv q hq _ => by
      simp only [exitOld, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨stripNode (T.strip s) ℓ r r'' x, by simp [exitNew], by simp [stripNode]⟩
        · exact ⟨stripNode (T.strip s) x y₁ y₂ prev, by simp [exitNew], by simp [stripNode]⟩
        · exact ⟨stripNode (T.strip s) x y₁ y₂ prev, by simp [exitNew], by simp [stripNode]⟩
        · exact ⟨stripNode (T.strip s) x y₁ y₂ prev, by simp [exitNew], by simp [stripNode]⟩
      · rw [List.mem_singleton.mp hq]
        exact ⟨stripNode (T.strip s) ℓ r r'' x, by simp [exitNew], by simp [stripNode]⟩
    new := fun q hq => by
      left
      simp only [exitFresh, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact new _ (by simp)
      · exact new _ (by simp) }

open Classical in
/-- **The exit carries the labels and the owner labels and keeps the replay facts** (Theorem 14.10
and Lemmas 14.23 and 14.37): the hypotheses of the exit and the labelled letters empty on the new wire. -/
theorem exitVac_carriesOwners (st : MacroState) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) (X : List MacroVertex)
    (rec : WiringWellFormed (st.wiring ++ exitEvents r (macroWord st.1 r).length r'')) (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ X)) (hω : ω ∈ T.vacua (!s))
    (oldR : ∀ a ∈ macroWord st.1 r, a.1 ∈ T.oldLetters) (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)])
    (wprev : macroWord st.1 prev = [(T.L.strand s,false)]) (wy : macroWord st.1 y₂ = macroWord st.1 y₁)
    (new : ∀ e ∈ [x,r''], e ∉ st.1.2.1.map Prod.fst) (xr'' : x ≠ r'') (opp : OldOpposite T.oldLetters st.1)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (fr'' : L r'' = []) :
    LabelStep T listOne tsrc st
      (st.afterMove (T.exitVac st.1 s ℓ prev y₁ y₂ ω r x r'') (exitEvents r (macroWord st.1 r).length r''))
      (replayRecord L (exitEvents r (macroWord st.1 r).length r'')) := by
  set n := (macroWord st.1 r).length with hn'
  set E := exitEvents r n r'' with hE
  set st' := st.afterMove (T.exitVac st.1 s ℓ prev y₁ y₂ ω r x r'') E with hst'
  have h := T.exitVac_regionStep st s ℓ prev y₁ y₂ ω r x r'' X rec wf hn hω oldR wℓ wprev wy new xr''
  obtain ⟨-, -, -, keep, -, wx, wr'', -⟩ := T.exitVac_spec st.1 wf s ℓ prev y₁ y₂ ω r x r'' X hn hω oldR wℓ wprev
    wy new xr''
  have sub : (T.exitOld s ℓ prev y₁ y₂ ω r).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have vacS : ((.inl ω, [(r, false)]) : MacroVertex) ∈ st.1.2.2 := sub.subset (by simp [exitOld])
  have stripS : stripNode (T.strip s) ℓ y₁ y₂ prev ∈ st.1.2.2 := sub.subset (by simp [exitOld])
  have rIn : r ∈ st.1.ribbonNames := wf.ports _ vacS (r, false) (by simp)
  have y₁In : y₁ ∈ st.1.ribbonNames := wf.ports _ stripS (y₁, false) (by simp [stripNode])
  have y₂In : y₂ ∈ st.1.ribbonNames := wf.ports _ stripS (y₂, true) (by simp [stripNode])
  have r''New : r'' ∉ st.1.ribbonNames := new r'' (by simp)
  have rr'' : r ≠ r'' := fun e => r''New (e ▸ rIn)
  have outsNodup : (outNames E).Nodup := by rw [hE, outNames_exitEvents]; exact List.nodup_singleton _
  have onlyR'' : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 = r'' := fun ev hev iv hiv => by
    have h₁ : iv.1 ∈ outNames E := mem_outNames.mpr ⟨ev, hev, iv, hiv, rfl⟩
    rwa [hE, outNames_exitEvents, List.mem_singleton] at h₁
  -- the replays
  have lenR : (replayRecord (startsLabelled st.strands) st.wiring r).length ≤ n := le_of_eq (lr.lens rIn oldR)
  obtain ⟨repOut, repOff⟩ := replay_contEvents r n [r''] (replayRecord (startsLabelled st.strands) st.wiring) lenR
    (by simpa using rr'') (List.nodup_singleton _) (fun w hw => by rw [List.mem_singleton.mp hw]; exact lr.nil fr'')
  have rep' : ∀ e, replayRecord (startsLabelled st'.strands) st'.wiring e =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring) E e := fun e => by
    rw [MacroState.afterMove_strands, MacroState.wiring_afterMove, replayRecord_append]
  have repR'' : replayRecord (startsLabelled st'.strands) st'.wiring r'' =
      replayRecord (startsLabelled st.strands) st.wiring r := by
    rw [rep']; exact repOut r'' (List.mem_singleton_self _)
  have repOff' : ∀ e, e ≠ r'' → replayRecord (startsLabelled st'.strands) st'.wiring e =
      replayRecord (startsLabelled st.strands) st.wiring e := fun e he => by
    rw [rep']; exact repOff e (by simpa using he)
  have kw : ∀ e ∈ st.1.ribbonNames, macroWord st'.1 e = macroWord st.1 e := fun e he => (keep e he).2
  have kr : macroWord st'.1 r = macroWord st.1 r := kw r rIn
  -- the origin of a letter of the new wire
  have originR'' : ∀ i < n, MoveOrigin E (r'', i) (r, i) := fun i hi =>
    Or.inr ⟨Relation.TransGen.single ⟨_, List.mem_singleton_self _, step_continuation.mpr ⟨i, hi, rfl, rfl⟩⟩,
      fun ev hev iv hiv e => rr'' (e.symm.trans (onlyR'' ev hev iv hiv))⟩
  have wR'' : macroWord st'.1 r'' = macroWord st.1 r := wr''
  have wX : macroWord st'.1 x = [(T.L.strand s,false)] := wx
  have ltOf : ∀ z : ℕ × ℕ, OldPlace T st' z → z.2 < (macroWord st'.1 z.1).length := fun z ⟨a, ha, _⟩ =>
    (List.getElem?_eq_some_iff.mp ha).1
  -- the items of the step
  have hloc : LocalJoins T listOne tsrc st st' E (T.exitOld s ℓ prev y₁ y₂ ω r) (T.exitNew s ℓ prev y₁ y₂ ω r x r'')
      (exitFresh st.1 ℓ r x r'') := by
    refine localJoins_of_rep T listOne tsrc id (fun z hzR z₀ hz => ?_) (fun a b oa ob hab => ?_)
    · obtain ⟨hzD, oz, -⟩ := hzR
      by_cases hz1 : z.1 = r''
      · have hzl : z.2 < n := by
          have := ltOf z oz
          rw [hz1, wR''] at this
          exact this
        have hzE : z = (r'', z.2) := Prod.ext hz1 rfl
        rw [hzE] at hz oz ⊢
        obtain rfl := moveOrigin_unique outsNodup hz (originR'' z.2 hzl)
        have or' : OldPlace T st' (r, z.2) := by
          obtain ⟨a, ha, hold⟩ := oz
          exact ⟨a, by rw [show (r, z.2).1 = r from rfl, kr, ← wR'']; exact ha, hold⟩
        have hk : z.2 < (macroWord st'.1 r).length := by rw [kr]; exact hzl
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨or', oz, _, by simp [exitNew],
          passesAt_strip T listOne tsrc st' s ℓ r r'' x hk⟩)
      · have hw : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ z.1 := fun ev hev iv hiv e =>
          hz1 (e ▸ onlyR'' ev hev iv hiv)
        obtain rfl := moveOrigin_unique outsNodup hz (Or.inl ⟨hw, rfl⟩)
        exact Relation.EqvGen.refl _
    · obtain ⟨v, hv, hp⟩ := hab
      simp only [exitOld, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, hk⟩
        · simp [stripNode] at hrec
        rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
        · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
          obtain ⟨-, -, e₂, -, e₄⟩ := hst
          subst e₂
          subst e₄
          have oa' : OldPlace T st' (y₁, k) := by
            obtain ⟨c, hc, hold⟩ := oa
            exact ⟨c, by rw [show (y₁, k).1 = y₁ from rfl, kw y₁ y₁In]; exact hc, hold⟩
          have ob' : OldPlace T st' (y₂, k) := by
            obtain ⟨c, hc, hold⟩ := ob
            exact ⟨c, by rw [show (y₂, k).1 = y₂ from rfl, kw y₂ y₂In]; exact hc, hold⟩
          have hk' : k < (macroWord st'.1 y₁).length := by rw [kw y₁ y₁In]; exact hk
          exact Relation.EqvGen.rel _ _ ⟨oa', ob', _, by simp [exitNew],
            passesAt_strip T listOne tsrc st' s x y₁ y₂ prev hk'⟩
        · simp [stripNode, hostPassNode] at hg'
      · exact absurd hp (not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
          rw [List.mem_singleton.mp hq]) a b)
  have horig : OriginsInDrawing T st st' E := by
    refine h.origins_in_drawing T fun z hz hs oz _ => ?_
    have hf := (h.names_sub (ribbon_of_mem_drawingPositions hz)).resolve_left hs
    simp only [exitFresh, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf
    · exfalso
      obtain ⟨a, ha, hold⟩ := oz
      rw [hf, wX, List.getElem?_singleton] at ha
      split at ha
      · obtain rfl := Option.some.inj ha
        exact T.strand_notOld s hold
      · cases ha
    · have hzl : z.2 < n := by
        have := ltOf z oz
        rw [hf, wR''] at this
        exact this
      have hzE : z = (r'', z.2) := Prod.ext hf rfl
      rw [hzE]
      refine ⟨(r, z.2), originR'' z.2 hzl, mem_drawingPositions rIn hzl, ?_, ?_⟩
      · obtain ⟨a, ha, hold⟩ := oz
        refine ⟨a, ?_, hold⟩
        rw [hf, wR''] at ha
        exact ha
      · show ((replayRecord (startsLabelled st'.strands) st'.wiring r'')[z.2]?).map Prod.snd =
          ((replayRecord (startsLabelled st.strands) st.wiring r)[z.2]?).map Prod.snd
        rw [repR'']
  -- the starts of the new vacuum are those of the vacuum on the wire
  have vacStarts : ∀ z ∈ nodeStartsAt T listOne tsrc st' ((.inl ω, [(r'', false)]) : MacroVertex),
      z.1 = r'' ∧ (r, z.2) ∈ nodeStartsAt T listOne tsrc st ((.inl ω, [(r, false)]) : MacroVertex) := by
    intro z hz
    simp only [nodeStartsAt] at hz ⊢
    split_ifs at hz ⊢ with hl
    · exact absurd hz List.not_mem_nil
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz ⊢
      have hpl : portPlaces st' (r'', false) = (portPlaces st (r, false)).map fun z => (r'', z.2) := by
        simp only [portPlaces, Bool.false_eq_true, ↓reduceIte, List.map_map, wR'']
        rfl
      have hlab : portLabels st' (r'', false) = portLabels st (r, false) := by
        unfold portLabels
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [repR'']
      have e := startsAtPort_rename r'' hpl hlab
      change z ∈ startsAtPort st' (r'', false) at hz
      rw [e] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have hw1 : w.1 = r := by
        unfold startsAtPort at hw
        obtain ⟨⟨w₁, w₂⟩, hwz, hwe⟩ := List.mem_filterMap.mp hw
        split_ifs at hwe
        obtain rfl := Option.some.inj hwe
        exact (mem_portPlaces (List.of_mem_zip hwz).1).1
      refine ⟨rfl, ?_⟩
      show (r, w.2) ∈ startsAtPort st (r, false)
      rw [show ((r, w.2) : ℕ × ℕ) = w from Prod.ext hw1.symm rfl]
      exact hw
  have hstarts : NewNodeStarts T listOne tsrc st st' := by
    refine h.newNodeStarts T listOne tsrc (fun z => if z.1 = r'' then some (r, z.2) else none) ?_ ?_ ?_
    · intro u hu _ z hz oz y' hy
      simp only [exitNew, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · rw [nodeStartsAt_strip] at hz; exact absurd hz List.not_mem_nil
      · rw [nodeStartsAt_strip] at hz; exact absurd hz List.not_mem_nil
      · obtain ⟨hz1, hzs⟩ := vacStarts z hz
        simp only [hz1, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        have zl : z.2 < (macroWord st.1 r).length := by
          have := ltOf z oz
          rw [hz1, wR''] at this
          exact this
        refine ⟨List.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [nodeStartPlaces_eq]
          exact List.mem_flatMap.mpr ⟨_, vacS, hzs⟩
        · obtain ⟨a, ha, hold⟩ := oz
          rw [hz1, wR''] at ha
          exact decide_eq_true ⟨a, ha, hold⟩
        · show ((replayRecord (startsLabelled st'.strands) st'.wiring z.1)[z.2]?).map Prod.snd =
            ((replayRecord (startsLabelled st.strands) st.wiring r)[z.2]?).map Prod.snd
          rw [hz1, repR'']
        · intro u' hu' hus hzu
          have sub' : [((.inl ω, [(r, false)]) : MacroVertex), u'].Subperm st.1.2.2 := by
            by_cases hud : u' = (.inl ω, [(r, false)])
            · subst hud
              rw [h.nodes_eq, List.mem_append] at hu'
              rcases hu' with hu' | hu'
              · exact pair_subperm_of_eraseAll _ _ hu' (by simp [exitOld])
              · exfalso
                simp only [exitNew, List.mem_cons, List.not_mem_nil, or_false] at hu'
                rcases hu' with hu' | hu' | hu'
                · exact absurd (congrArg (fun w => w.2.length) hu') (by simp [stripNode])
                · exact absurd (congrArg (fun w => w.2.length) hu') (by simp [stripNode])
                · have := congrArg (fun w => w.2) hu'
                  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
                  exact rr'' this
            · exact (List.nodup_cons.mpr ⟨by simpa using Ne.symm hud, List.nodup_singleton _⟩).subperm
                fun w hw => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl
                  · exact vacS
                  · exact hus
          exact nodeStartsAt_two T listOne tsrc wf opp (lr.hlen_owners wf) sub' oldR (lr.lens rIn oldR) hzs hzu
    · intro _ _ _ z _ _ _ _ z' _ _ _ y' hy hy'
      by_cases hz1 : z.1 = r''
      · by_cases hz1' : z'.1 = r''
        · simp only [hz1, hz1', ↓reduceIte, Option.some.injEq] at hy hy'
          have h₂ : z.2 = z'.2 := (congrArg Prod.snd hy).trans (congrArg Prod.snd hy').symm
          exact Prod.ext (hz1.trans hz1'.symm) h₂
        · simp [hz1'] at hy'
      · simp [hz1] at hy
    · intro u hu _ z hz _ hnone
      simp only [exitNew, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · rw [nodeStartsAt_strip] at hz; exact absurd hz List.not_mem_nil
      · rw [nodeStartsAt_strip] at hz; exact absurd hz List.not_mem_nil
      · exfalso
        have hz1 := (vacStarts z hz).1
        simp [hz1] at hnone
  have items : RegionStep st st' E [] (T.exitOld s ℓ prev y₁ y₂ ω r) (T.exitNew s ℓ prev y₁ y₂ ω r x r'') []
      (exitFresh st.1 ℓ r x r'') ∧
    LocalJoins T listOne tsrc st st' E (T.exitOld s ℓ prev y₁ y₂ ω r) (T.exitNew s ℓ prev y₁ y₂ ω r x r'')
      (exitFresh st.1 ℓ r x r'') ∧ OriginsInDrawing T st st' E ∧ NewNodeStarts T listOne tsrc st st' ∧
    (StripLabels T st → StripLabels T st') := by
    refine ⟨h, hloc, horig, hstarts, fun hs => h.stripLabels hs fun v hv _ sh legIn yIn yOut legOut hvs => ?_⟩
    simp only [exitNew, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [repOff' y₁ (fun e => r''New (e ▸ y₁In)), repOff' y₂ (fun e => r''New (e ▸ y₂In))]
      exact hs _ stripS s ℓ y₁ y₂ prev rfl
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      rw [repOff' r rr'', repR'']
    · exact absurd (congrArg (fun w => w.2.length) hvs) (by simp [stripNode])
  -- the replay facts after the step
  have replays : ReplaysOn T.oldLetters st'.1 (replayRecord L E) := by
    obtain ⟨-, -, rp⟩ := T.exitVac_records st.1 wf s ℓ prev y₁ y₂ ω r x r'' X hn hω oldR wℓ wprev wy new xr''
    have lenL : (L r).length ≤ n := le_of_eq (by rw [← List.length_map Prod.fst, lr.replays r rIn oldR])
    obtain ⟨o₁, o₂⟩ := replay_contEvents r n [r''] L lenL (by simpa using rr'') (List.nodup_singleton _)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact fr'')
    refine rp _ (fun e he hold => ?_) ?_
    · rw [show replayRecord L E e = L e from o₂ e (fun h' => r''New (List.mem_singleton.mp h' ▸ he))]
      exact lr.replays e he hold
    · rw [show replayRecord L E r'' = L r from o₁ r'' (List.mem_singleton_self _)]
      exact lr.replays r rIn oldR
  have newStripYs : ∀ v ∈ T.exitNew s ℓ prev y₁ y₂ ω r x r'', ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord st'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord st'.1 yOut, a.1 ∈ T.oldLetters := by
    intro v hv sh legIn yIn yOut legOut hvs
    simp only [exitNew, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      obtain ⟨o₁, o₂⟩ := lr.strip_ys _ stripS s ℓ y₁ y₂ prev rfl
      exact ⟨fun a ha => o₁ a (by rw [← kw y₁ y₁In]; exact ha), fun a ha => o₂ a (by rw [← kw y₂ y₂In]; exact ha)⟩
    · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨-, -, rfl, -, rfl⟩ := hvs
      exact ⟨fun a ha => oldR a (by rw [← kr]; exact ha), fun a ha => oldR a (by rw [← wR'']; exact ha)⟩
    · exact absurd (congrArg (fun w => w.2.length) hvs) (by simp [stripNode])
  refine ⟨⟨CarriesLabels.of_items items, lr.step h replays
    (newOwners_of_inl fun v hv => ?_) newStripYs⟩, fun _ ho => h.ownerLabels_of_inl ho fun v hv => ?_⟩
  all_goals
    simp only [exitNew, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end ReplayTable

end SymPlGH.Record.Direct
