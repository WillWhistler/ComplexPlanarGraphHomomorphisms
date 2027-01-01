module

public import SymPlGH.Even.Direct.RegionStepLabels
public import SymPlGH.Even.Direct.SegmentReplay

/-!
# The label components through a step in region form

Lemmas 14.23 and 14.34 (the strands run through the gates, the host passages,
the genuine cups and caps and the owners; every event of the record moves labelled letters). A step in region form
(`RegionStep`) joins the letters whose origins are joined when its new region joins what the old region joined
(`RegionStep.originJoins`). A chain of passages of old letters of the state is followed letter by letter: its steps at
nodes outside the region are steps of the new state, and its runs through the region are replaced by the joins of the
new region between the letters of the new region whose origins the runs reach. A letter of a ribbon of both drawings
at a port of the region is a letter of the new region (`RegionStep.regionLetter_of_port`); one at no port of the region
starts no run, and is the origin of no letter of a new ribbon (`RegionStep.joins_of_origin`). So the step keeps the
label components (`RegionStep.labelComponents`).

A move that bears wires (`MacroState.afterBorn`, Theorem 14.10) starts new strands on
them. When the born wires are fresh
(`BornFresh`), a record reads only the ribbons its events name (`replayG_agree`), so every letter of a born wire carries
its own position as its label (`positionLabel_afterBorn_born`) and every other letter the label it has after the move
alone (`positionLabel_afterBorn_old`); two letters with one born label are equal (`newLabelJoins_afterBorn`), and an
origin of the move is an origin with the born wires replayed onto themselves (`moveOrigin_afterBorn`). With these the
move keeps the label components by `labelComponentsAfterNew`, the born starts being its new labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Chains, strands and events -/

/-- **The two ends of a chain are equal, or each lies on a step.** -/
theorem eqvGen_ends {α : Type} {r : α → α → Prop} {a b : α} (h : Relation.EqvGen r a b) :
    a = b ∨ ((∃ d, r a d ∨ r d a) ∧ ∃ d, r b d ∨ r d b) := by
  induction h with
  | rel x y hxy => exact Or.inr ⟨⟨y, Or.inl hxy⟩, ⟨x, Or.inr hxy⟩⟩
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨-, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩

/-- The first step of a chain of steps. -/
theorem transGen_first {α : Type} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) : ∃ c, r a c := by
  induction h with
  | single h => exact ⟨_, h⟩
  | tail _ _ ih => exact ih

/-- The last step of a chain of steps. -/
theorem transGen_last {α : Type} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) : ∃ c, r c b := by
  induction h with
  | single h => exact ⟨_, h⟩
  | tail _ h => exact ⟨_, h⟩

/-- The positions an event writes lie on its output ribbons. -/
theorem WiringEvent.mem_outPositions {ev : WiringEvent} {q : ℕ × ℕ} (h : q ∈ ev.outPositions) :
    ∃ iv ∈ ev.outputs, iv.1 = q.1 := by
  obtain ⟨iv, hiv, hq⟩ := List.mem_flatMap.mp h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  exact ⟨iv, hiv, rfl⟩

/-- The positions an event reads lie on its input ribbons. -/
theorem WiringEvent.mem_inPositions {ev : WiringEvent} {p : ℕ × ℕ} (h : p ∈ ev.inPositions) :
    ∃ iv ∈ ev.inputs, iv.1 = p.1 := by
  unfold WiringEvent.inPositions at h
  split at h
  · obtain ⟨iv, hiv, hp⟩ := List.mem_flatMap.mp (List.mem_reverse.mp h)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨iv, hiv, rfl⟩
  · obtain ⟨iv, hiv, hp⟩ := List.mem_flatMap.mp h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨iv, hiv, rfl⟩

/-- **The origin of a letter on a ribbon that no event writes is the letter itself.** -/
theorem moveOrigin_unwritten {E : List WiringEvent} {x z : ℕ × ℕ} (h : MoveOrigin E x z)
    (hx : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ x.1) : z = x := by
  rcases h with ⟨-, rfl⟩ | ⟨ht, -⟩
  · rfl
  · obtain ⟨y, ev, hev, i, -, hq⟩ := transGen_last ht
    obtain ⟨iv, hiv, he⟩ := WiringEvent.mem_outPositions (List.mem_of_getElem? hq)
    exact absurd he (hx ev hev iv hiv)

/-- **The origin of another letter is read by an event.** -/
theorem moveOrigin_read {E : List WiringEvent} {x z : ℕ × ℕ} (h : MoveOrigin E x z) (hne : z ≠ x) :
    ∃ ev ∈ E, ∃ iv ∈ ev.inputs, iv.1 = z.1 := by
  rcases h with ⟨-, rfl⟩ | ⟨ht, -⟩
  · exact absurd rfl hne
  · obtain ⟨y, ev, hev, i, hp, -⟩ := transGen_first ht
    exact ⟨ev, hev, WiringEvent.mem_inPositions (List.mem_of_getElem? hp)⟩

/-- **The letters a node passes lie on ribbons at its ports.** -/
theorem passesAt_ports {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {p : MacroState} {v : MacroVertex} {x y : ℕ × ℕ}
    (h : PassesAt T listOne tsrc p v x y) : (∃ q ∈ v.2, q.1 = x.1) ∧ ∃ q ∈ v.2, q.1 = y.1 := by
  rcases h with ⟨recipe, -, j, j', hj, hj', -⟩ | ⟨yIn, yOut, k, hkind, rfl, rfl, -⟩
  · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hj)
    obtain ⟨q', hq', hy⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hj')
    exact ⟨⟨q, hq, (mem_portPlaces hx).1.symm⟩, ⟨q', hq', (mem_portPlaces hy).1.symm⟩⟩
  · rcases hkind with ⟨s, legIn, legOut, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
    · exact ⟨⟨(yIn, false), by simp [stripNode], rfl⟩, ⟨(yOut, true), by simp [stripNode], rfl⟩⟩
    · exact ⟨⟨(g.yIn, false), by simp [hostPassNode], rfl⟩, ⟨(g.yOut, true), by simp [hostPassNode], rfl⟩⟩

/-- A letter position of a drawing lies on one of its ribbons. -/
private theorem ribbon_of_mem {d : Macro} {r : ℕ × ℕ} (h : r ∈ drawingPositions d) : r.1 ∈ d.ribbonNames := by
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp h
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
  exact he

namespace RegionStep

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {s s' : MacroState} {E : List WiringEvent} {more : WordProgram}
  {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}

/-- A ribbon of the drawing that the step does not remove is a ribbon of the new drawing. -/
theorem mem_names_of_kept (h : RegionStep s s' E more R R' I fresh) {e : ℕ} (hs : e ∈ s.1.ribbonNames)
    (hI : e ∉ I) : e ∈ s'.1.ribbonNames := by
  rw [h.drawing]
  exact (mem_names_replaceRegion _ R R' I fresh e).mpr (Or.inl ⟨hs, hI⟩)

/-- **A letter of the new drawing on an internal ribbon, or on a ribbon at a port of the region, is a letter of the new
region** (`RegionLetter`): an internal ribbon of the new drawing is written again as a fresh one, and a port of the
region on a kept ribbon is a port of the new region. -/
theorem regionLetter_of_port (h : RegionStep s s' E more R R' I fresh) {c : ℕ × ℕ}
    (hc : c ∈ drawingPositions s'.1) (hold : OldPlace T s' c) (hR : c.1 ∈ I ∨ ∃ v ∈ R, ∃ q ∈ v.2, q.1 = c.1) :
    RegionLetter T s' R' fresh c := by
  refine ⟨hc, hold, ?_⟩
  by_cases hI : c.1 ∈ I
  · left
    have he : c.1 ∈ s'.1.ribbonNames := ribbon_of_mem hc
    rw [h.drawing] at he
    rcases (mem_names_replaceRegion _ R R' I fresh c.1).mp he with ⟨-, hI'⟩ | hf
    · exact absurd hI hI'
    · exact hf
  · right
    rcases hR with hR | ⟨v, hv, q, hq, hqc⟩
    · exact absurd hR hI
    · obtain ⟨v', hv', hq'⟩ := h.ports v hv q hq (by rw [hqc]; exact hI)
      exact ⟨v', hv', q, hq', hqc⟩

/-- The joins of the new region are passages of the new state. -/
theorem passes_of_new (h : RegionStep s s' E more R R' I fresh) {a b : ℕ × ℕ}
    (hab : Relation.EqvGen
      (fun a b => OldPlace T s' a ∧ OldPlace T s' b ∧ ∃ v ∈ R', PassesAt T listOne tsrc s' v a b) a b) :
    Relation.EqvGen (Passes T listOne tsrc s') a b :=
  Relation.EqvGen.mono (fun _ _ ⟨ha, hb, v, hv, hp⟩ => ⟨ha, hb, v, by rw [h.nodes_eq]; exact List.mem_append_right _ hv,
    hp⟩) a b hab

/-- **A letter of a ribbon of both drawings is joined in the new state to every letter of the new region whose origin a
run through the region reaches from it.** At a port of the region it is a letter of the new region itself; otherwise
no run starts at it, and the only letter whose origin it is is itself. -/
theorem joins_of_origin (h : RegionStep s s' E more R R' I fresh) (hloc : LocalJoins T listOne tsrc s s' E R R' fresh)
    {d : ℕ × ℕ} (hd : d ∈ drawingPositions s'.1) (hds : d.1 ∈ s.1.ribbonNames) (hold : OldPlace T s' d)
    {a : ℕ × ℕ} (ha : RegionLetter T s' R' fresh a) {za : ℕ × ℕ} (hza : MoveOrigin E a za)
    (hc : Relation.EqvGen
      (fun a b => OldPlace T s a ∧ OldPlace T s b ∧ ∃ v ∈ R, PassesAt T listOne tsrc s v a b) za d) :
    Relation.EqvGen (Passes T listOne tsrc s') d a := by
  have hdE := (h.both_ribbon (ribbon_of_mem hd) hds).2
  by_cases hreg : RegionLetter T s' R' fresh d
  · exact h.passes_of_new T listOne tsrc
      (hloc d a hreg ha d za (Or.inl ⟨hdE, rfl⟩) hza (Relation.EqvGen.symm _ _ hc))
  · have port : ∀ v ∈ R, ∀ q ∈ v.2, q.1 = d.1 → False := fun v hv q hq hqd =>
      hreg (h.regionLetter_of_port T hd hold (Or.inr ⟨v, hv, q, hq, hqd⟩))
    obtain rfl : za = d := by
      rcases eqvGen_ends hc with e | ⟨-, e, ⟨-, -, v, hv, hp⟩ | ⟨-, -, v, hv, hp⟩⟩
      · exact e
      · obtain ⟨q, hq, hqd⟩ := (passesAt_ports T listOne tsrc hp).1
        exact (port v hv q hq hqd).elim
      · obtain ⟨q, hq, hqd⟩ := (passesAt_ports T listOne tsrc hp).2
        exact (port v hv q hq hqd).elim
    have has : a.1 ∈ s.1.ribbonNames := by
      by_contra has
      have hne : za ≠ a := fun e => has (e ▸ hds)
      obtain ⟨ev, hev, iv, hiv, hivd⟩ := moveOrigin_read hza hne
      rcases h.inputs ev hev iv hiv with hI | ⟨v, hv, q, hq, hqd⟩ | hns
      · exact hreg (h.regionLetter_of_port T hd hold (Or.inl (hivd ▸ hI)))
      · exact port v hv q hq (hqd.trans hivd)
      · exact hns (hivd ▸ hds)
    obtain rfl := moveOrigin_unwritten hza (h.both_ribbon (ribbon_of_mem ha.1) has).2
    exact Relation.EqvGen.refl _

/-- **A step in region form joins the letters whose origins are joined** (Section 14), when its new region joins
what the old region joined. -/
theorem originJoins (h : RegionStep s s' E more R R' I fresh) (hloc : LocalJoins T listOne tsrc s s' E R R' fresh) :
    OriginJoins T listOne tsrc s s' E := by
  intro x hx y hy hox hoy zx zy hmx hmy hchain
  -- the letters joined to `x` that a letter `c` of the state accounts for
  let Inv : ℕ × ℕ → Prop := fun c =>
    ((c ∈ drawingPositions s'.1 ∧ c.1 ∈ s.1.ribbonNames ∧ OldPlace T s' c) →
        Relation.EqvGen (Passes T listOne tsrc s') x c) ∧
      ∀ a, RegionLetter T s' R' fresh a → ∀ za, MoveOrigin E a za →
        Relation.EqvGen (fun a b => OldPlace T s a ∧ OldPlace T s b ∧ ∃ v ∈ R, PassesAt T listOne tsrc s v a b) za c →
          Relation.EqvGen (Passes T listOne tsrc s') x a
  have hxname : x.1 ∈ s'.1.ribbonNames := ribbon_of_mem hx
  have start : Inv zx := by
    by_cases hxs : x.1 ∈ s.1.ribbonNames
    · obtain rfl := moveOrigin_unwritten hmx (h.both_ribbon hxname hxs).2
      exact ⟨fun _ => Relation.EqvGen.refl _, fun a ha za hza hc =>
        h.joins_of_origin T listOne tsrc hloc hx hxs hox ha hza hc⟩
    · have hxreg : RegionLetter T s' R' fresh x := ⟨hx, hox, Or.inl ((h.names_sub hxname).resolve_left hxs)⟩
      refine ⟨fun ⟨hz, hzs, hzo⟩ => Relation.EqvGen.symm _ _
        (h.joins_of_origin T listOne tsrc hloc hz hzs hzo hxreg hmx (Relation.EqvGen.refl _)), ?_⟩
      intro a ha za hza hc
      exact h.passes_of_new T listOne tsrc (hloc x a hxreg ha zx za hmx hza (Relation.EqvGen.symm _ _ hc))
  have step : ∀ c d, Passes T listOne tsrc s c d → (Inv c ↔ Inv d) := by
    rintro c d ⟨hoc, hod, v, hv, hp⟩
    obtain ⟨⟨qc, hqc, hqcc⟩, ⟨qd, hqd, hqdd⟩⟩ := passesAt_ports T listOne tsrc hp
    by_cases hvR : v ∈ R
    · have hrun : Relation.EqvGen
          (fun a b => OldPlace T s a ∧ OldPlace T s b ∧ ∃ v ∈ R, PassesAt T listOne tsrc s v a b) c d :=
        Relation.EqvGen.rel _ _ ⟨hoc, hod, v, hvR, hp⟩
      constructor
      · rintro ⟨-, hc2⟩
        refine ⟨fun ⟨hdd, hds, hdo⟩ => ?_, fun a ha za hza hzd => hc2 a ha za hza
          (Relation.EqvGen.trans _ _ _ hzd (Relation.EqvGen.symm _ _ hrun))⟩
        have hdE := (h.both_ribbon (ribbon_of_mem hdd) hds).2
        exact hc2 d (h.regionLetter_of_port T hdd hdo (Or.inr ⟨v, hvR, qd, hqd, hqdd⟩)) d (Or.inl ⟨hdE, rfl⟩)
          (Relation.EqvGen.symm _ _ hrun)
      · rintro ⟨-, hd2⟩
        refine ⟨fun ⟨hcc, hcs, hco⟩ => ?_, fun a ha za hza hzc => hd2 a ha za hza
          (Relation.EqvGen.trans _ _ _ hzc hrun)⟩
        have hcE := (h.both_ribbon (ribbon_of_mem hcc) hcs).2
        exact hd2 c (h.regionLetter_of_port T hcc hco (Or.inr ⟨v, hvR, qc, hqc, hqcc⟩)) c (Or.inl ⟨hcE, rfl⟩) hrun
    · -- a node outside the region: the step is a step of the new state
      have hv' : v ∈ s'.1.2.2 := by
        rw [h.nodes_eq]
        exact List.mem_append_left _ (mem_eraseAll_keep _ _ hv hvR)
      have kept : ∀ z : ℕ × ℕ, OldPlace T s z → ∀ q ∈ v.2, q.1 = z.1 →
          z ∈ drawingPositions s'.1 ∧ z.1 ∈ s.1.ribbonNames ∧ OldPlace T s' z := by
        intro z hz q hq hqz
        have hzs : z.1 ∈ s.1.ribbonNames := hqz ▸ h.wf.ports v hv q hq
        have hzI : z.1 ∉ I := hqz ▸ h.outside v hv hvR q hq
        have hz' : z.1 ∈ s'.1.ribbonNames := h.mem_names_of_kept hzs hzI
        have hw := (h.both_ribbon hz' hzs).1
        have hlt : z.2 < (macroWord s'.1 z.1).length := by
          obtain ⟨a, ha, -⟩ := hz
          rw [hw]
          exact (List.getElem?_eq_some_iff.mp ha).1
        exact ⟨mem_drawingPositions hz' hlt, hzs, ((h.oldPlace_both T hz' hzs z.2).mpr hz)⟩
      obtain ⟨hcd, hcs, hco⟩ := kept c hoc qc hqc hqcc
      obtain ⟨hdd, hds, hdo⟩ := kept d hod qd hqd hqdd
      have hstep : Relation.EqvGen (Passes T listOne tsrc s') c d :=
        Relation.EqvGen.rel _ _ ⟨hco, hdo, v, hv', (h.passesAt_kept T listOne tsrc hv hv' c d).mpr hp⟩
      constructor
      · rintro ⟨hc1, -⟩
        have hxd := Relation.EqvGen.trans _ _ _ (hc1 ⟨hcd, hcs, hco⟩) hstep
        exact ⟨fun _ => hxd, fun a ha za hza hzd => Relation.EqvGen.trans _ _ _ hxd
          (h.joins_of_origin T listOne tsrc hloc hdd hds hdo ha hza hzd)⟩
      · rintro ⟨hd1, -⟩
        have hxc := Relation.EqvGen.trans _ _ _ (hd1 ⟨hdd, hds, hdo⟩) (Relation.EqvGen.symm _ _ hstep)
        exact ⟨fun _ => hxc, fun a ha za hza hzc => Relation.EqvGen.trans _ _ _ hxc
          (h.joins_of_origin T listOne tsrc hloc hcd hcs hco ha hza hzc)⟩
  have along : ∀ c d, Relation.EqvGen (Passes T listOne tsrc s) c d → (Inv c ↔ Inv d) := by
    intro c d hcd
    induction hcd with
    | rel c d hcd' => exact step c d hcd'
    | refl => exact Iff.rfl
    | symm c d _ ih => exact ih.symm
    | trans c d e _ _ ih1 ih2 => exact ih1.trans ih2
  have hzy := (along _ _ hchain).mp start
  have hyname : y.1 ∈ s'.1.ribbonNames := ribbon_of_mem hy
  by_cases hys : y.1 ∈ s.1.ribbonNames
  · obtain rfl := moveOrigin_unwritten hmy (h.both_ribbon hyname hys).2
    exact hzy.1 ⟨hy, hys, hoy⟩
  · exact hzy.2 y ⟨hy, hoy, Or.inl ((h.names_sub hyname).resolve_left hys)⟩ zy hmy (Relation.EqvGen.refl _)

/-- **A step in region form keeps the label components** (Section 14), when its labelled old letters come from old
letters of the state with their labels, its new region joins what the old region joined, and its node starts continue
those of the state. -/
theorem labelComponents (h : RegionStep s s' E more R R' I fresh) (hlc : LabelComponents T listOne tsrc s)
    (hloc : LocalJoins T listOne tsrc s s' E R R' fresh) (horig : OriginsInDrawing T s s' E)
    (hstarts : NewNodeStarts T listOne tsrc s s') : LabelComponents T listOne tsrc s' :=
  labelComponentsAfterMove T listOne tsrc s s' E hlc horig (h.originJoins T listOne tsrc hloc) hstarts

end RegionStep


/-! ## Born wires -/

section Generic

variable {α : Type} {dualA passA : α → α}

end Generic

variable {s : MacroState} {d' : Macro} {E : List WiringEvent} {B : List (ℕ × Word)}

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

end SymPlGH.Record.Direct
