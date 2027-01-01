module

public import SymPlGH.Even.Direct.Tag0ALabels
public import SymPlGH.Even.Direct.RegionStepComponents

/-!
# Steps that carry the labels, states with one replay, and labels that stay on their ribbon

Theorem 14.10 and Lemmas 14.23 and 14.34. A step of a move
carries the label invariants and the owner labels and keeps the replay facts with the labelled letters after it
(`ReplayTable.LabelStep`); such steps compose along a move, the labelled letters replayed along the events of each
(`ReplayTable.LabelStep.trans`, `ReplayTable.LabelStep.afterMove`), and a renaming that moves only ribbons without old
letters is one (`ReplayTable.labelStep_renamePhysical`).

The label invariants read the drawing and the replay of the record from the starts on its ribbons only: two states with
one drawing whose replays agree on its ribbons have the same label components, owner labels and strip labels
(`ReplayTable.labelComponents_congr`, `ReplayTable.ownerLabels_congr`, `ReplayTable.stripLabels_congr`), so the step
from one to the other carries them (`ReplayTable.labelStep_congr`).

The wires born in a move (Section 14) start their own strands. Their labels stay on their ribbon until an event reads it
(`OwnLabels`): at such a name the replayed letter at every index carries the label of that index of the name, and no
other ribbon carries a label starting at the name. A record whose events name none of these names keeps this
(`OwnLabels.afterEvents`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A step carries the labels**: it carries the label invariants and the owner labels, and keeps the replay facts
with the labelled letters `L'` after it. -/
def LabelStep (st st' : MacroState) (L' : ℕ → LabelledWord) : Prop :=
  (CarriesLabels T listOne tsrc st st' ∧ LabelReplay T st' L') ∧ CarriesOwners T listOne tsrc st st'

variable {T listOne tsrc}

/-- **Steps carrying the labels compose.** -/
theorem LabelStep.trans {st₁ st₂ st₃ : MacroState} {L₂ L₃ : ℕ → LabelledWord}
    (h₁ : LabelStep T listOne tsrc st₁ st₂ L₂) (h₂ : LabelStep T listOne tsrc st₂ st₃ L₃) :
    LabelStep T listOne tsrc st₁ st₃ L₃ :=
  ⟨⟨h₁.1.1.trans h₂.1.1, h₂.1.2⟩, CarriesOwners.trans h₁.1.1 h₁.2 h₂.2⟩

/-- A step carrying the labels reaches an equal state. -/
theorem LabelStep.of_eq {st st' st'' : MacroState} {L' : ℕ → LabelledWord} (h : LabelStep T listOne tsrc st st' L')
    (e : st' = st'') : LabelStep T listOne tsrc st st'' L' :=
  e ▸ h

/-- A step carrying the labels keeps the replay facts with equal labelled letters. -/
theorem LabelStep.of_eqL {st st' : MacroState} {L' L'' : ℕ → LabelledWord} (h : LabelStep T listOne tsrc st st' L')
    (e : L' = L'') : LabelStep T listOne tsrc st st' L'' :=
  e ▸ h

/-- **The empty step carries the labels.** -/
theorem LabelStep.refl {st : MacroState} {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    LabelStep T listOne tsrc st st L :=
  ⟨⟨CarriesLabels.refl st, lr⟩, fun _ h => h⟩

/-- **Two moves in a row carrying the labels are one move**, with the events of both and the labelled letters replayed
along them. -/
theorem LabelStep.afterMove {st : MacroState} {d d' : Macro} {E E' : List WiringEvent} {L : ℕ → LabelledWord}
    (h₁ : LabelStep T listOne tsrc st (st.afterMove d E) (replayRecord L E))
    (h₂ : LabelStep T listOne tsrc (st.afterMove d E) ((st.afterMove d E).afterMove d' E')
      (replayRecord (replayRecord L E) E')) :
    LabelStep T listOne tsrc st (st.afterMove d' (E ++ E')) (replayRecord L (E ++ E')) := by
  rw [replayRecord_append, ← MacroState.afterMove_afterMove]
  exact h₁.trans h₂

variable (T listOne tsrc) in
/-- **A step carries the label invariants of a state**: the owner labels, the label components and the strip labels
together, and it keeps the replay facts with the labelled letters `L'` after it. -/
def RouteStep (st st' : MacroState) (L' : ℕ → LabelledWord) : Prop :=
  (T.RouteLabels listOne tsrc st → T.RouteLabels listOne tsrc st') ∧ LabelReplay T st' L'

/-- **A step carrying the labels carries the label invariants of a state.** -/
theorem LabelStep.route {st st' : MacroState} {L' : ℕ → LabelledWord} (h : LabelStep T listOne tsrc st st' L') :
    RouteStep T listOne tsrc st st' L' :=
  ⟨fun hs => ⟨h.2 hs.2.2 hs.1, h.1.1.1 hs.2.1, h.1.1.2 hs.2.2⟩, h.1.2⟩

/-- **Steps carrying the label invariants of a state compose.** -/
theorem RouteStep.trans {st₁ st₂ st₃ : MacroState} {L₂ L₃ : ℕ → LabelledWord}
    (h₁ : RouteStep T listOne tsrc st₁ st₂ L₂) (h₂ : RouteStep T listOne tsrc st₂ st₃ L₃) :
    RouteStep T listOne tsrc st₁ st₃ L₃ :=
  ⟨fun hs => h₂.1 (h₁.1 hs), h₂.2⟩

/-- A step carrying the label invariants of a state reaches an equal state. -/
theorem RouteStep.of_eq {st st' st'' : MacroState} {L' : ℕ → LabelledWord} (h : RouteStep T listOne tsrc st st' L')
    (e : st' = st'') : RouteStep T listOne tsrc st st'' L' :=
  e ▸ h

/-- A step carrying the label invariants of a state keeps the replay facts with equal labelled letters. -/
theorem RouteStep.of_eqL {st st' : MacroState} {L' L'' : ℕ → LabelledWord} (h : RouteStep T listOne tsrc st st' L')
    (e : L' = L'') : RouteStep T listOne tsrc st st' L'' :=
  e ▸ h

/-- **Two moves in a row carrying the label invariants of a state are one move.** -/
theorem RouteStep.afterMove {st : MacroState} {d d' : Macro} {E E' : List WiringEvent} {L : ℕ → LabelledWord}
    (h₁ : RouteStep T listOne tsrc st (st.afterMove d E) (replayRecord L E))
    (h₂ : RouteStep T listOne tsrc (st.afterMove d E) ((st.afterMove d E).afterMove d' E')
      (replayRecord (replayRecord L E) E')) :
    RouteStep T listOne tsrc st (st.afterMove d' (E ++ E')) (replayRecord L (E ++ E')) := by
  rw [replayRecord_append, ← MacroState.afterMove_afterMove]
  exact h₁.trans h₂

variable (T listOne tsrc)

/-- **A renaming that moves only ribbons without old letters carries the labels**, with the same labelled letters
(Lemmas 14.8, 14.23 and 14.34). -/
theorem labelStep_renamePhysical (st : MacroState) (σ : ℕ ≃ ℕ) (wf : st.1.WellFormed) {Lw : ℕ → LabelledWord}
    (lr : LabelReplay T st Lw)
    (moved : ∀ e ∈ st.1.ribbonNames, σ e ≠ e → macroWord st.1 e ≠ [] ∧ ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) :
    LabelStep T listOne tsrc st (st.afterMove (st.1.rename σ) []) Lw :=
  ⟨⟨(T.renamePhysical_carriesOwners listOne tsrc st σ wf lr moved).1, lr.rename_physical σ moved⟩,
    (T.renamePhysical_carriesOwners listOne tsrc st σ wf lr moved).2⟩

/-! ## States with one replay -/

variable {T listOne tsrc}

section Congr

variable {p p' : MacroState}

/-- The labels of the ports of a ribbon read the replay of the ribbon only. -/
theorem portLabels_congr_replay {q : ℕ × Bool}
    (h : replayRecord (startsLabelled p'.strands) p'.wiring q.1 =
      replayRecord (startsLabelled p.strands) p.wiring q.1) :
    portLabels p' q = portLabels p q := by
  unfold portLabels
  rw [h]

variable (T listOne tsrc) in
/-- The places at which the nodes of a well-formed drawing start strands lie on its ribbons. -/
theorem nodeStartPlaces_ribbon (wf : p.1.WellFormed) {x : ℕ × ℕ} (hx : x ∈ nodeStartPlaces T listOne tsrc p) :
    x.1 ∈ p.1.ribbonNames := by
  rw [nodeStartPlaces_eq] at hx
  obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.mp hx
  obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hxv
  rw [(mem_portPlaces hxq).1]
  exact wf.ports v hv q hq

/-- A letter position of the drawing lies on a ribbon. -/
theorem ribbon_of_mem_drawingPositions {m : Macro} {x : ℕ × ℕ} (hx : x ∈ drawingPositions m) :
    x.1 ∈ m.ribbonNames := by
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
  exact he

variable (T listOne tsrc) in
/-- **Two states with one drawing whose replays agree on its ribbons have the same label components.** -/
theorem labelComponents_congr (hd : p'.1 = p.1) (wf : p.1.WellFormed)
    (hr : ∀ e ∈ p.1.ribbonNames,
      replayRecord (startsLabelled p'.strands) p'.wiring e = replayRecord (startsLabelled p.strands) p.wiring e) :
    LabelComponents T listOne tsrc p' ↔ LabelComponents T listOne tsrc p := by
  obtain ⟨d, r⟩ := p'
  obtain rfl : d = p.1 := hd
  have pos : ∀ x : ℕ × ℕ, x.1 ∈ p.1.ribbonNames → positionLabel (p.1, r) x = positionLabel p x := by
    intro x hx
    unfold positionLabel
    rw [hr x.1 hx]
  have ports : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, portLabels (p.1, r) q = portLabels p q :=
    fun v hv q hq => portLabels_congr_replay (hr q.1 (wf.ports v hv q hq))
  have starts : nodeStartPlaces T listOne tsrc (p.1, r) = nodeStartPlaces T listOne tsrc p := by
    rw [nodeStartPlaces_eq, nodeStartPlaces_eq]
    exact List.flatMap_congr fun v hv =>
      nodeStartsAt_congr T listOne tsrc (fun _ _ => rfl) (ports v hv) fun _ _ _ _ => rfl
  unfold LabelComponents
  rw [starts]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx y hy ox oy l lx ly => ?_, fun x hx y hy ox oy hxy => ?_⟩
    · rw [← pos x (ribbon_of_mem_drawingPositions hx)] at lx
      rw [← pos y (ribbon_of_mem_drawingPositions hy)] at ly
      exact h₁ x hx y hy ox oy l lx ly
    · rw [← pos x (nodeStartPlaces_ribbon T listOne tsrc wf hx),
        ← pos y (nodeStartPlaces_ribbon T listOne tsrc wf hy)] at hxy
      exact h₂ x hx y hy ox oy hxy
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx y hy ox oy l lx ly => ?_, fun x hx y hy ox oy hxy => ?_⟩
    · rw [pos x (ribbon_of_mem_drawingPositions hx)] at lx
      rw [pos y (ribbon_of_mem_drawingPositions hy)] at ly
      exact h₁ x hx y hy ox oy l lx ly
    · rw [pos x (nodeStartPlaces_ribbon T listOne tsrc wf hx),
        pos y (nodeStartPlaces_ribbon T listOne tsrc wf hy)] at hxy
      exact h₂ x hx y hy ox oy hxy

variable (listOne tsrc) in
/-- **Two states with one drawing whose replays agree on its ribbons have the same owner labels.** -/
theorem ownerLabels_congr (hd : p'.1 = p.1) (wf : p.1.WellFormed)
    (hr : ∀ e ∈ p.1.ribbonNames,
      replayRecord (startsLabelled p'.strands) p'.wiring e = replayRecord (startsLabelled p.strands) p.wiring e) :
    OwnerLabels listOne tsrc p' ↔ OwnerLabels listOne tsrc p := by
  obtain ⟨d, r⟩ := p'
  obtain rfl : d = p.1 := hd
  have ports : ∀ v ∈ p.1.2.2, v.2.flatMap (portLabels (p.1, r)) = v.2.flatMap (portLabels p) :=
    fun v hv => List.flatMap_congr fun q hq => portLabels_congr_replay (hr q.1 (wf.ports v hv q hq))
  constructor
  · intro h v hv recipe hrec
    rw [← ports v hv]
    exact h v hv recipe hrec
  · intro h v hv recipe hrec
    show OwnerTyped p.1.1 listOne tsrc recipe (v.2.flatMap (portLabels (p.1, r)))
    rw [ports v hv]
    exact h v hv recipe hrec

variable (T) in
/-- **Two states with one drawing whose replays agree on its ribbons have the same strip labels.** -/
theorem stripLabels_congr (hd : p'.1 = p.1) (wf : p.1.WellFormed)
    (hr : ∀ e ∈ p.1.ribbonNames,
      replayRecord (startsLabelled p'.strands) p'.wiring e = replayRecord (startsLabelled p.strands) p.wiring e) :
    StripLabels T p' ↔ StripLabels T p := by
  obtain ⟨d, r⟩ := p'
  obtain rfl : d = p.1 := hd
  have ys : ∀ v ∈ p.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut → yIn ∈ p.1.ribbonNames ∧ yOut ∈ p.1.ribbonNames := by
    intro v hv sh legIn yIn yOut legOut hvs
    exact ⟨wf.ports v hv (yIn, false) (by rw [hvs]; simp [stripNode]),
      wf.ports v hv (yOut, true) (by rw [hvs]; simp [stripNode])⟩
  constructor
  · intro h v hv sh legIn yi yo legOut hvs
    obtain ⟨i₁, i₂⟩ := ys v hv sh legIn yi yo legOut hvs
    rw [← hr yi i₁, ← hr yo i₂]
    exact h v hv sh legIn yi yo legOut hvs
  · intro h v hv sh legIn yi yo legOut hvs
    obtain ⟨i₁, i₂⟩ := ys v hv sh legIn yi yo legOut hvs
    have e₁ := hr yi i₁
    have e₂ := hr yo i₂
    exact e₁.trans ((h v hv sh legIn yi yo legOut hvs).trans e₂.symm)

variable (T listOne tsrc) in
/-- **The step between two states with one drawing whose replays agree on its ribbons carries the labels.** -/
theorem labelStep_congr (hd : p'.1 = p.1) (wf : p.1.WellFormed)
    (hr : ∀ e ∈ p.1.ribbonNames,
      replayRecord (startsLabelled p'.strands) p'.wiring e = replayRecord (startsLabelled p.strands) p.wiring e)
    {L' : ℕ → LabelledWord} (lr : LabelReplay T p' L') : LabelStep T listOne tsrc p p' L' :=
  ⟨⟨⟨(labelComponents_congr T listOne tsrc hd wf hr).mpr, (stripLabels_congr T hd wf hr).mpr⟩, lr⟩,
    fun _ => (ownerLabels_congr listOne tsrc hd wf hr).mpr⟩

end Congr

end ReplayTable

/-! ## Labels that stay on their ribbon -/

/-- **The labels of the names `P` stay on their ribbon**: at a name of `P` the replayed letter at every index carries
the label of that index of the name, and no other ribbon carries a label starting at a name of `P`. -/
def OwnLabels (P : ℕ → Prop) (st : MacroState) : Prop :=
  ∀ p, P p → (∀ (i : ℕ) t, (replayRecord (startsLabelled st.strands) st.wiring p)[i]? = some t → t.2 = (p, i)) ∧
    ∀ x, x ≠ p → ∀ t ∈ replayRecord (startsLabelled st.strands) st.wiring x, t.2.1 ≠ p

/-- The names of a record are the names of the intervals of its events. -/
theorem mem_recordNames {E : List WiringEvent} {e : ℕ} (h : e ∈ recordNames E) : ∃ ev ∈ E, ∃ iv ∈ ev.2, iv.1 = e := by
  obtain ⟨ev, hev, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hm
  exact ⟨ev, hev, iv, hiv, rfl⟩

/-- **A record whose events name no name of `P` keeps the labels of `P` on their ribbon.** -/
theorem OwnLabels.replay {P : ℕ → Prop} {L : ℕ → LabelledWord}
    (h₁ : ∀ p, P p → ∀ (i : ℕ) t, (L p)[i]? = some t → t.2 = (p, i))
    (h₂ : ∀ p, P p → ∀ x, x ≠ p → ∀ t ∈ L x, t.2.1 ≠ p) (E : List WiringEvent)
    (hE : ∀ ev ∈ E, ∀ iv ∈ ev.2, ¬ P iv.1) :
    (∀ p, P p → ∀ (i : ℕ) t, (replayRecord L E p)[i]? = some t → t.2 = (p, i)) ∧
      ∀ p, P p → ∀ x, x ≠ p → ∀ t ∈ replayRecord L E x, t.2.1 ≠ p := by
  have off : ∀ p, P p → p ∉ recordNames E := fun p hp hm => by
    obtain ⟨ev, hev, iv, hiv, rfl⟩ := mem_recordNames hm
    exact hE ev hev iv hiv hp
  refine ⟨fun p hp i t ht => ?_, fun p hp x hx t ht => ?_⟩
  · rw [replayRecord_off p L E (off p hp)] at ht
    exact h₁ p hp i t ht
  · classical
    let L' : ℕ → LabelledWord := Function.update L p []
    have agree : ∀ y, ¬ y = p → L y = L' y := fun y hy => (Function.update_of_ne hy _ _).symm
    have names : ∀ e ∈ recordNames E, ¬ e = p := fun e he hep => off p hp (hep ▸ he)
    have sat : LabelsSat (fun l => l.1 ≠ p) L' := by
      intro y t' ht'
      by_cases hy : y = p
      · subst hy
        simp [L'] at ht'
      · rw [← agree y hy] at ht'
        exact h₂ p hp y hy t' ht'
    rw [replayRecord_agree (fun y => y = p) E agree names x hx] at ht
    exact sat.replayRecord E x t ht

/-- **A move whose events name no name of `P` keeps the labels of `P` on their ribbon.** -/
theorem OwnLabels.afterMove {P : ℕ → Prop} {st : MacroState} (h : OwnLabels P st) (d : Macro) (E : List WiringEvent)
    (hE : ∀ ev ∈ E, ∀ iv ∈ ev.2, ¬ P iv.1) : OwnLabels P (st.afterMove d E) := by
  have hr : replayRecord (startsLabelled (st.afterMove d E).strands) (st.afterMove d E).wiring =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring) E := by
    rw [MacroState.afterMove_strands, MacroState.wiring_afterMove, replayRecord_append]
  unfold OwnLabels at h ⊢
  obtain ⟨r₁, r₂⟩ := OwnLabels.replay (fun p hp => (h p hp).1) (fun p hp => (h p hp).2) E hE
  intro p hp
  rw [hr]
  exact ⟨r₁ p hp, r₂ p hp⟩

/-- Labels of fewer names stay on their ribbon. -/
theorem OwnLabels.mono {P Q : ℕ → Prop} {st : MacroState} (h : OwnLabels P st) (hQ : ∀ p, Q p → P p) :
    OwnLabels Q st := by
  unfold OwnLabels at h ⊢
  exact fun p hp => h p (hQ p hp)

end SymPlGH.Record.Direct
