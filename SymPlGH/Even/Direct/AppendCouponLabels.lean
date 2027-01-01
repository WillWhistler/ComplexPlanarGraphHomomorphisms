module

public import SymPlGH.Even.Direct.LabelCarry
public import SymPlGH.Even.Direct.OwnerCarry
public import SymPlGH.Even.Direct.LabelReplayFacts
public import SymPlGH.Even.Direct.RegionStepJoins

/-!
# The labels through the addition of coupons without old letters

See Section 14. A move that keeps the word program, the ribbons,
the strand starts and the record and adds coupons with unflagged ports, whose ports carry no old letter, joins no new
letters, starts no strand at an old letter, adds no strip and no owner: it carries the labels and the owner labels and
keeps the replay facts (`ReplayTable.addCoupons_carriesOwners`). Such a move need not keep the drawing well formed, so
it serves as the second half of a step whose first half leaves a ribbon with one port, such as the contraction of a
chain on a COPY node of one leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A move adding coupons without old letters carries the labels and the owner labels and keeps the replay facts**
(Section 14): the new state keeps the word program, the ribbons, the strand starts and the record of the state
and adds the nodes `N`, coupons with unflagged ports carrying no old letter. -/
theorem addCoupons_carriesOwners {st st' : MacroState} (N : List MacroVertex) (hp : st'.1.1 = st.1.1)
    (hr : st'.1.2.1 = st.1.2.1) (hn : st'.1.2.2 = st.1.2.2 ++ N) (hst : st'.strands = st.strands)
    (hw : st'.wiring = st.wiring) (coupons : ∀ v ∈ N, ∃ l, v.1 = .inl l) (unflagged : ∀ v ∈ N, ∀ q ∈ v.2, q.2 = false)
    (no_old : ∀ v ∈ N, ∀ q ∈ v.2, ∀ a ∈ macroWord st.1 q.1, a.1 ∉ T.oldLetters)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabels T listOne tsrc st st' ∧ LabelReplay T st' L) ∧ CarriesOwners T listOne tsrc st st' := by
  have word : ∀ e, macroWord st'.1 e = macroWord st.1 e := fun e => by
    unfold macroWord
    rw [hp, hr]
  have label : ∀ x, positionLabel st' x = positionLabel st x := fun x => by
    unfold positionLabel
    rw [hst, hw]
  have labels : ∀ q, portLabels st' q = portLabels st q := portLabels_congr hst hw
  have old : ∀ x, OldPlace T st' x ↔ OldPlace T st x := fun x => by
    unfold OldPlace
    rw [word]
  have positions : drawingPositions st'.1 = drawingPositions st.1 := by
    unfold drawingPositions
    rw [hr]
    exact List.flatMap_congr fun e _ => by rw [word e]
  have memS : ∀ v ∈ st'.1.2.2, v ∈ st.1.2.2 ∨ v ∈ N := fun v hv => by
    rw [hn] at hv
    exact List.mem_append.mp hv
  have inS : ∀ v ∈ st.1.2.2, v ∈ st'.1.2.2 := fun v hv => by rw [hn]; exact List.mem_append_left _ hv
  have pass : ∀ v a b, PassesAt T listOne tsrc st' v a b ↔ PassesAt T listOne tsrc st v a b := fun v a b =>
    passesAt_congr T listOne tsrc (fun q _ => word q.1) (fun recipe _ w _ => by rw [hp]) a b
  have starts : ∀ v, nodeStartsAt T listOne tsrc st' v = nodeStartsAt T listOne tsrc st v := fun v =>
    nodeStartsAt_congr T listOne tsrc (fun q _ => word q.1) (fun q _ => labels q) (fun recipe _ w _ => by rw [hp])
  have notStrip : ∀ v ∈ N, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v ≠ stripNode (T.strip sh) legIn yIn yOut legOut := fun v hv sh legIn yIn yOut legOut =>
    ne_stripNode_of_unflagged (unflagged v hv) _ _ _ _ _
  -- the origin of a letter without events is the letter itself
  have origin : ∀ x z, MoveOrigin [] x z → z = x := by
    intro x z hz
    rcases hz with ⟨-, rfl⟩ | ⟨ht, -⟩
    · rfl
    · exfalso
      cases ht with
      | single h =>
          obtain ⟨ev, hev, -⟩ := h
          exact absurd hev List.not_mem_nil
      | tail _ h =>
          obtain ⟨ev, hev, -⟩ := h
          exact absurd hev List.not_mem_nil
  have originSelf : ∀ x, MoveOrigin [] x x := fun x => Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  -- the passages of the state are passages of the new state
  have mapPasses : ∀ x y, Relation.EqvGen (Passes T listOne tsrc st) x y →
      Relation.EqvGen (Passes T listOne tsrc st') x y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        obtain ⟨ox, oy, v, hv, hpv⟩ := hxy
        exact Relation.EqvGen.rel _ _ ⟨(old x).mpr ox, (old y).mpr oy, v, inS v hv, (pass v x y).mpr hpv⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  -- the old starts of the new state are those of the state
  have oldStart : ∀ x ∈ oldStarts T listOne tsrc st', x ∈ oldStarts T listOne tsrc st := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := List.mem_filter.mp hx
    have ox : OldPlace T st' x := by simpa using hx₂
    rw [nodeStartPlaces_eq] at hx₁
    obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.mp hx₁
    rcases memS v hv with hvs | hvN
    · refine List.mem_filter.mpr ⟨?_, by simpa using (old x).mp ox⟩
      rw [nodeStartPlaces_eq]
      exact List.mem_flatMap.mpr ⟨v, hvs, by rw [← starts v]; exact hxv⟩
    · exact absurd ox (not_oldPlace_of_ports T listOne tsrc (fun q hq a ha => by
        rw [word] at ha
        exact no_old v hvN q hq a ha) hxv)
  have carries : CarriesLabels T listOne tsrc st st' := by
    refine CarriesLabels.of_moves (E := []) ⟨fun x hx ox _ => ?_, fun x _ y _ _ _ zx zy hx hy hz => ?_,
      ⟨some, fun x hx y hy => ?_, fun x _ x' _ y h₁ h₂ => ?_, fun x _ h => absurd h (by simp)⟩, fun hs => ?_⟩
    · exact ⟨x, originSelf x, by rw [← positions]; exact hx, (old x).mp ox, label x⟩
    · rw [origin x zx hx, origin y zy hy] at hz
      exact mapPasses x y hz
    · cases hy
      exact ⟨oldStart x hx, label x⟩
    · exact (Option.some.inj h₁).trans (Option.some.inj h₂).symm
    · intro v hv sh legIn yIn yOut legOut hvs
      rcases memS v hv with hvs' | hvN
      · rw [hst, hw]
        exact hs v hvs' sh legIn yIn yOut legOut hvs
      · exact absurd hvs (notStrip v hvN sh legIn yIn yOut legOut)
  have replay : LabelReplay T st' L := {
    replays := fun e he hold => by
      rw [hr] at he
      rw [word] at hold ⊢
      exact lr.replays e he hold
    lengths := fun e => by
      rw [hst, hw]
      exact lr.lengths e
    owners := fun u hu recipe hrec q hq a ha => by
      rw [word] at ha
      rcases memS u hu with hus | huN
      · exact lr.owners u hus recipe hrec q hq a ha
      · obtain ⟨l, hl⟩ := coupons u huN
        rw [hl] at hrec
        cases hrec
    strip_ys := fun v hv sh legIn yIn yOut legOut hvs => by
      rw [word, word]
      rcases memS v hv with hvs' | hvN
      · exact lr.strip_ys v hvs' sh legIn yIn yOut legOut hvs
      · exact absurd hvs (notStrip v hvN sh legIn yIn yOut legOut) }
  refine ⟨⟨carries, replay⟩, fun _ ho v hv recipe hrec => ?_⟩
  rcases memS v hv with hvs | hvN
  · have e : v.2.flatMap (portLabels st') = v.2.flatMap (portLabels st) :=
      List.flatMap_congr fun q _ => labels q
    rw [e, hp]
    exact ho v hvs recipe hrec
  · obtain ⟨l, hl⟩ := coupons v hvN
    rw [hl] at hrec
    cases hrec

end ReplayTable

end SymPlGH.Record.Direct
