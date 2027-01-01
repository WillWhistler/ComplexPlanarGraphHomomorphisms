module

public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabels
public import SymPlGH.Even.Direct.FreshReplay
public import SymPlGH.Even.Direct.BundleEvents

/-!
# The moves keep the labels of the ports

Lemma 14.23 (the events of the record move labelled letters) and Lemma 14.34.
An event writes only its output ribbons (`applyEvent_off_outputs`), so the replay keeps the labels of a ribbon that no
event of a move writes (`port_labels_kept`). A continuation of a whole word onto a fresh ribbon carries its labels
(`port_labels_continuation`), and a turn carries them read from the other end (`portLabelsTurn`). A move keeps the owner
labels when it keeps or retypes every owner (`ownerLabelsAfterMove`), and the label components when its labelled
letters come from letters of the state with their labels, the letters whose origins are joined are joined and the node
starts continue those of the state (`labelComponentsAfterMove`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **One event writes only its output ribbons.** -/
theorem applyEvent_off_outputs (L : ℕ → LabelledWord) (ev : WiringEvent) (e : ℕ)
    (he : ∀ iv ∈ ev.outputs, iv.1 ≠ e) : applyEvent L ev e = L e := by
  obtain ⟨k, ivs⟩ := ev
  have hw : ∀ iv ∈ ivs.drop (WiringEvent.inputCount k), e ≠ iv.1 := fun iv hiv h => he iv hiv h.symm
  unfold applyEvent
  by_cases h1 : k = WiringEvent.cut
  · subst h1
    simp only [↓reduceIte]
    match ivs, hw with
    | [_, b, c], hw =>
        have hb := hw b (by simp [WiringEvent.inputCount, WiringEvent.cut, WiringEvent.join])
        have hc := hw c (by simp [WiringEvent.inputCount, WiringEvent.cut, WiringEvent.join])
        dsimp only
        rw [writeInto_off _ _ _ e hc, writeInto_off _ _ _ e hb]
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | _ :: _ :: _ :: _ :: _, _ => rfl
  simp only [h1, ↓reduceIte]
  by_cases h2 : k = WiringEvent.join
  · subst h2
    simp only [↓reduceIte]
    match ivs, hw with
    | [_, _, c], hw =>
        have hc := hw c (by simp [WiringEvent.inputCount])
        dsimp only
        rw [writeInto_off _ _ _ e hc]
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | _ :: _ :: _ :: _ :: _, _ => rfl
  simp only [h2, ↓reduceIte]
  have hdrop : ivs.drop (WiringEvent.inputCount k) = ivs.drop 1 := by simp [WiringEvent.inputCount, h2]
  rw [hdrop] at hw
  by_cases h3 : k = WiringEvent.turn
  · simp only [h3, ↓reduceIte]
    match ivs, hw with
    | [_, b], hw =>
        dsimp only
        rw [writeInto_off _ _ _ e (hw b (by simp))]
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _ :: _, _ => rfl
  simp only [h3, ↓reduceIte]
  by_cases h4 : k = WiringEvent.subdivide
  · simp only [h4, ↓reduceIte]
    match ivs, hw with
    | _ :: outs, hw =>
        dsimp only
        exact writePieces_off' e _ _ outs fun o ho h => hw o (by simpa using ho) h.symm
    | [], _ => rfl
  simp only [h4, ↓reduceIte]
  by_cases h5 : k = WiringEvent.continuation
  · simp only [h5, ↓reduceIte]
    match ivs, hw with
    | [_, b], hw =>
        dsimp only
        rw [writeInto_off _ _ _ e (hw b (by simp))]
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _ :: _, _ => rfl
  simp only [h5, ↓reduceIte]

/-- **The replay writes only the output ribbons of its events.** -/
theorem replayRecord_off_outputs (e : ℕ) : ∀ (L : ℕ → LabelledWord) (E : List WiringEvent),
    (∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e) → replayRecord L E e = L e
  | _, [], _ => rfl
  | L, ev :: E, h => by
      show replayRecord (applyEvent L ev) E e = L e
      rw [replayRecord_off_outputs e _ E fun ev' hev' => h ev' (List.mem_cons_of_mem _ hev'),
        applyEvent_off_outputs L ev e (h ev List.mem_cons_self)]

/-- **A move keeps the labels of the ports of the ribbons that its events do not write.** -/
theorem port_labels_kept : PortLabelsKeptStmt := by
  intro s d' E q hE
  have h : replayRecord (startsLabelled s.strands) (s.wiring ++ E) q.1 =
      replayRecord (startsLabelled s.strands) s.wiring q.1 := by
    rw [replayRecord_append]
    exact replayRecord_off_outputs q.1 _ E hE
  show (if q.2 then dualLabels ((replayRecord (startsLabelled s.strands) (s.wiring ++ E) q.1).map
      fun t => (some t.2, !t.1.2, !t.1.2)) else (replayRecord (startsLabelled s.strands) (s.wiring ++ E) q.1).map
      fun t => (some t.2, !t.1.2, !t.1.2)) = portLabels s q
  rw [h]
  rfl

/-- The labelled word of a ribbon after a whole-word continuation or turn onto a fresh ribbon. -/
theorem replay_wholeWord (L : ℕ → LabelledWord) (k : ℕ) (e e' : ℕ) (E₂ : List WiringEvent)
    (hk : k = WiringEvent.continuation ∨ k = WiringEvent.turn) (hfresh : (L e').length = 0)
    (hE₂ : ∀ ev ∈ E₂, ∀ iv ∈ ev.outputs, iv.1 ≠ e') :
    replayRecord L ((k, [(e, 0, (L e).length), (e', 0, (L e).length)]) :: E₂) e' =
      if k = WiringEvent.turn then (L e).reverse.map dualLabelled else L e := by
  show replayRecord (applyEvent L (k, [(e, 0, (L e).length), (e', 0, (L e).length)])) E₂ e' = _
  rw [replayRecord_off_outputs e' _ E₂ hE₂]
  have h0 : L e' = [] := List.eq_nil_of_length_eq_zero hfresh
  rcases hk with rfl | rfl
  · rw [applyEvent_continuation, writeInto_fresh _ _ _ _ h0, sliceOf_whole _ _ _ le_rfl]
    simp [WiringEvent.continuation, WiringEvent.turn]
  · rw [applyEvent_turn, writeInto_fresh _ _ _ _ h0, sliceOf_whole _ _ _ le_rfl]
    simp

/-- **A continuation of a whole word onto a fresh ribbon carries its labels.** -/
theorem port_labels_continuation : PortLabelsContinuationStmt := by
  intro s d' E₁ E₂ e e' b hfresh hE₂
  set L := replayRecord (startsLabelled s.strands) (s.wiring ++ E₁) with hL
  have h : replayRecord (startsLabelled s.strands) (s.wiring ++ (E₁ ++ (WiringEvent.continuation,
      [(e, 0, (L e).length), (e', 0, (L e).length)]) :: E₂)) e' = L e := by
    rw [← List.append_assoc, replayRecord_append, ← hL,
      replay_wholeWord L _ e e' E₂ (Or.inl rfl) hfresh hE₂]
    simp [WiringEvent.continuation, WiringEvent.turn]
  show (if b then dualLabels ((replayRecord (startsLabelled s.strands) (s.wiring ++ (E₁ ++
      (WiringEvent.continuation, [(e, 0, (L e).length), (e', 0, (L e).length)]) :: E₂)) e').map
      fun t => (some t.2, !t.1.2, !t.1.2)) else (replayRecord (startsLabelled s.strands) (s.wiring ++ (E₁ ++
      (WiringEvent.continuation, [(e, 0, (L e).length), (e', 0, (L e).length)]) :: E₂)) e').map
      fun t => (some t.2, !t.1.2, !t.1.2)) =
    (if b then dualLabels ((L e).map fun t => (some t.2, !t.1.2, !t.1.2))
      else (L e).map fun t => (some t.2, !t.1.2, !t.1.2))
  rw [h]

/-- **The typing by labels reads the words of the recipe only.** -/
theorem Expr.labelTypedOcc_congr {ws ws' : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} :
    ∀ (r : SymPlGH.Record.Direct.Expr) (lab : List Bool → List LabelSeg),
      (∀ w ∈ r.addresses, ws.word w = ws'.word w) →
      (r.LabelTypedOcc lab ws listOne tsrc ↔ r.LabelTypedOcc lab ws' listOne tsrc)
  | .coupon l s t, _, h => by
      simp only [Expr.LabelTypedOcc, h s (by simp [Expr.addresses]), h t (by simp [Expr.addresses])]
  | .identity w, _, h => by simp only [Expr.LabelTypedOcc, h w (by simp [Expr.addresses])]
  | .cup w, _, h => by simp only [Expr.LabelTypedOcc, h w (by simp [Expr.addresses])]
  | .cap w, _, h => by simp only [Expr.LabelTypedOcc, h w (by simp [Expr.addresses])]
  | .comp f g, _, h => by
      simp only [Expr.LabelTypedOcc]
      rw [Expr.labelTypedOcc_congr f _ fun w hw => h w (List.mem_append_left _ hw),
        Expr.labelTypedOcc_congr g _ fun w hw => h w (List.mem_append_right _ hw)]
  | .tensor f g, _, h => by
      simp only [Expr.LabelTypedOcc]
      rw [Expr.labelTypedOcc_congr f _ fun w hw => h w (List.mem_append_left _ hw),
        Expr.labelTypedOcc_congr g _ fun w hw => h w (List.mem_append_right _ hw)]

section Owners

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The labels of the ports read only the starts and the record.** -/
theorem portLabels_congr {p p' : MacroState} (hs : p'.strands = p.strands) (hw : p'.wiring = p.wiring)
    (q : ℕ × Bool) : portLabels p' q = portLabels p q := by
  unfold portLabels
  rw [hs, hw]

end Owners

section Components

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The labelled old letters of a new state with new labels** (Theorem 14.10 and Lemma 14.34: a wire born by a move
starts new strands): each carries one of the new labels `N`, or comes from an old letter of the state with its label. -/
def OriginsInDrawingNew (s s' : MacroState) (E : List WiringEvent) (N : List StrandStart) : Prop :=
  ∀ x ∈ drawingPositions s'.1, OldPlace T s' x → positionLabel s' x ≠ none →
    (∃ l ∈ N, positionLabel s' x = some l) ∨
      ∃ z, MoveOrigin E x z ∧ z ∈ drawingPositions s.1 ∧ OldPlace T s z ∧ positionLabel s' x = positionLabel s z

/-- **The old letters with one new label are joined.** -/
def NewLabelJoins (s' : MacroState) (N : List StrandStart) : Prop :=
  ∀ x ∈ drawingPositions s'.1, ∀ y ∈ drawingPositions s'.1, OldPlace T s' x → OldPlace T s' y → ∀ l ∈ N,
    positionLabel s' x = some l → positionLabel s' y = some l → Relation.EqvGen (Passes T listOne tsrc s') x y

open Classical in
/-- **A move with new labels keeps the label components** (Section 14): two old letters of the new drawing with one
label are joined, by the joins of the new labels when the label is new, and otherwise through their origins, which carry
that label and are joined in the state; two node starts with one label continue node starts with one label, which are
equal, or one of them carries a label of no other node start. -/
theorem labelComponentsAfterNew {s s' : MacroState} {E : List WiringEvent} {N : List StrandStart}
    (hlc : LabelComponents T listOne tsrc s) (horig : OriginsInDrawingNew T s s' E N)
    (hnew : NewLabelJoins T listOne tsrc s' N) (hjoin : OriginJoins T listOne tsrc s s' E)
    (hstarts : NewNodeStarts T listOne tsrc s s') : LabelComponents T listOne tsrc s' := by
  refine ⟨fun x hx y hy hox hoy l hlx hly => ?_, fun x hx y hy hox hoy hxy => ?_⟩
  · by_cases hl : l ∈ N
    · exact hnew x hx y hy hox hoy l hl hlx hly
    · have origin : ∀ z ∈ drawingPositions s'.1, OldPlace T s' z → positionLabel s' z = some l →
          ∃ z₀, MoveOrigin E z z₀ ∧ z₀ ∈ drawingPositions s.1 ∧ OldPlace T s z₀ ∧
            positionLabel s z₀ = some l := by
        intro z hz hoz hlz
        rcases horig z hz hoz (by rw [hlz]; exact Option.some_ne_none l) with
          ⟨l', hl', hzl'⟩ | ⟨z₀, hm, hz₀, hoz₀, hlab⟩
        · rw [hlz, Option.some.injEq] at hzl'
          exact absurd (hzl' ▸ hl') hl
        · exact ⟨z₀, hm, hz₀, hoz₀, hlab.symm.trans hlz⟩
      obtain ⟨zx, hmx, hzx, hozx, hlabx⟩ := origin x hx hox hlx
      obtain ⟨zy, hmy, hzy, hozy, hlaby⟩ := origin y hy hoy hly
      exact hjoin x hx y hy hox hoy zx zy hmx hmy (hlc.1 zx hzx zy hzy hozx hozy l hlabx hlaby)
  · obtain ⟨f, hf1, hf2, hf3⟩ := hstarts
    have hxs : x ∈ oldStarts T listOne tsrc s' := List.mem_filter.mpr ⟨hx, decide_eq_true hox⟩
    have hys : y ∈ oldStarts T listOne tsrc s' := List.mem_filter.mpr ⟨hy, decide_eq_true hoy⟩
    by_contra hne
    cases hfx : f x with
    | none => exact hf3 x hxs hfx y hys (fun h => hne h.symm) hxy.symm
    | some x₀ =>
        cases hfy : f y with
        | none => exact hf3 y hys hfy x hxs hne hxy
        | some y₀ =>
            obtain ⟨hx₀, hlx₀⟩ := hf1 x hxs x₀ hfx
            obtain ⟨hy₀, hly₀⟩ := hf1 y hys y₀ hfy
            have hx₀' := List.mem_filter.mp hx₀
            have hy₀' := List.mem_filter.mp hy₀
            obtain rfl : x₀ = y₀ := hlc.2 x₀ hx₀'.1 y₀ hy₀'.1 (of_decide_eq_true hx₀'.2) (of_decide_eq_true hy₀'.2)
              (hlx₀.symm.trans (hxy.trans hly₀))
            exact hne (hf2 x hxs y hys x₀ hfx hfy)

/-- **A move keeps the label components** (Section 14): the case without new labels. -/
theorem labelComponentsAfterMove : LabelComponentsAfterMoveStmt T listOne tsrc :=
  fun _ _ _ hlc horig hjoin hstarts => labelComponentsAfterNew T listOne tsrc (N := []) hlc
    (fun x hx hox hl => Or.inr (horig x hx hox hl)) (fun _ _ _ _ _ _ _ hl => absurd hl List.not_mem_nil) hjoin hstarts

end Components

end SymPlGH.Record.Direct
