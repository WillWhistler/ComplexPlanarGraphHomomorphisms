module

public import SymPlGH.Even.Direct.BundleEvents
public import SymPlGH.Even.Direct.JunctionOwnerLabels

/-!
# The labels the events of a bundle carry

Lemma 14.23 (an event writes the labelled letters of its inputs on its outputs;
a join concatenates, a turn reverses and dualizes, a continuation copies; the grouping junctions).

The events of a bundled wire turn the crossings read as duals and join the pieces in the order of the crossings, so the
wire receives the labelled letters of the crossings read at their ports (`replay_bundleEvents_labels`). Read as labelled
segments (`labelsAt`, the labelled segments of a port of a replay, which `portLabels` reads at the replay of a state),
these are the labelled segments of the crossings (`labelsAt_bundleEvents`), and the crossings read from the other side
carry their duals (`flatMap_labelsAt_flip`). The replay of a corner pass writes the labelled letters of the crossings on
the wire and its continuation and those of every old ribbon of a passed leaf on its renamed copy
(`replay_passEvents_labels`), so the two junctions of a corner pass carry the segments their typing asks for
(`labelsAt_passEvents`, `passEvents_junctionLabels`): the bundling junction reads the crossings and sends the
continuation of the wire, the unbundling junction reads the wire and sends the continuations of the crossed ribbons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-! ## The labelled letters of the crossings -/

/-- The labelled letters of a crossing read at its port: those of its ribbon, or their dual. -/
def crossLabelled (L : ℕ → LabelledWord) (p : ℕ × Bool) : LabelledWord :=
  if p.2 then (L p.1).reverse.map dualLabelled else L p.1

/-- The crossing labels of a port have one entry per letter of its ribbon. -/
theorem length_crossLabelled (L : ℕ → LabelledWord) (p : ℕ × Bool) :
    (crossLabelled L p).length = (L p.1).length := by
  unfold crossLabelled
  split_ifs <;> simp

/-- The replay of the turn of one crossed ribbon: the piece holds the labelled letters read at its port, and only the
auxiliary ribbon `tmp (2i)` changes. -/
theorem replay_turnPart_labels (len tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) (L : ℕ → LabelledWord)
    (lenp : (L p.1).length = len p.1) (fresh : L (tmp (2 * i)) = []) :
    replayRecord L (turnPart len tmp i p) (crossPiece tmp i p) = crossLabelled L p ∧
      ∀ x, x ≠ tmp (2 * i) → replayRecord L (turnPart len tmp i p) x = L x := by
  unfold turnPart crossPiece crossLabelled
  by_cases hp : p.2
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show replayRecord L [(WiringEvent.turn, [(p.1, 0, len p.1), (tmp (2 * i), 0, len p.1)])] =
        applyEvent L (WiringEvent.turn, [(p.1, 0, len p.1), (tmp (2 * i), 0, len p.1)]) from rfl, applyEvent_turn]
    refine ⟨?_, fun x hx => writeInto_other _ _ _ x hx⟩
    rw [writeInto_fresh _ _ _ _ fresh, sliceOf_whole _ _ _ (le_of_eq lenp)]
  · have hp' : p.2 = false := by simpa using hp
    simp only [hp', Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, fun _ _ => rfl⟩

/-- **The replay of the join chain with its labels** (Section 14): from the `i`-th crossed ribbon
on, with the accumulator
`acc` holding `c` letters, the bundled wire receives the labelled letters of the accumulator followed by those of the
crossings read at their ports, and no ribbon other than the auxiliary ribbons from `tmp (2i)` on and the wire
changes. -/
theorem replay_crossSteps_labels (len tmp : ℕ → ℕ) (B : ℕ) (inj : Function.Injective tmp) :
    ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ) (L : ℕ → LabelledWord), (L acc).length = c →
      (∀ p ∈ ξ, (L p.1).length = len p.1) →
      (∀ j, 2 * i ≤ j → L (tmp j) = []) → L B = [] →
      (∀ j, 2 * i ≤ j → tmp j ≠ acc ∧ tmp j ≠ B ∧ ∀ p ∈ ξ, tmp j ≠ p.1) → B ≠ acc → (∀ p ∈ ξ, B ≠ p.1) →
      replayRecord L (crossSteps len tmp B i acc c ξ) B = L acc ++ ξ.flatMap (crossLabelled L) ∧
      ∀ x, x ≠ B → (∀ j, 2 * i ≤ j → x ≠ tmp j) → replayRecord L (crossSteps len tmp B i acc c ξ) x = L x := by
  intro ξ
  induction ξ with
  | nil =>
      intro i acc c L hacc _ _ hB _ Bacc _
      simp only [crossSteps, replayRecord, List.foldl_cons, List.foldl_nil, applyEvent_continuation,
        List.flatMap_nil, List.append_nil]
      refine ⟨?_, fun x hx _ => writeInto_other _ _ _ x hx⟩
      rw [writeInto_fresh _ _ _ _ hB, sliceOf_whole _ _ _ (le_of_eq hacc)]
  | cons p ξ ih =>
      intro i acc c L hacc lens freshT hB tmpNe Bacc Bξ
      have lenp : (L p.1).length = len p.1 := lens p List.mem_cons_self
      obtain ⟨tp, t₁⟩ := replay_turnPart_labels len tmp i p L lenp (freshT (2 * i) le_rfl)
      set L₁ := replayRecord L (turnPart len tmp i p) with hL₁
      have plen : (L₁ (crossPiece tmp i p)).length = len p.1 := by rw [tp, length_crossLabelled, lenp]
      have ne₁ : tmp (2 * i + 1) ≠ tmp (2 * i) := fun h => by have := inj h; omega
      set L₂ := applyEvent L₁ (WiringEvent.join, [(acc, 0, c), (crossPiece tmp i p, 0, len p.1),
        (tmp (2 * i + 1), 0, c + len p.1)]) with hL₂
      have accL₁ : L₁ acc = L acc := t₁ acc (Ne.symm (tmpNe (2 * i) le_rfl).1)
      have j₁ : L₂ (tmp (2 * i + 1)) = L acc ++ crossLabelled L p := by
        rw [hL₂, applyEvent_join, writeInto_fresh _ _ _ _ (by rw [t₁ _ ne₁]; exact freshT _ (by omega)),
          sliceOf_whole _ _ _ (by rw [accL₁, hacc]), sliceOf_whole _ _ _ (le_of_eq plen), accL₁, tp]
      have j₂ : ∀ x, x ≠ tmp (2 * i + 1) → L₂ x = L₁ x := fun x hx => by
        rw [hL₂, applyEvent_join]; exact writeInto_other _ _ _ x hx
      have frame₂ : ∀ x, x ≠ tmp (2 * i) → x ≠ tmp (2 * i + 1) → L₂ x = L x := fun x h₁ h₂ => by
        rw [j₂ x h₂, t₁ x h₁]
      have keep : ∀ q ∈ ξ, L₂ q.1 = L q.1 := fun q hq =>
        frame₂ q.1 (fun h => (tmpNe (2 * i) le_rfl).2.2 q (List.mem_cons_of_mem _ hq) h.symm)
          (fun h => (tmpNe (2 * i + 1) (by omega)).2.2 q (List.mem_cons_of_mem _ hq) h.symm)
      have rest := ih (i+1) (tmp (2 * i + 1)) (c + len p.1) L₂
        (by rw [j₁, List.length_append, hacc, length_crossLabelled, lenp])
        (fun q hq => by rw [keep q hq]; exact lens q (List.mem_cons_of_mem _ hq))
        (fun j hj => by
          rw [frame₂ _ (fun h => by have := inj h; omega) (fun h => by have := inj h; omega)]
          exact freshT j (by omega))
        (by
          rw [frame₂ B (fun h => (tmpNe (2 * i) le_rfl).2.1 h.symm)
            (fun h => (tmpNe (2 * i + 1) (by omega)).2.1 h.symm)]
          exact hB)
        (fun j hj => ⟨fun h => by have := inj h; omega, (tmpNe j (by omega)).2.1,
          fun q hq => (tmpNe j (by omega)).2.2 q (List.mem_cons_of_mem _ hq)⟩)
        (fun h => (tmpNe (2 * i + 1) (by omega)).2.1 h.symm) (fun q hq => Bξ q (List.mem_cons_of_mem _ hq))
      have split : crossSteps len tmp B i acc c (p :: ξ) = turnPart len tmp i p ++
          [(WiringEvent.join, [(acc, 0, c), (crossPiece tmp i p, 0, len p.1), (tmp (2 * i + 1), 0, c + len p.1)])] ++
          crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ := rfl
      have rr : replayRecord L (crossSteps len tmp B i acc c (p :: ξ)) =
          replayRecord L₂ (crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len p.1) ξ) := by
        rw [split, replayRecord_append, replayRecord_append, ← hL₁]
        rfl
      have hξ : ξ.flatMap (crossLabelled L₂) = ξ.flatMap (crossLabelled L) :=
        List.flatMap_congr fun q hq => by unfold crossLabelled; rw [keep q hq]
      rw [rr]
      refine ⟨?_, fun x hx hj => ?_⟩
      · rw [rest.1, j₁, hξ, List.flatMap_cons, List.append_assoc]
      · rw [rest.2 x hx (fun j hj' => hj j (by omega)), frame₂ x (hj _ le_rfl) (hj _ (by omega))]

/-- **The replay of the events of a bundled wire with their labels** (Section 14): the wire receives
the labelled letters of
the crossings read at their ports, and no ribbon other than the auxiliary ribbons and the wire changes. -/
theorem replay_bundleEvents_labels (len tmp : ℕ → ℕ) (B : ℕ) (inj : Function.Injective tmp)
    (ξ : List (ℕ × Bool)) (L : ℕ → LabelledWord) (lens : ∀ p ∈ ξ, (L p.1).length = len p.1)
    (freshT : ∀ j, L (tmp j) = []) (hB : L B = []) (tmpNe : ∀ j, tmp j ≠ B ∧ ∀ p ∈ ξ, tmp j ≠ p.1)
    (Bξ : ∀ p ∈ ξ, B ≠ p.1) :
    replayRecord L (bundleEvents len tmp B ξ) B = ξ.flatMap (crossLabelled L) ∧
      ∀ x, x ≠ B → (∀ j, x ≠ tmp j) → replayRecord L (bundleEvents len tmp B ξ) x = L x := by
  rcases ξ with _ | ⟨p, rest⟩
  · simp [bundleEvents, replayRecord, hB]
  have lenp := lens p List.mem_cons_self
  obtain ⟨tp, t₁⟩ := replay_turnPart_labels len tmp 0 p L lenp (freshT 0)
  set L₁ := replayRecord L (turnPart len tmp 0 p) with hL₁
  have accNe : ∀ j, 2 * 1 ≤ j → tmp j ≠ crossPiece tmp 0 p := fun j hj h => by
    unfold crossPiece at h
    split_ifs at h
    · exact (tmpNe j).2 p List.mem_cons_self h
    · have := inj h; omega
  have keep : ∀ q ∈ rest, L₁ q.1 = L q.1 := fun q hq =>
    t₁ q.1 (fun h => (tmpNe 0).2 q (List.mem_cons_of_mem _ hq) h.symm)
  have rest' := replay_crossSteps_labels len tmp B inj rest 1 (crossPiece tmp 0 p) (len p.1) L₁
    (by rw [tp, length_crossLabelled, lenp])
    (fun q hq => by rw [keep q hq]; exact lens q (List.mem_cons_of_mem _ hq))
    (fun j hj => by rw [t₁ _ (fun h => by have := inj h; omega)]; exact freshT j)
    (by rw [t₁ B (fun h => (tmpNe 0).1 h.symm)]; exact hB)
    (fun j hj => ⟨accNe j hj, (tmpNe j).1, fun q hq => (tmpNe j).2 q (List.mem_cons_of_mem _ hq)⟩)
    (fun h => by
      unfold crossPiece at h
      split_ifs at h
      · exact Bξ p List.mem_cons_self h
      · exact (tmpNe 0).1 h.symm)
    (fun q hq => Bξ q (List.mem_cons_of_mem _ hq))
  have rr : replayRecord L (bundleEvents len tmp B (p :: rest)) =
      replayRecord L₁ (crossSteps len tmp B 1 (crossPiece tmp 0 p) (len p.1) rest) := by
    simp only [bundleEvents, replayRecord_append, hL₁]
  have hξ : rest.flatMap (crossLabelled L₁) = rest.flatMap (crossLabelled L) :=
    List.flatMap_congr fun q hq => by unfold crossLabelled; rw [keep q hq]
  rw [rr]
  refine ⟨?_, fun x hx hj => ?_⟩
  · rw [rest'.1, tp, hξ, List.flatMap_cons]
  · rw [rest'.2 x hx (fun j _ => hj j), t₁ x (hj _)]

/-! ## The labelled segments of a replay -/

/-- The labelled segment of a replayed letter read at the `false` end of its ribbon. -/
def segOfLabelled (t : Letter × (ℕ × ℕ)) : LabelSeg := (some t.2, !t.1.2, !t.1.2)

/-- **The labelled segments of a port of a replay**: the segments of the letters of its ribbon read from the node, the
dual at the `true` end (`portLabels` of a state is this at its replay). -/
def labelsAt (L : ℕ → LabelledWord) (q : ℕ × Bool) : List LabelSeg :=
  if q.2 then dualLabels ((L q.1).map segOfLabelled) else (L q.1).map segOfLabelled

/-- The port labels are the labels of the replay record. -/
theorem portLabels_eq_labelsAt (p : MacroState) (q : ℕ × Bool) :
    portLabels p q = labelsAt (replayRecord (startsLabelled p.strands) p.wiring) q := rfl

/-- The labels at a port have one entry per letter of its ribbon. -/
theorem length_labelsAt (L : ℕ → LabelledWord) (q : ℕ × Bool) : (labelsAt L q).length = (L q.1).length := by
  unfold labelsAt
  split_ifs <;> simp [length_dualLabels]

/-- A port read from its other end carries the dual labelled segments. -/
theorem labelsAt_flip (L : ℕ → LabelledWord) (e : ℕ) (b : Bool) :
    labelsAt L (e, !b) = dualLabels (labelsAt L (e, b)) := by
  cases b <;> simp [labelsAt, dualLabels_dualLabels]

/-- The labelled letters of a crossing read at its port carry the labelled segments of the port. -/
theorem map_segOfLabelled_crossLabelled (L : ℕ → LabelledWord) (p : ℕ × Bool) :
    (crossLabelled L p).map segOfLabelled = labelsAt L p := by
  unfold crossLabelled labelsAt
  split_ifs
  · simp [dualLabels, segOfLabelled, dualLabelled, LabelSeg.dual, List.map_reverse, Function.comp_def]
  · rfl

/-- **The crossings read from the other side carry the dual labelled segments**, in the reverse order. -/
theorem flatMap_labelsAt_flip (L : ℕ → LabelledWord) :
    ∀ ξ : List (ℕ × Bool), (ξ.reverse.map fun q => (q.1, !q.2)).flatMap (labelsAt L) =
      dualLabels (ξ.flatMap (labelsAt L))
  | [] => rfl
  | p :: ξ => by
      rw [List.reverse_cons, List.map_append, List.flatMap_append, flatMap_labelsAt_flip L ξ, List.flatMap_cons,
        dualLabels_append]
      simp [labelsAt_flip]

/-! ## Ribbons that no event writes -/

/-- **A ribbon of the empty word that no event writes carries no labelled segment.** -/
theorem labelsAt_nil (L : ℕ → LabelledWord) {y : ℕ} (h : L y = []) (b : Bool) : labelsAt L (y, b) = [] := by
  cases b <;> simp [labelsAt, h, dualLabels]

/-! ## The junctions of a corner pass -/

/-- **The replay of a corner pass with its labels** (Section 14): the bundled wire and its continuation
receive the labelled letters of the crossings of the passed path read at their ports, every renamed old ribbon of a
passed leaf the labelled letters of its original, and every other ribbon but the auxiliary ones keeps its labelled
letters. -/
theorem replay_passEvents_labels (len tmp σ : ℕ → ℕ) (inj : Function.Injective tmp) (fs : List FringeLeaf) (B B' : ℕ)
    (L : ℕ → LabelledWord) (lens : ∀ e ∈ fs.flatMap leafOld, (L e).length = len e)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = []) (BB' : B ≠ B')
    (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ (∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e))
    (outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e') :
    replayRecord L (passEvents len tmp σ fs B B') B = (pathCrossings fs).flatMap (crossLabelled L) ∧
      replayRecord L (passEvents len tmp σ fs B B') B' = (pathCrossings fs).flatMap (crossLabelled L) ∧
      (∀ e ∈ fs.flatMap leafOld, replayRecord L (passEvents len tmp σ fs B B') (σ e) = L e) ∧
      ∀ x, x ≠ B → x ≠ B' → x ∉ (fs.flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
        replayRecord L (passEvents len tmp σ fs B B') x = L x := by
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  obtain ⟨bw, bo⟩ := replay_bundleEvents_labels len tmp B inj (pathCrossings fs) L
    (fun p hp => lens p.1 (crossMem p hp)) freshT freshB
    (fun j => ⟨(tmpNe j).1, fun p hp => ((tmpNe j).2.2 p.1 (crossMem p hp)).1⟩)
    (fun p hp => (outNe p.1 (crossMem p hp)).1)
  set L₁ := replayRecord L (bundleEvents len tmp B (pathCrossings fs)) with hL₁
  have lenB : (L₁ B).length ≤ crossLength len (pathCrossings fs) := by
    rw [bw, List.length_flatMap]
    unfold crossLength
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun p hp => ?_))
    rw [length_crossLabelled, lens p.1 (crossMem p hp)]
  obtain ⟨cw, co⟩ := replay_contEvents B (crossLength len (pathCrossings fs)) [B'] L₁ lenB (by simpa using BB')
    (List.nodup_singleton _) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      rw [bo _ (Ne.symm BB') (fun j h => (tmpNe j).2.1 h.symm)]; exact freshB')
  set L₂ := replayRecord L₁ (contEvents B (crossLength len (pathCrossings fs)) [B']) with hL₂
  have keepOld : ∀ e ∈ fs.flatMap leafOld, L₂ e = L e := fun e he => by
    rw [co e (by simpa using (outNe e he).2.1.symm), bo e (outNe e he).1.symm
      (fun j h => ((tmpNe j).2.2 e he).1 h.symm)]
  obtain ⟨σw, σo⟩ := replay_copyEvents len σ (fs.flatMap leafOld) L₂
    (fun e he => by rw [keepOld e he, lens e he]) ndσ
    (fun a ha b hb => (outNe a ha).2.2.2.2 b hb)
    (fun e he => by
      rw [co (σ e) (by simpa using (outNe e he).2.2.2.1.symm), bo (σ e) (outNe e he).2.2.1.symm
        (fun j h => ((tmpNe j).2.2 e he).2 h.symm)]
      exact freshσ e he)
  have rr : replayRecord L (passEvents len tmp σ fs B B') =
      replayRecord L₂ ((fs.flatMap leafOld).map fun e =>
        (WiringEvent.continuation, [(e, 0, len e), (σ e, 0, len e)])) := by
    simp only [passEvents, replayRecord_append, hL₁, hL₂]
  have atB : replayRecord L (passEvents len tmp σ fs B B') B = (pathCrossings fs).flatMap (crossLabelled L) := by
    rw [rr, σo B (fun h => by obtain ⟨e, he, h'⟩ := List.mem_map.mp h; exact (outNe e he).2.2.1 h'.symm),
      co B (by simpa using BB'), bw]
  have atB' : replayRecord L (passEvents len tmp σ fs B B') B' = (pathCrossings fs).flatMap (crossLabelled L) := by
    rw [rr, σo B' (fun h => by obtain ⟨e, he, h'⟩ := List.mem_map.mp h; exact (outNe e he).2.2.2.1 h'.symm),
      cw B' List.mem_cons_self, bw]
  refine ⟨atB, atB', fun e he => ?_, fun x hx hx' hσ hj => ?_⟩
  · rw [rr, σw e he, keepOld e he]
  · rw [rr, σo x hσ, co x (by simpa using hx'), bo x hx hj]

/-- **The labels of a corner pass** (Section 14): the bundled wire and its continuation carry the labelled
segments of the crossings of the passed path, every renamed old ribbon of a passed leaf those of its original, and every
other ribbon but the auxiliary ones keeps its segments. -/
theorem labelsAt_passEvents (len tmp σ : ℕ → ℕ) (inj : Function.Injective tmp) (fs : List FringeLeaf) (B B' : ℕ)
    (L : ℕ → LabelledWord) (lens : ∀ e ∈ fs.flatMap leafOld, (L e).length = len e)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = []) (BB' : B ≠ B')
    (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ (∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e))
    (outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e') :
    labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (B, false) =
        (pathCrossings fs).flatMap (labelsAt L) ∧
      labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (B', false) =
        (pathCrossings fs).flatMap (labelsAt L) ∧
      (∀ e ∈ fs.flatMap leafOld, ∀ b, labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (σ e, b) =
        labelsAt L (e, b)) ∧
      ∀ x, x ≠ B → x ≠ B' → x ∉ (fs.flatMap leafOld).map σ → (∀ j, x ≠ tmp j) → ∀ b,
        labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (x, b) = labelsAt L (x, b) := by
  obtain ⟨atB, atB', atσ, atx⟩ := replay_passEvents_labels len tmp σ inj fs B B' L lens freshT freshB freshB' freshσ
    BB' ndσ tmpNe outNe
  have toLabels : ∀ y, replayRecord L (passEvents len tmp σ fs B B') y = (pathCrossings fs).flatMap (crossLabelled L) →
      labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (y, false) = (pathCrossings fs).flatMap (labelsAt L) :=
    fun y hy => by
      show (replayRecord L (passEvents len tmp σ fs B B') y).map segOfLabelled = _
      rw [hy, List.map_flatMap]
      exact List.flatMap_congr fun p _ => map_segOfLabelled_crossLabelled L p
  refine ⟨toLabels B atB, toLabels B' atB', fun e he b => ?_, fun x hx hx' hσ hj b => ?_⟩
  · unfold labelsAt
    simp only [atσ e he]
  · unfold labelsAt
    simp only [atx x hx hx' hσ hj]

/-- **The junctions of a corner pass carry the segments their typing asks for** (Lemmas 14.23 and 14.34): the crossings
read by the bundling junction carry the duals of the segments of the wire it sends, and the wire read by the unbundling
junction carries the segments of the renamed crossings it sends. -/
theorem passEvents_junctionLabels (len tmp σ : ℕ → ℕ) (inj : Function.Injective tmp) (fs : List FringeLeaf)
    (B B' : ℕ) (L : ℕ → LabelledWord) (lens : ∀ e ∈ fs.flatMap leafOld, (L e).length = len e)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = []) (BB' : B ≠ B')
    (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ (∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e))
    (outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e') :
    ((pathCrossings fs).reverse.map fun q => (q.1, !q.2)).flatMap
        (labelsAt (replayRecord L (passEvents len tmp σ fs B B'))) =
      dualLabels (labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (B', false)) ∧
    labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (B, false) =
      ((pathCrossings fs).map fun q => (σ q.1, q.2)).flatMap
        (labelsAt (replayRecord L (passEvents len tmp σ fs B B'))) := by
  obtain ⟨hB, hB', hσ, hx⟩ := labelsAt_passEvents len tmp σ inj fs B B' L lens freshT freshB freshB' freshσ BB'
    ndσ tmpNe outNe
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have keep : ∀ p ∈ pathCrossings fs, ∀ b,
      labelsAt (replayRecord L (passEvents len tmp σ fs B B')) (p.1, b) = labelsAt L (p.1, b) := fun p hp b =>
    hx p.1 (outNe p.1 (crossMem p hp)).1.symm (outNe p.1 (crossMem p hp)).2.1.symm
      (fun h => by
        obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        exact (outNe e he).2.2.2.2 p.1 (crossMem p hp) h')
      (fun j h => ((tmpNe j).2.2 p.1 (crossMem p hp)).1 h.symm) b
  refine ⟨?_, ?_⟩
  · rw [hB', ← flatMap_labelsAt_flip L]
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact keep p (List.mem_reverse.mp hp) _
  · rw [hB, List.flatMap_map]
    exact List.flatMap_congr fun p hp => (hσ p.1 (crossMem p hp) p.2).symm

end SymPlGH.Record.Direct
