module

public import SymPlGH.Even.Direct.SlideJunction
public import SymPlGH.Even.Direct.Bigon.BigonSetup
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsMoves
public import SymPlGH.Even.Direct.JunctionReplayLabels

/-!
# The junctions written with a strip are typed by the labels of their ports

Lemmas 14.7, 14.9, 14.23 and 14.34 (an
owner recipe has empty source and target equal to the concatenation of its ordered port words).

The grouping junction after a strip (`Macro.junctionAfter`) sends the fresh ribbon `yo`, onto which the slide continues
the wire `y`, and reads `y` from its other end: `yo` carries the labelled segments of `y` and the crossing their duals,
so the new owners of the step are typed by the labels of their ports (`junctionAfter_ownerLabels`; in general a junction
of one crossing is typed when the ribbon it sends replays the word of the one it reads, `bundleOne_ownerLabels`). The
two junctions of a corner pass read and send the crossings of the passed path and the wires on which the pass bundles
them, which carry the segments of the crossings (`passJunctions_ownerLabels`). The junctions of a strip on the empty
word (`ReplayTable.insertStrip`) have their ports on wires that carry no labelled segment
(`ReplayTable.insertStrip_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- A port of a ribbon whose replay is empty carries no labelled segment. -/
theorem portLabels_of_replay_nil {p : MacroState} {e : ℕ}
    (h : replayRecord (startsLabelled p.strands) p.wiring e = []) (b : Bool) : portLabels p (e, b) = [] := by
  rw [portLabels_eq_labelsAt]
  exact labelsAt_nil _ h b

/-- A typing by labels of the addresses types the recipe at its occurrences (`ownerTyped_of_addr`). -/
theorem ownerTyped_of_exists {ws : WordProgram} {recipe : SymPlGH.Record.Direct.Expr} {P : List LabelSeg}
    (h : ∃ lab : ℕ → List LabelSeg, recipe.LabelTyped lab ws listOne tsrc ∧ recipe.lblSrc lab = [] ∧
      recipe.lblTgt lab = P) : OwnerTyped ws listOne tsrc recipe P := by
  obtain ⟨lab, ht, hs, hg⟩ := h
  exact ownerTyped_of_addr ht hs hg

/-- **A junction of one crossing is typed by the labels of its ports** (Lemmas 14.23 and 14.34) when the ribbon it sends
replays the labelled word of the ribbon it reads, as many letters as the word of the junction: the crossing, read from
its other end, carries the dual segments. -/
theorem bundleOne_ownerLabels (p : MacroState) {e₀ w yo y : ℕ} (empty : p.1.1.word e₀ = [])
    (hrep : replayRecord (startsLabelled p.strands) p.wiring yo = replayRecord (startsLabelled p.strands) p.wiring y)
    (hlen : (replayRecord (startsLabelled p.strands) p.wiring y).length = (p.1.1.word w).length) :
    ∃ lab : ℕ → List LabelSeg, (junctionRecipe e₀ w).LabelTyped lab p.1.1 listOne tsrc ∧
      (junctionRecipe e₀ w).lblSrc lab = [] ∧
      (junctionRecipe e₀ w).lblTgt lab = (bundleNode e₀ w yo [(y,false)]).2.flatMap (portLabels p) := by
  have same : ∀ b, portLabels p (yo, b) = portLabels p (y, b) := fun b => by
    rw [portLabels_eq_labelsAt, portLabels_eq_labelsAt]
    unfold labelsAt
    simp only [hrep]
  refine bundleNode_ownerLabels p listOne tsrc empty ?_ ?_
  · rw [portLabels_eq_labelsAt, length_labelsAt]
    show (replayRecord (startsLabelled p.strands) p.wiring yo).length = _
    rw [hrep]
    exact hlen
  · simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Bool.not_false]
    rw [show ((y, true) : ℕ × Bool) = (y, !false) from rfl, portLabels_flip, same]

/-- **The grouping junction after a strip is typed by the labels of its ports** (Lemmas 14.9, 14.23 and 14.34): the
slide continues the labelled letters of the wire `y` onto the fresh ribbon `yo` that the junction sends, and the
junction reads `y` from its other end, with the dual segments. -/
theorem junctionAfter_ownerLabels (s : MacroState) (label legIn yIn y legOut yo e₀ : ℕ) (hne : y ≠ yo)
    (empty : s.1.1.word e₀ = [])
    (hlen : (replayRecord (startsLabelled s.strands) s.wiring y).length = (macroWord s.1 y).length)
    (hfresh : replayRecord (startsLabelled s.strands) s.wiring yo = []) :
    ∀ v ∈ [stripNode label legIn yIn yo legOut, bundleNode e₀ (s.1.address y) yo [(y,false)]], ∀ recipe,
      v.1 = .inr recipe → OwnerTyped (s.1.junctionAfter label legIn yIn y legOut yo e₀).1 listOne tsrc recipe
        (v.2.flatMap (portLabels (s.afterMove (s.1.junctionAfter label legIn yIn y legOut yo e₀)
          (slideEvents (fun e => (macroWord s.1 e).length) y yo)))) := by
  intro v hv recipe hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · simp [stripNode] at hr
  obtain rfl := Sum.inr.inj hr
  -- the fresh ribbon carries the labelled segments of the wire
  have cont : ∀ b, portLabels (s.afterMove (s.1.junctionAfter label legIn yIn y legOut yo e₀)
      (slideEvents (fun e => (macroWord s.1 e).length) y yo)) (yo, b) = portLabels s (y, b) := by
    intro b
    have h := port_labels_continuation s (s.1.junctionAfter label legIn yIn y legOut yo e₀) [] [] y yo b
      (by rw [List.append_nil, hfresh, List.length_nil]) (fun _ h => absurd h List.not_mem_nil)
    rw [List.nil_append, List.append_nil, hlen] at h
    exact h.trans (port_labels_kept s _ [] (y, b) fun _ h => absurd h List.not_mem_nil)
  -- the wire keeps its labelled segments
  have kept : portLabels (s.afterMove (s.1.junctionAfter label legIn yIn y legOut yo e₀)
      (slideEvents (fun e => (macroWord s.1 e).length) y yo)) (y, true) = portLabels s (y, true) :=
    port_labels_kept s _ _ (y, true) fun ev hev iv hiv => by
      simp only [slideEvents, List.mem_singleton] at hev
      subst hev
      simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
      rw [hiv]
      exact Ne.symm hne
  refine ownerTyped_of_exists listOne tsrc ?_
  refine bundleNode_ownerLabels (s.afterMove (s.1.junctionAfter label legIn yIn y legOut yo e₀)
    (slideEvents (fun e => (macroWord s.1 e).length) y yo)) listOne tsrc empty ?_ ?_
  · rw [cont]
    show (portLabels s (y, false)).length = (macroWord s.1 y).length
    simp only [portLabels, Bool.false_eq_true, ↓reduceIte, List.length_map]
    exact hlen
  · simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Bool.not_false]
    rw [kept, cont, show ((y, true) : ℕ × Bool) = (y, !false) from rfl, portLabels_flip]

/-- **The junctions of a corner pass are typed by the labels of their ports** (Lemmas 14.9, 14.23 and 14.34): the
events of the pass bundle the crossings of the passed path into the wire `B` and continue it onto the
wire `B'` that the bundling junction sends; the unbundling junction reads `B` and sends the renamed crossings, which
carry the labelled segments of the crossings. -/
theorem passJunctions_ownerLabels (s : MacroState) (d' : Macro) (tmp σ : ℕ → ℕ) (inj : Function.Injective tmp)
    (fs : List FringeLeaf) (B B' e₀ w : ℕ) (empty : d'.1.word e₀ = [])
    (hw : (d'.1.word w).length = (crossWord (macroWord s.1) (pathCrossings fs)).length)
    (lens : ∀ e ∈ fs.flatMap leafOld,
      (replayRecord (startsLabelled s.strands) s.wiring e).length = (macroWord s.1 e).length)
    (freshT : ∀ j, replayRecord (startsLabelled s.strands) s.wiring (tmp j) = [])
    (freshB : replayRecord (startsLabelled s.strands) s.wiring B = [])
    (freshB' : replayRecord (startsLabelled s.strands) s.wiring B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (startsLabelled s.strands) s.wiring (σ e) = [])
    (BB' : B ≠ B') (ndσ : ((fs.flatMap leafOld).map σ).Nodup)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ (∀ e ∈ fs.flatMap leafOld, tmp j ≠ e ∧ tmp j ≠ σ e))
    (outNe : ∀ e ∈ fs.flatMap leafOld, B ≠ e ∧ B' ≠ e ∧ B ≠ σ e ∧ B' ≠ σ e ∧
      ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e') :
    ∀ v ∈ [bundleNode e₀ w B' (pathCrossings fs), unbundleNode e₀ w B σ (pathCrossings fs)], ∀ recipe,
      v.1 = .inr recipe → OwnerTyped d'.1 listOne tsrc recipe (v.2.flatMap (portLabels (s.afterMove d'
        (passEvents (fun e => (macroWord s.1 e).length) tmp σ fs B B')))) := by
  have hp : portLabels (s.afterMove d' (passEvents (fun e => (macroWord s.1 e).length) tmp σ fs B B')) =
      labelsAt (replayRecord (replayRecord (startsLabelled s.strands) s.wiring)
        (passEvents (fun e => (macroWord s.1 e).length) tmp σ fs B B')) := funext fun q => by
    rw [portLabels_eq_labelsAt]
    show labelsAt (replayRecord (startsLabelled s.strands)
      (s.wiring ++ passEvents (fun e => (macroWord s.1 e).length) tmp σ fs B B')) q = _
    rw [replayRecord_append]
  obtain ⟨hB, hB', -, -⟩ := labelsAt_passEvents (fun e => (macroWord s.1 e).length) tmp σ inj fs B B'
    (replayRecord (startsLabelled s.strands) s.wiring) lens freshT freshB freshB' freshσ BB' ndσ tmpNe outNe
  obtain ⟨hdual, hunb⟩ := passEvents_junctionLabels (fun e => (macroWord s.1 e).length) tmp σ inj fs B B'
    (replayRecord (startsLabelled s.strands) s.wiring) lens freshT freshB freshB' freshσ BB' ndσ tmpNe outNe
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have crossLen :
      ((pathCrossings fs).flatMap (labelsAt (replayRecord (startsLabelled s.strands) s.wiring))).length =
        (d'.1.word w).length := by
    rw [hw, crossWord, List.length_flatMap, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [length_labelsAt, lens p.1 (crossMem p hp)]
    unfold portWord
    split_ifs <;> simp [WordNode.dualWord]
  intro v hv recipe hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · obtain rfl := Sum.inr.inj hr
    refine ownerTyped_of_exists listOne tsrc ?_
    refine bundleNode_ownerLabels (s.afterMove d' (passEvents (fun e => (macroWord s.1 e).length) tmp σ fs B B'))
      listOne tsrc empty ?_ ?_
    · rw [hp, hB']
      exact crossLen
    · rw [hp]
      exact hdual
  · obtain rfl := Sum.inr.inj hr
    refine ownerTyped_of_exists listOne tsrc ?_
    refine unbundleNode_ownerLabels (s.afterMove d' (passEvents (fun e => (macroWord s.1 e).length) tmp σ fs B B'))
      listOne tsrc empty ?_ ?_
    · rw [hp, ← hunb, hB]
      exact crossLen
    · rw [hp]
      exact hunb

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The junctions of a strip on the empty word are typed by the labels of their ports**
(Lemmas 14.7, 14.23 and 14.34): the step writes no event, and the wires of the strip carry no labelled segment. -/
theorem insertStrip_ownerLabels (s : MacroState) (sh : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (empty : s.1.1.word e₀ = [])
    (hy : replayRecord (startsLabelled s.strands) s.wiring y = [])
    (hy' : replayRecord (startsLabelled s.strands) s.wiring y' = []) :
    ∀ v ∈ [copyNode T.L (ra' :: others), bundleNode e₀ e₀ y' [], stripNode (T.strip sh) ra y y' ra',
        unbundleNode e₀ e₀ y (fun e => e) []], ∀ recipe, v.1 = .inr recipe →
      OwnerTyped (T.insertStrip s.1 sh ra ra' y y' e₀ others).1 listOne tsrc recipe
        (v.2.flatMap (portLabels (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []))) := by
  have nil : ∀ x, replayRecord (startsLabelled s.strands) s.wiring x = [] → ∀ b,
      portLabels (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) (x, b) = [] := fun x hx b => by
    rw [port_labels_kept s _ [] (x, b) fun _ h => absurd h List.not_mem_nil]
    exact portLabels_of_replay_nil hx b
  intro v hv recipe hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [copyNode] at hr
  · obtain rfl := Sum.inr.inj hr
    refine ownerTyped_of_exists listOne tsrc ?_
    refine bundleNode_ownerLabels (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) listOne tsrc
      empty ?_ ?_
    · rw [nil y' hy' false]
      exact empty.symm ▸ rfl
    · rw [nil y' hy' false]
      rfl
  · simp [stripNode] at hr
  · obtain rfl := Sum.inr.inj hr
    refine ownerTyped_of_exists listOne tsrc ?_
    refine unbundleNode_ownerLabels (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) listOne tsrc
      empty ?_ ?_
    · exact empty.symm ▸ rfl
    · rw [nil y hy false]
      rfl

end ReplayTable

end SymPlGH.Record.Direct
