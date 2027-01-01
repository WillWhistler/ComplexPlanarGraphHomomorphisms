module

public import SymPlGH.Even.Direct.TerminalFrames
public import SymPlGH.Even.Direct.TerminalConn
public import SymPlGH.Even.Direct.Replay.ReplayLabelPassages

/-!
# The passages of the decorated replay at a terminal state

See Section 14.

A letter is one passage behind another when the member an owner threads to the leaving run of the second reads the
frame of the entering run of the first. At a terminal state that frame is the entering port end anchoring the cut
strand of the leaving target end, so the two runs are the two ends of one strand of the recipe of the owner, leaving
and entering: a step of a strand through the owner (`behind_terminal`), onto a letter of the drawing that is a read
start only at a label a node starts, where the read continues the strand (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}

/-- The letters of the ends of one cut strand lie on one strand. -/
theorem linked_of_cutLinked {r : Recipe} {e e' : (ℕ × ℕ) × Bool} (h : CutLinked ws listOne tsrc Cut r e e') :
    Linked ws listOne tsrc r e.1 e'.1 := by
  induction h with
  | rel a b hab =>
      obtain ⟨u, hu⟩ := hab
      cases u
      · simp only [cutPartner, Bool.false_eq_true, ↓reduceIte] at hu
        obtain ⟨φ, hJ, -⟩ := joinPartner_joins ws listOne tsrc r hu
        rcases hJ with hJ | hJ
        · exact Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩)
      · simp only [cutPartner, ↓reduceIte] at hu
        by_cases hc : Cut a.1
        · simp [hc] at hu
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hu
          subst hu
          exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- The letter at a place of the target of a recipe. -/
theorem placeLetter_tgt {r : Recipe} {j : ℕ} {x : ℕ × ℕ} {b : Bool} (h : (r.tgtPos ws)[j]? = some (x, b)) :
    placeLetter ws r (true, j) = some x := by
  simp [placeLetter, h]

end Expr

section Passages

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **A ribbon of the decorated replay has the letters of its word.** -/
theorem ribbonLen_terminal (dd : MacroState → RecipeDatum) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    ribbonLen dd p e = (macroWord p.1 e).length := by
  unfold ribbonLen
  rw [occs_compressDeco_wrapperAddr, DecoProgram.length_occs, ← ribbonLetters_of_history hF.history he,
    List.length_map]

/-- The run index of the places of the ports of a node is that of their segments. -/
theorem runIndex_portPlaces (dd : MacroState → RecipeDatum) {v : MacroVertex} (hv : v ∈ p.1.2.2) (k i : ℕ) :
    ((v.2.take k).map fun a => (portPlaces p a).length).sum + i =
      ((v.2.take k).map fun a => ((derivedDeco NT dd).portSegs p a).length).sum + i := by
  congr 2
  refine List.map_congr_left fun a ha => ?_
  have hpl : (portPlaces p a).length = (macroWord p.1 a.1).length := by
    unfold portPlaces
    split <;> simp
  rw [hpl]
  show _ = (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) a).length
  rw [length_portSegs_derived, ribbonLen_terminal hF dd (hF.wf.ports v hv a (List.mem_of_mem_take ha))]

/-- **A passage of the decorated replay of the terminal datum is a step of a strand through an
owner** (Lemmas 14.23, 14.34 and 14.35), onto a labelled old letter of the drawing that is a read
start only at a label a node starts. -/
theorem behind_terminal {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) (hold : ∀ y ∈ drawingPositions p.1, OldPlace T p y)
    (hlabel : ∀ y ∈ drawingPositions p.1, (positionLabel p y).isSome) :
    ∀ x y, Behind NT (fun _ => terminalDatum listOne tsrc rail NT p) p x y →
      OwnerStep listOne tsrc p x y ∧ y ∈ drawingPositions p.1 ∧ OldPlace T p y ∧ (positionLabel p y).isSome ∧
        (y ∈ labelStarts p → ∀ l ∈ positionLabel p y,
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).NodeStarted NT p l) := by
  rintro x y ⟨v, hv, k, q, i, k', q', i', hq, hq', hi, hi', hleave, rfl, rfl, hfr⟩
  cases hv1 : v.1 with
  | inl l =>
      simp [threaded, hv1, AccTerm.frames] at hfr
  | inr r =>
      have hnd := owner_nodup hF hv hv1
      have hTy : r.Typed p.1.1 := (hF.words v hv r hv1).1
      have hT := hOnce v hv r hv1
      -- the leaving segment of the run
      obtain ⟨s, hs⟩ : ∃ s, ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? =
          some s := ⟨_, List.getElem?_eq_getElem (by
            show i < (portSegsAt (derivedSegs NT _ p) (wrapperAddr p) q).length
            rw [length_portSegs_derived]
            exact hi)⟩
      obtain ⟨hqr, -, -, hsdir, -⟩ := portSegs_getElem? NT _ p q hs
      have hdir : s.2.2.1 = true := hsdir.trans hleave
      have hmem : (threaded NT (fun _ => terminalDatum listOne tsrc rail NT p) p v).getD
          (runPos (fun _ => terminalDatum listOne tsrc rail NT p) p v.2 k i) .one =
            (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s := by
        rw [memOf_leaving hF hports hv hv1 hq hs hdir, ← runIndex_eq_runPos NT _ p v.2 k i,
          threaded_terminal hF hv hv1]
        rfl
      rw [hmem] at hfr
      -- the frame is the entering port end anchoring the cut strand of the leaving target end
      obtain ⟨hmemA, hout, hread, hJ⟩ :=
        frames_anchorValue (frames_leaving hF X carries hC hports hv hv1 hq hs hdir _ hfr)
      obtain ⟨hKl, -, hleaveK⟩ := leaving_end hF X carries hC hv hv1 hq hs hdir
      generalize hKdef : ((v.2.take k).map fun a =>
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i = K
          at hmemA hout hread hJ hKl hleaveK
      have hcl := (Expr.anchorOf_spec (lab := ownerLab listOne tsrc p v)
        (Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hT ((Expr.tgtEnds p.1.1 r).getD K ((0, 0), false)))).2.1
      generalize hadef : Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
        (ownerLab listOne tsrc p v) r ((Expr.tgtEnds p.1.1 r).getD K ((0, 0), false)) = a
          at hmemA hout hread hJ hcl
      -- the entering run is the run of the anchor
      have hJ' : (Expr.tgtEnds p.1.1 r).idxOf a = ((v.2.take k').map fun a =>
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i' := by
        rw [← hJ, ← runIndex_eq_runPos NT _ p v.2 k' i']
        rfl
      have hlt' : i' < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q').length := by
        show i' < (portSegsAt (derivedSegs NT _ p) (wrapperAddr p) q').length
        rw [length_portSegs_derived]
        exact hi'
      obtain ⟨s', hs'⟩ : ∃ s', ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q')[i']? =
          some s' := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨hqr', -, -, -, -⟩ := portSegs_getElem? NT _ p q' hs'
      have hPs := getElem?_flatMap_runIndex _ v.2 k i q hq hs
      have hPs' := getElem?_flatMap_runIndex _ v.2 k' i' q' hq' hs'
      rw [hKdef] at hPs
      have hP := length_portSegs_terminal (rail := rail) hF X carries hC hv hv1
      have hJlt : (Expr.tgtEnds p.1.1 r).idxOf a < (Expr.tgtEnds p.1.1 r).length := List.idxOf_lt_length_of_mem hmemA
      rw [hJ'] at hJlt
      have hJt : ((v.2.take k').map fun a =>
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i' <
            (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hJlt
      obtain ⟨⟨x', b'⟩, hxb'⟩ : ∃ xb, (r.tgtPos p.1.1)[((v.2.take k').map fun a =>
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i']? =
            some xb := ⟨_, List.getElem?_eq_getElem hJt⟩
      have haJ : a = (x', !b') := by
        have h2 := tgtEnds_getElem? hxb'
        rw [← hJ', List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmemA), List.getElem_idxOf] at h2
        exact Option.some.inj h2
      have hKt : K < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hKl
      obtain ⟨⟨xK, bK⟩, hxbK⟩ : ∃ xb, (r.tgtPos p.1.1)[K]? = some xb := ⟨_, List.getElem?_eq_getElem hKt⟩
      have heK : (Expr.tgtEnds p.1.1 r).getD K ((0, 0), false) = (xK, !bK) := by
        rw [List.getD_eq_getElem?_getD, tgtEnds_getElem? hxbK]
        rfl
      -- the direction of the entering run
      obtain ⟨-, hs'2⟩ := portSeg_key hF X carries hC hv hv1 hxb' hPs'
      have hlab : (Expr.labOf (ownerLab listOne tsrc p v) x').2.2 = b' := by
        have h : ((Expr.labOf (ownerLab listOne tsrc p v) x').2.2 == !b') = false := by
          rw [haJ] at hout
          exact hout
        revert h
        cases (Expr.labOf (ownerLab listOne tsrc p v) x').2.2 <;> cases b' <;> simp
      have hdir' : s'.2.2.1 = false := by
        rw [hs'2, letterKey_dir p v r x', hlab]
        cases b' <;> rfl
      -- the run of the anchor is no reset read
      have hnr : ¬ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetRun NT p q' i' := by
        intro hrd
        have h := ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q' i').mpr
          ⟨hlt', hrd⟩
        rw [← resetPlace_run NT hq' hlt', ← hJ'] at h
        rw [h] at hread
        exact Bool.noConfusion hread
      -- the letters of the two runs
      have hrun : ∀ (kk ii : ℕ) (qq : ℕ × Bool), v.2[kk]? = some qq →
          qq.1 ∈ p.1.2.1.map Prod.fst → ii < ribbonLen (fun _ => terminalDatum listOne tsrc rail NT p) p qq.1 →
          (v.2.flatMap (portPlaces p))[((v.2.take kk).map fun a =>
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + ii]? =
              some (runLetter (fun _ => terminalDatum listOne tsrc rail NT p) p qq ii) := by
        intro kk ii qq hqq hqqr hii
        rw [← runIndex_portPlaces hF _ hv kk ii]
        refine getElem?_flatMap_runIndex _ v.2 kk ii qq hqq ?_
        rw [ribbonLen_terminal hF _ hqqr] at hii
        unfold portPlaces runLetter
        rw [ribbonLen_terminal hF _ hqqr]
        cases hq2 : qq.2
        · simp [hii]
        · simp only [↓reduceIte]
          rw [List.getElem?_reverse (by simpa using hii)]
          simp only [List.length_map, List.length_range, List.getElem?_map]
          rw [List.getElem?_range (by omega)]
          rfl
      -- the directions of the labels of the two runs
      have hlabels : ∀ (kk ii : ℕ) (qq : ℕ × Bool) (ss : ℕ × Bool × Bool × ℕ), v.2[kk]? = some qq →
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p qq)[ii]? = some ss →
          ((v.2.flatMap (portLabels p))[((v.2.take kk).map fun a =>
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + ii]?.map
              fun z => z.2.2) = some ss.2.2.1 := by
        intro kk ii qq ss hqq hss
        have hlen : ∀ a ∈ v.2, (portLabels p a).length =
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length := by
          intro a ha
          rw [portLabels_eq_portSegs NT _ p (hF.wf.ports v hv a ha), List.length_map]
        have hidx : ((v.2.take kk).map fun a => (portLabels p a).length).sum + ii =
            ((v.2.take kk).map fun a =>
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + ii := by
          congr 2
          exact List.map_congr_left fun a ha => hlen a (List.mem_of_mem_take ha)
        have hqqr := (portSegs_getElem? NT _ p qq hss).1
        have hl : (portLabels p qq)[ii]? = some ((some (nodeLabel p ss.1), ss.2.1, ss.2.2.1) : LabelSeg) := by
          rw [portLabels_eq_portSegs NT _ p hqqr, List.getElem?_map, hss]
          rfl
        rw [← hidx, getElem?_flatMap_runIndex _ v.2 kk ii qq hqq hl]
        rfl
      -- the two runs are distinct: one leaves, the other enters
      have hne : K ≠ ((v.2.take k').map fun a =>
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i' := by
        intro hKJ
        rw [hKJ, hPs'] at hPs
        obtain rfl := Option.some.inj hPs
        rw [hdir] at hdir'
        exact Bool.noConfusion hdir'
      -- the two target letters lie on one strand
      have hlink : Expr.Linked p.1.1 listOne tsrc r xK x' := by
        have h := Expr.linked_of_cutLinked hcl
        rw [heK, haJ] at h
        exact h
      have hconn := Expr.conn_of_linked p.1.1 listOne tsrc r hTy hT hnd
        (a := (true, K)) (b := (true, ((v.2.take k').map fun a =>
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i'))
        (Expr.placeLetter_tgt hxbK) (Expr.placeLetter_tgt hxb') hlink
      have hylt : (if q'.2 then ribbonLen (fun _ => terminalDatum listOne tsrc rail NT p) p q'.1 - 1 - i' else i') <
          (macroWord p.1 q'.1).length := by
        rw [← ribbonLen_terminal hF (fun _ => terminalDatum listOne tsrc rail NT p) hqr']
        split_ifs <;> omega
      have hy : runLetter (fun _ => terminalDatum listOne tsrc rail NT p) p q' i' ∈ drawingPositions p.1 :=
        mem_drawingPositions hqr' hylt
      refine ⟨⟨v, hv, r, hv1, K, _, ?_, hrun k' i' q' hq' hqr' hi', ?_, ?_, ?_⟩, hy, hold _ hy, hlabel _ hy, ?_⟩
      · rw [← hKdef]
        exact hrun k i q hq hqr hi
      · rcases hconn with h | h
        · exact absurd (Prod.mk.inj h).2 hne
        · exact h
      · rw [← hKdef, hlabels k i q s hq hs, hdir]
      · rw [hlabels k' i' q' s' hq' hs', hdir']
      · -- a read start reached by a passage carries a label a node starts
        intro hst l hl
        have hlen : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).addrOf p q'.1)).length =
              ribbonLen (fun _ => terminalDatum listOne tsrc rail NT p) p q'.1 := by
          show (derivedSegs NT _ p (wrapperAddr p q'.1)).length = _
          rw [derivedSegs_wrapperAddr, length_occSegs]
          rfl
        by_contra hns
        apply hnr
        refine ⟨?_, fun lab hlab => ?_⟩
        · show (q'.1, if q'.2 then ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).addrOf p q'.1)).length - 1 - i' else i') ∈
              labelStarts p
          rw [hlen]
          exact hst
        · rw [hlen] at hlab
          rw [Option.mem_unique hlab hl]
          exact hns

omit hF in
/-- **The letters of the drawing of a terminal state are old**. -/
theorem oldPlace_terminal {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (hT : TerminalState T p) :
    ∀ y ∈ drawingPositions p.1, OldPlace T p y := by
  intro y hy
  obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have hj' := List.mem_range.mp hj
  exact ⟨(macroWord p.1 e)[j], List.getElem?_eq_getElem hj', hT.oldLetters e he _ (List.getElem_mem hj')⟩

/-- **Every letter of the drawing is labelled** when the replay of the starts reproduces the ribbons. -/
theorem positionLabel_isSome : ∀ y ∈ drawingPositions p.1, (positionLabel p y).isSome := by
  intro y hy
  obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  obtain ⟨W, hW, hist⟩ := hF.history
  have h2 := congrArg List.length (hist e he)
  rw [List.length_map] at h2
  have hlt : j < (replayRecord (startsLabelled p.strands) p.wiring e).length := by
    rw [hW.replay_length, h2]
    exact List.mem_range.mp hj
  simp [positionLabel, List.getElem?_eq_getElem hlt]

/-- A place of a port of a node is a place of the drawing. -/
theorem mem_drawingPositions_of_portPlaces {v : MacroVertex} (hv : v ∈ p.1.2.2) {q : ℕ × Bool} (hq : q ∈ v.2)
    {x : ℕ × ℕ} (hx : x ∈ portPlaces p q) : x ∈ drawingPositions p.1 := by
  have hqr := hF.wf.ports v hv q hq
  unfold portPlaces at hx
  split_ifs at hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact mem_drawingPositions hqr (List.mem_range.mp hj)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact mem_drawingPositions hqr (List.mem_range.mp hj)

/-- **The places at which the nodes start strands are places of the drawing.** -/
theorem mem_drawingPositions_of_nodeStartPlaces {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {x : ℕ × ℕ}
    (hx : x ∈ nodeStartPlaces T listOne tsrc p) : x ∈ drawingPositions p.1 := by
  obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
  split at hx
  · split_ifs at hx
    · simp at hx
    · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
      split_ifs at hzx
      obtain rfl := Option.some.inj hzx
      exact mem_drawingPositions_of_portPlaces hF hv hq (List.of_mem_zip hz).1
  · obtain ⟨j, -, hjx⟩ := List.mem_filterMap.mp hx
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hjx)
    exact mem_drawingPositions_of_portPlaces hF hv hq hxq

end Passages

end SymPlGH.Record.Direct
