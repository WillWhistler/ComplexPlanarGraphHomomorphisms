module

public import SymPlGH.Paper.Section14RecordProgramLeafWLPOp

/-!
# The machine of the unshaded doubled leaf computes the move (Lemma 14.11, proof of Lemma 14.23)

`wlpStepP` computes `wlpStep ops (leafEmission ops cT dT)` on every record of the shape of the run
(`wlpStepP_run`), and guarded by the shape on every input (`shapedWlpP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run idxOfProgram idxOfProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run lookupDP lookupDP_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)
open LeafOp (slRP slDP slRP_run slDP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace WlpOp

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
  (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (x : MoveIn)

@[simp] theorem R₂_run : R₂.run x = x.1.graph.leafR₂ x.2 := by simp [R₂, DartCode.leafR₂]
@[simp] theorem treeAtDart_run (i : Program MoveIn ℕ moveInBits NB) :
    (treeAtDart i).run x = x.1.vertexTreeAt (i.run x) := by simp [treeAtDart, Record.vertexTreeAt]

theorem split_run : split.run x = (hubSplit (x.1.vertexTreeAt (x.1.graph.leafR₂ x.2))).map hubLegs := by
  simp only [split, hubSplitP_run, rtreeCodeP_run, treeAtDart_run, R₂_run, hubSplitCode_eq]

theorem U_run : U.run x = x.1.leafU x.2 := by
  simp only [U, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, split_run, projectFirst_run,
    optionGetD_run, constant_run, Record.leafU]
  rcases hubSplit (x.1.vertexTreeAt (x.1.graph.leafR₂ x.2)) with _ | ⟨u, cz, th⟩ <;> rfl

@[simp] theorem interval_run : interval.run x = x.1.leafInterval x.2 := by
  simp [interval, Record.leafInterval, Record.stretchAt, Record.stretchOf, Record.vertexTreeAt]

@[simp] theorem wlIntervalItems_run : wlIntervalItems.run x = (x.1.leafInterval x.2).flatMap fun t => t.2.ritems := by
  simp [wlIntervalItems, ritemsP_run]

theorem nearU_run : nearU.run x = leafNear (x.1.leafU x.2) := by
  simp only [nearU, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, U_run, singleProgram_run,
    ritemP_run, chFstP_run, constant_run, chNodeP_run, optionGetD_run]
  rcases x.1.leafU x.2 with _ | ⟨k, p, inv⟩ <;> rfl

@[simp] theorem wlFl_run (l : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits)) :
    (wlFl l).run x = (l.run x).map x.1.wlpItemPair := by
  simp only [wlFl, mapWithProgram_run]
  apply List.map_congr_left
  intro it _
  rw [wlpItemPair_eq_flag]
  exact itemFlagP_run (inProgram slRP) (entProgram ritemBits) (it, x)

@[simp] theorem bigonFace_run : bigonFace.run x = x.1.faceWith x.2 := by simp [bigonFace, faceWithP_run]

theorem bigonFormP'_run : bigonFormP'.run x = x.1.bigonForm x.2 := by
  simp [bigonFormP', formOrP_run, Record.bigonForm]

theorem bigonPreP_run : bigonPreP.run x = x.1.bigonPre x.2 := by
  unfold Record.bigonPre
  simp only [bigonPreP, ifProgram_run, isNatProgram_run, lengthProgram_run, appP_run, nearU_run, wlIntervalItems_run, takeP_run,
    idxOfProgram_run, natProgram_run, mapWithProgram_run, bigonReading, flattenProgram_run, revProgram_run, faceEntriesP_run, bigonFace_run,
    sameItemP_run, entProgram_run, inProgram_run, getDP_run, Record.faceReading]
  rcases h : leafNear (x.1.leafU x.2) ++ (x.1.leafInterval x.2).flatMap (fun t => t.2.ritems) with _ | ⟨it, rest⟩
  · rfl
  · simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
      if_false, List.head?_cons, List.getD_cons_zero]
    rw [findIdx_eq_idxOf_ones]

theorem aligned_run : (aligned M).run x = x.1.leafAligned ops x.2 := by
  simp only [aligned, wlpRotStepP_run, slRP_run, bigonFormP'_run, wlFl_run, bigonPreP_run, Record.leafAligned]

@[simp] theorem alignedR_run : (alignedR M).run x = (x.1.leafAligned ops x.2).1 := by
  simp [alignedR, aligned_run]
@[simp] theorem alignedF_run : (alignedF M).run x = (x.1.leafAligned ops x.2).2 := by
  simp [alignedF, aligned_run]

@[simp] theorem wlSide_run : wlSide.run x = x.1.hubSide x.2 := by simp [wlSide, Record.hubSide]

theorem mainWire_run : (mainWire M).run x = (x.1.leafAligned ops x.2).2.sideWire (x.1.hubSide x.2) := by
  simp only [mainWire, ifProgram_run, wlSide_run, fRightP_run, fLeftP_run, alignedF_run, BVForm.sideWire]


theorem wlEmitted_run (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m) : (wlEmitted M cTP).run x =
    emitStep ops cT (x.1.hubSide x.2) (x.1.leafAligned ops x.2).1 (x.1.leafAligned ops x.2).2 := by
  simp only [wlEmitted, emitStepP_run M cTP cT hc, wlSide_run, alignedR_run, alignedF_run]

theorem wlMoved_run : (wlMoved M).run x = x.1.emitMoved x.2 (x.1.hubSide x.2)
    ((x.1.leafAligned ops x.2).2.sideWire (x.1.hubSide x.2)) ((x.1.leafAligned ops x.2).1.program.length + 1) := by
  simp only [wlMoved, appP_run, ifProgram_run, slOrP_run, notP_run, wlSide_run, Program.comp_run, Function.comp_apply,
    optionIsSome_run, mainWire_run, constant_run, singleProgram_run, Program.fanout_run, addP_run, lengthProgram_run,
    programP_run, alignedR_run, natProgram_run, wlFl_run, nearU_run, Record.emitMoved]
  cases x.1.hubSide x.2 <;> cases ((x.1.leafAligned ops x.2).2.sideWire _).isSome <;> rfl

theorem wlRun_run (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m) : (wlRun M cTP).run x = x.1.leafRun ops cT x.2 := by
  simp only [wlRun, wlpRotStepP_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run,
    wlEmitted_run M cTP x cT hc, wlMoved_run, Record.leafRun]

theorem readoutP_run (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) :
    (readoutP M dTP).run x = (leafEmission ops cT dT).readout x.1 x.2 := by
  simp only [readoutP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, mainWire_run,
    optionSome_run, Program.fanout_run, hd, wlSide_run, optionGetD_run, addP_run, lengthProgram_run, programP_run,
    alignedR_run, natProgram_run, constant_run, leafEmission]
  rcases (x.1.leafAligned ops x.2).2.sideWire (x.1.hubSide x.2) with _ | m <;> simp [hd]

theorem ki_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : ki.run x = x.1.graph.leafKi x.2 := by
  simp only [ki, lpreP_run slRP _ x hs, RP_run, graphP_run, slRP_run, slDP_run, DartCode.leafKi, linv_eq_lpre]

theorem ro_run (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) :
    (ro M dTP).run x = ((leafEmission ops cT dT).readout x.1 x.2).map fun y => (x.1.freshKey, y.1, y.2) := by
  simp only [ro, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, readoutP_run M dTP x cT dT hd,
    optionSome_run, Program.fanout_run, keyBoundP_run, slRP_run, projectFirst_run, projectSecond_run,
    optionGetD_run, constant_run, freshKey_eq_keyBound]
  rcases (leafEmission ops cT dT).readout x.1 x.2 with _ | ⟨a, b⟩ <;> simp

theorem wlNewItems_run (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) :
    (wlNewItems M dTP).run x = (x.1.leafInterval x.2).flatMap (fun t => t.2.ritems) ++
    readoutItems (((leafEmission ops cT dT).readout x.1 x.2).map fun y => (x.1.freshKey, y.1, y.2)) := by
  simp only [wlNewItems, appP_run, wlIntervalItems_run, ifProgram_run, Program.comp_run, Function.comp_apply,
    optionIsSome_run, ro_run M dTP x cT dT hd, singleProgram_run, ritemP_run, projectFirst_run, projectSecond_run,
    optionGetD_run, constant_run]
  rcases (leafEmission ops cT dT).readout x.1 x.2 with _ | ⟨a, b⟩ <;> simp [readoutItems]

theorem s₀_run (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) : (s₀ M cTP).run x =
    { x.1 with program := x.1.program ++ (leafEmission ops cT dT).prog x.1 x.2
               exprs := x.1.exprs ++ (leafEmission ops cT dT).exprs x.1 x.2 } := by
  simp only [s₀, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, facesP_run, appP_run, programP_run,
    dropP_run, lengthProgram_run, runR, Program.comp_run, Function.comp_apply, projectFirst_run, wlRun_run M cTP x cT hc,
    exprsP_run, formsP_run, qProgram_run, slRP_run, leafEmission]

theorem beyond_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    beyond.run x = x.1.faceWith (x.1.graph.leafKi x.2) := by
  simp [beyond, faceWithP_run, ki_run x hs]

theorem stretchKi_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    stretchKi.run x = x.1.stretchItems (x.1.graph.R (x.1.graph.leafKi x.2)) := by
  simp [stretchKi, ki_run x hs, Record.stretchItems, stretchItemsOf]

theorem preProgram_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : preProgram.run x = x.1.wlpPre x.2 := by
  simp [preProgram, kiIdx, beyond_run x hs, ki_run x hs, stretchKi_run x hs, Record.wlpPre]

theorem sufP_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    sufP.run x = x.1.wlpSuf x.2 (x.1.leafU x.2) := by
  simp only [sufP, appP_run, dropP_run, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, U_run,
    natProgram_run, lengthProgram_run, stretchKi_run x hs, getDP_run, kiIdx, idxOfProgram_run, ki_run x hs, faceDartsP_run,
    beyond_run x hs, faceEntriesP_run, flattenProgram_run, revProgram_run, takeP_run, Record.wlpSuf]
  rcases x.1.leafU x.2 with _ | u <;> rfl

theorem content_run (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ)
    (hd : ∀ s m, dTP.run (s, m) = dT s m) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (content M cTP dTP).run x = wlpContent ops (leafEmission ops cT dT) x.1 x.2 (x.1.leafU x.2)
      ((x.1.leafInterval x.2).flatMap (fun t => t.2.ritems) ++
        readoutItems (((leafEmission ops cT dT).readout x.1 x.2).map fun y => (x.1.freshKey, y.1, y.2))) := by
  unfold wlpContent
  simp only [content, wlpRotStepP_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run,
    wlpCloseStepP_run, slJuxtStepP_run, s₀_run M cTP x cT hc dT, formOrP_run, slRP_run, faceContentP_run,
    beyond_run x hs, wlFl_run, preProgram_run x hs, runF, wlRun_run M cTP x cT hc, itemsLenP_run, programP_run,
    wlNewItems_run M dTP x cT dT hd, U_run, appP_run, sufP_run x hs, wlpJuxtStep_eq, wlItemsLetters_eq]
  rfl

theorem dropFarU_run {J : Type} {eJ : BitEncoding J} (u : Program J (Option (ℕ × ℕ × Bool)) eJ optEntryBits)
    (l : Program J (List RItem) eJ (listBitEncoding ritemBits)) (j : J) :
    (dropFarU u l).run j = dropSide (u.run j) true (l.run j) := by
  simp only [dropFarU, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, filterWithProgram_run, notP_run,
    eqP_run, itKeyP_run, entProgram_run, inProgram_run, chFstP_run, optionGetD_run, itSideP_run, constant_run]
  by_cases h : (u.run j).isSome = true
  · obtain ⟨⟨k, p, inv⟩, hk⟩ := Option.isSome_iff_exists.1 h
    simp only [hk, Option.isSome_some, if_true, Option.getD_some, dropSide, isSide]
    apply List.filter_congr
    intro it _
    have key : ∀ (P : Prop) [Decidable P] (o : Option Bool),
        (!if decide P = true then if o.isSome = true then o.getD false else false else false) =
          !(decide P && decide (o = some true)) := by
      intro P _ o; by_cases hp : P <;> rcases o with _ | _ | _ <;> simp [hp]
    exact key _ _
  · have hn : u.run j = none := by simpa using h
    simp only [hn, Option.isSome_none, Bool.false_eq_true, if_false, dropSide]

theorem hubAfterP_run : (hubAfterP M dTP).run x =
    match hubSplit ((treeAtDart R₂).run x) with
    | some (_, _, th) => hubAfter ((ro M dTP).run x) th
    | none => hubAfter ((ro M dTP).run x) .nil := rfl

theorem formsAfter_run (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ)
    (hd : ∀ s m, dTP.run (s, m) = dT s m) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (formsAfter M cTP dTP).run x =
      (x.1.forms.filter fun h => !(decide (h.node = (x.1.faceWith (x.1.graph.leafKi x.2)).2.2) ||
        decide (h.node = (x.1.faceWith x.2).2.2))) ++ [((content M cTP dTP).run x).2] := by
  simp only [formsAfter, appP_run, filterWithProgram_run, formsP_run, slRP_run, notP_run, slOrP_run, eqP_run, fNodeP_run,
    entProgram_run, inProgram_run, faceContentP_run, beyond_run x hs, bigonFace_run, singleProgram_run, Program.comp_run,
    Function.comp_apply, projectSecond_run]

theorem stretchesAfterW_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    stretchesAfterW.run x = x.1.leafStretches x.2 := by
  have hm : min x.1.graph.count (x.1.graph.left.length + 1) = x.1.graph.count := Nat.min_eq_left hs
  simp only [stretchesAfterW, mapWithProgram_run, filterWithProgram_run, shapeDartsP_run, slRP_run, hm, ifProgram_run,
    leafKeepP_run, inProgram_run, entProgram_run, slDP_run, shadedAtP_run, graphP_run, constant_run, Record.leafStretches]
  congr 1
  · funext i
    simp only [Program.fanout_run, leafRankP_run, inProgram_run, entProgram_run, slRP_run, slDP_run, ifProgram_run, eqP_run, RP_run,
      graphP_run, ki_run x hs, appP_run, stretchOfP_run, interval_run, Record.stretchAt, Record.stretchOf,
      decide_eq_true_eq]
  · apply List.filter_congr; intro i _; cases x.1.graph.leafKeep x.2 i <;> rfl

theorem vtreesAfter_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (vtreesAfter M dTP).run x = x.1.leafVertexTrees x.2 ((hubAfterP M dTP).run x) := by
  simp only [vtreesAfter, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, Program.fanout_run, leafRankP_run,
    slRP_run, slDP_run, ki_run x hs, mapWithProgram_run, filterWithProgram_run, vertexTreesP_run, notP_run, slOrP_run, eqP_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, R₂_run,
    Record.leafVertexTrees]
  first
    | rfl
    | (congr 2; apply List.filter_congr; intro v _; rfl)

theorem wlFilterMap_eq_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filterMap_cons, h, ih]

theorem wlFacesAfter_run (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ)
    (hd : ∀ s m, dTP.run (s, m) = dT s m) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (wlFacesAfter M cTP dTP).run x =
      let c := x.1.graph
      let d := x.2
      let ki := c.leafKi d
      let beyond := x.1.faceWith ki
      let new := (x.1.leafInterval d).flatMap (fun t => t.2.ritems) ++
        readoutItems (((leafEmission ops cT dT).readout x.1 d).map fun y => (x.1.freshKey, y.1, y.2))
      let mF := (x.1.stretchItems (c.R ki)).length
      let i := beyond.1.idxOf ki
      x.1.faces.filterMap fun f =>
        if d ∈ f.1 then none
        else if ki ∈ f.1 then
          some (f.1.map (c.leafRank d),
            (f.2.1.map (dropSide (x.1.leafU d) true)).modify i (fun e => e.take mF ++ new ++ e.drop mF),
            ((content M cTP dTP).run x).2.node)
        else some (f.1.map (c.leafRank d), f.2.1, f.2.2) := by
  simp only
  rw [wlFilterMap_eq_flatMap]
  simp only [wlFacesAfter, flatMapWithProgram_run, facesP_run, slRP_run]
  apply List.flatMap_congr
  intro f _
  simp only [ifProgram_run, memP_run, inProgram_run, slDP_run, faceDartsP_run, entProgram_run, ki_run x hs, constant_run, singleProgram_run,
    Program.fanout_run, mapWithProgram_run, leafRankP_run, slRP_run, faceEntriesP_run, faceContentP_run, fNodeP_run,
    Program.comp_run, Function.comp_apply, projectSecond_run, decide_eq_true_eq]
  by_cases h1 : x.2 ∈ f.1
  · simp [h1]
  · by_cases h2 : x.1.graph.leafKi x.2 ∈ f.1
    · simp only [h1, h2, if_false, if_true, Option.toList_some]
      congr 3
      rw [← map_enum_eq_modify]
      simp only [enumProgram_run, mapWithProgram_run, dropFarU_run, inProgram_run, U_run, entProgram_run, eqP_run, Program.comp_run,
        Function.comp_apply, projectFirst_run, projectSecond_run, kiIdx, idxOfProgram_run, ki_run x hs, faceDartsP_run,
        beyond_run x hs, appP_run, takeP_run, dropP_run, lengthProgram_run, stretchKi_run x hs,
        wlNewItems_run M dTP x cT dT hd, decide_eq_true_eq]
      rw [mapIdx_eq_map_enum' (fun k a => (k, a))]
      simp only [List.map_map, Function.comp_def]
      congr 1
    · simp [h1, h2]

end WlpOp

open WlpOp in
/-- **The machine computes the move at an unshaded doubled leaf** on every record of the shape of the run. -/
theorem wlpStepP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (cT : ℕ → ℕ)
    (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) (x : MoveIn)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (wlpStepP M cTP dTP).run x = wlpStep ops (leafEmission ops cT dT) x.1 x.2 := by
  unfold wlpStepP wlpStep
  simp only [ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, split_run, constant_run,
    optionSome_run]
  rcases h : hubSplit (x.1.vertexTreeAt (x.1.graph.leafR₂ x.2)) with _ | ⟨U', cz, th⟩
  · rfl
  · have hU : x.1.leafU x.2 = U' := by simp [Record.leafU, h]
    simp only [Option.map_some, Option.isSome_some, if_true, recordAfter, recordP_run, leafGraphP_run slRP slDP x hs,
      slRP_run, slDP_run, vtreesAfter_run M dTP x hs, hubAfterP_run, treeAtDart_run, R₂_run, h,
      ro_run M dTP x cT dT hd, stretchesAfterW_run x hs, wlFacesAfter_run M cTP dTP x cT hc dT hd hs,
      programP_run, exprsP_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      content_run M cTP dTP x cT hc dT hd hs, formsAfter_run M cTP dTP x cT hc dT hd hs, qProgram_run, hU,
      DartCode.leafKi, Record.stretchItems]
    rfl

/-- **The machine of the unshaded doubled leaf guarded by the shape.** -/
def shapedWlpP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram (opShapeP slRP) (wlpStepP M cTP dTP) (constant _ _ none)

/-- **The machine computes the guarded move at an unshaded doubled leaf on every input.** -/
theorem shapedWlpP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (cT : ℕ → ℕ)
    (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) (r : Record) (d : ℕ) :
    (shapedWlpP M cTP dTP).run (r, d) = shapedOp (wlpStep ops (leafEmission ops cT dT)) r d := by
  unfold shapedWlpP shapedOp
  simp only [ifProgram_run, opShapeP_run, slRP_run, constant_run]
  split_ifs with hh
  · exact wlpStepP_run M cTP dTP cT hc dT hd (r, d) (of_decide_eq_true hh)
  · rfl

end SymPlGH.Paper.Section14Record
