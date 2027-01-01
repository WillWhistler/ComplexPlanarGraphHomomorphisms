module

public import SymPlGH.Even.Direct.Leaf.LeafRuns
public import SymPlGH.Even.Direct.Leaf.LeafStepReplayKeep
public import SymPlGH.Even.Direct.Leaf.LeafStemBundleRecord
public import SymPlGH.Even.Direct.Leaf.LeafStepReplayClear
public import SymPlGH.Even.Direct.Leaf.LeafStemPassWritten
public import SymPlGH.Even.Direct.Tag3.Tag3ClearStepRuns

/-!
# The leaf-labelled runs of the steps of the clearing of the black stems

Lemma 14.7, Theorem 14.10 and Lemmas 14.23 and 14.34 (the access to the word program). Every step of
the clearing of the black stems that is a run of
the record (`StepsRecord`) also carries the leaf-labelled replay (`LeafRun`): labelled words that reproduce the
leaf-labelled ribbons of old letters of the drawing before the step, and are empty on the slots from the step on,
reproduce those of the drawing after it, after the events of the step, and stay empty on the slots of the later steps.
The steps are the reading of a COPY node from another leg (`rotateD_leafRun`), the strip on the empty word at a root
(`insertRootD_leafRun`), the bundlings of a chain, from the root and from the corner (`bundleChainD_leafRun`,
`bundleRootD_leafRun`, `bundleCornerD_leafRun`), the clearing through a COPY node (`clearRootD_leafRun`) and the
corner pass (`clearPassD_leafRun`). Each takes the hypotheses of the matching record of `Tag3ClearStepRuns`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Reading a COPY node from another leg is a leaf-labelled run without slots or events.** -/
theorem rotateD_leafRun (M : LiveMap) (D : ClearData) (_hW : D.Written T M) {v : ℕ} (_hv : v ∈ M.vertexReps)
    (l' : List ℕ) (_rot : (D.legs v).IsRotated l') (_ws : WordProgram) (_e₀ b k : ℕ) :
    LeafRun T.oldLetters (SweepFrom b k) (SweepFrom b k) (fun _ => []) D.m (T.rotateD D v l').m [] :=
  LeafRun.of_keep fun _ rep => T.leafReplaysOn_permCopy D.m (D.legs v) l' rep

/-- **A strip on the empty word is a leaf-labelled run of one step without events** (Lemmas 14.7, 14.23 and 14.34). -/
theorem insertRootD_leafRun (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (others : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: others) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m)
    (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) (_ws : WordProgram) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) (fun _ => []) D.m
      (T.insertRootD M D i others b kk e₀).m [] := by
  have new : ∀ e ∈ [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2], e ∉ D.m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact slots.fresh _
  have nd : [sweepName b kk 0, sweepName b kk 1, sweepName b kk 2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, by simp⟩⟩ <;> have := (sweepName_injective b e).2 <;> omega
  have vi : M.vertex i ∈ M.vertexReps := hW.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  have hn := WrittenData.copy_layout T hW vi
  rw [hl] at hn
  have wra : macroWord D.m (D.root i) = [(T.L.strand (M.shore i),false)] :=
    (hW.chains i hi).1 _ (head_mem_linkLegs _ _)
  intro L rep fresh
  refine ⟨T.leafReplaysOn_insertStrip D.m hW.wf (M.shore i) (D.root i) _ _ _ e₀ others _ hn wra new nd empty helen rep
    (fresh _ ⟨kk, 1, le_rfl, rfl⟩) (fresh _ ⟨kk, 2, le_rfl, rfl⟩), fun x hx => ?_⟩
  obtain ⟨k, j, hk, rfl⟩ := hx
  exact fresh _ ⟨k, j, by omega, rfl⟩

/-- **A bundling of a chain carrying old words is a leaf-labelled run of one step** (Theorem 14.10
and Lemmas 14.23 and 14.34). -/
theorem bundleChainD_leafRun (M : LiveMap) (D D' : ClearData) (hW : D.Written T M) (_hW' : D'.Written T M)
    (s : Bool) (root : ℕ) (links : List StripLink) (b kk e₀ : ℕ)
    (hm : D'.m = T.bundleChainStep D.m s root links (sweepName b kk 3) (sweepName b kk 4) e₀)
    (_hold : D'.old = D.old ++ bundleJunctions D.m links (sweepName b kk 3) (sweepName b kk 4) e₀)
    (cw : ChainWords (macroWord D.m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (ysIn : ∀ y ∈ chainYs links, y ∈ D.m.2.1.map Prod.fst) (_ndY : (chainYs links).Nodup)
    (_sub : (linkNodes (T.strip s) root links).Subperm D.m.2.2) (slots : SlotsBelow b kk D.m)
    (_helen : e₀ < D.m.1.length) (ws : WordProgram) (_pre : ∃ more, D.m.1 = ws ++ more) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) (fun _ => []) D.m D'.m
      (bundleEventsD D.m links b kk) := by
  set B := sweepName b kk 3 with hB
  set B' := sweepName b kk 4 with hB'
  have h := NamesOK.of_wellFormed hW.wf
  have BNew : B ∉ D.m.2.1.map Prod.fst := slots.fresh 3
  have B'New : B' ∉ D.m.2.1.map Prod.fst := slots.fresh 4
  have BB' : B ≠ B' := fun e => by have := (sweepName_injective b e).2; omega
  have inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ D.m.2.1.map Prod.fst := fun e he =>
    ysIn e (chainCross_ys links e he)
  have oldCross := chainCross_old cw
  intro L rep fresh
  have ne : ∀ k j, kk + 1 ≤ k → ∀ j', sweepName b k j ≠ sweepName b kk j' := fun k j hk j' e => by
    have := (sweepName_injective b e).1; omega
  obtain ⟨r, off⟩ := T.leafReplaysOn_bundleChainStep D.m h s root links B B' e₀ inCross BNew B'New BB' oldCross
    (fun j => sweepName b kk (5 + j)) (fun a c e => by have := (sweepName_injective b e).2; omega) L rep
    (fun j => fresh _ ⟨kk, _, le_rfl, rfl⟩) (fresh _ ⟨kk, 3, le_rfl, rfl⟩) (fresh _ ⟨kk, 4, le_rfl, rfl⟩)
    (fun j => ⟨slots.fresh _, fun e => by have := (sweepName_injective b e).2; omega,
      fun e => by have := (sweepName_injective b e).2; omega⟩)
  rw [← hm] at r
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨k, j, hk, rfl⟩ := hx
  show replayRecord L (clearEvents (fun e => (macroWord D.m e).length) (fun j => sweepName b kk (5 + j)) links []
    B B') (sweepName b k j) = []
  rw [off _ (ne k j hk 3) (ne k j hk 4) (fun j' => ne k j hk _)]
  exact fresh _ ⟨k, j, by omega, rfl⟩

/-- **A bundling from the root is a leaf-labelled run of one step.** -/
theorem bundleRootD_leafRun (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) (fun _ => []) D.m (T.bundleRootD M D i b kk e₀).m
      (bundleEventsD D.m (D.stem i) b kk) := by
  have BNew := slots.fresh 3
  have B'New := slots.fresh 4
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨-, W', -⟩ := T.bundleRoot_written M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old
    D.root D.stem D.fringe hW hi ne _ _ e₀ BNew B'New BB' empty helen
  exact T.bundleChainD_leafRun M D (T.bundleRootD M D i b kk e₀) hW W' (M.shore i) (D.root i) (D.stem i) b kk e₀ rfl
    rfl (hW.chains i hi)
    (fun y hy => (hW.stem_in hi).1 y (List.mem_append_right _ hy)) (hW.stemYs i hi)
    ((List.sublist_append_left _ _).subperm.trans (hW.bundleLayout hi).symm.subperm) slots helen ws pre

/-- **A bundling from the corner is a leaf-labelled run of one step.** -/
theorem bundleCornerD_leafRun (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = [])
    (helen : e₀ < D.m.1.length) (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) (fun _ => []) D.m (T.bundleCornerD M D i b kk e₀).m
      (bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) := by
  have BNew := slots.fresh 3
  have B'New := slots.fresh 4
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨-, W', -⟩ := T.bundleCorner_written M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old
    D.root D.stem D.fringe hW hi ne _ _ e₀ BNew B'New BB' empty helen
  have hend : linkEnd (D.root i) (D.stem i) = legName (M.name i) := hW.ends i hi
  have cw := revLinks_chainWords (hW.chains i hi)
  rw [hend] at cw
  have ysRev := revLinks_ys (D.root i) (D.stem i)
  have nodesRev := (linkNodes_revLinks (T.strip (M.shore i)) (D.root i) (D.stem i)).1
  rw [hend] at nodesRev
  have sub : (linkNodes (T.strip (M.shore i)) (legName (M.name i)) (revLinks (D.root i) (D.stem i))).Subperm
      D.m.2.2 := by
    rw [nodesRev]
    exact (List.reverse_perm _).subperm.trans
      ((List.sublist_append_left _ _).subperm.trans (hW.bundleLayout hi).symm.subperm)
  exact T.bundleChainD_leafRun M D (T.bundleCornerD M D i b kk e₀) hW W' (M.shore i) (legName (M.name i))
    (revLinks (D.root i) (D.stem i)) b kk e₀ rfl rfl cw (fun y hy => (hW.stem_in hi).1 y (List.mem_append_right _
        (ysRev.subset hy)))
    (ysRev.nodup_iff.mpr (hW.stemYs i hi)) sub slots helen ws pre

/-- **A clearing through a COPY node is a leaf-labelled run of one step** (Lemma 14.7, Theorem 14.10
and Lemmas 14.23 and 14.34): its
events write the moved chain and the auxiliary ribbons in the slots of the step. -/
theorem clearRootD_leafRun (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ds : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: ds.map D.root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (dsne : ds ≠ [])
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (ws : WordProgram) (_pre : ∃ more, D.m.1 = ws ++ more) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) (fun _ => []) D.m
      (T.clearRootD M D i ds b kk e₀).m (clearStepEvents D.m b kk (ds.map D.root) (D.stem i)) := by
  by_cases hs : D.stem i = []
  · have e : T.clearRootD M D i ds b kk e₀ = D := by simp [clearRootD, hs]
    have ev : clearStepEvents D.m b kk (ds.map D.root) (D.stem i) = [] := by simp [clearStepEvents, hs]
    rw [e, ev]
    exact (LeafRun.refl _ _ D.m).weaken (fun x hx => hx) (fun x hx => sweepFrom_mono (Nat.le_succ kk) hx)
  set ts := clearChain b kk (ds.map D.root) 0 with hts
  have dmne : ds.map D.root ≠ [] := by simpa using dsne
  have sc := stepChain_clearChain b kk (ds.map D.root) dmne
  obtain ⟨tsne, tsFst, outNe, apartB, ndts, tsNames, jo, hjo⟩ := clearChain_props b kk (ds.map D.root) dmne
  have BNew := slots.fresh 0
  have B'New : chainOut (sweepName b kk 0) ts ∉ D.m.2.1.map Prod.fst := by rw [hjo]; exact slots.fresh jo
  have tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ D.m.2.1.map Prod.fst ∧ x ≠ sweepName b kk 0 ∧
      x ≠ chainOut (sweepName b kk 0) ts := by
    intro x hx
    obtain ⟨j, hj⟩ := tsNames x hx
    exact ⟨by rw [hj]; exact slots.fresh j, (apartB x hx).1, (apartB x hx).2⟩
  have C := T.clearRoot_written M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
    D.fringe hW hi ds hl hds hs ts tsne tsFst (sweepName b kk 0) _ e₀ rfl BNew B'New (Ne.symm outNe) tsFresh ndts empty
    helen
  obtain ⟨-, -, -, -, -, -, -, X, hn, nd, -⟩ := C
  have cw := hW.chains i hi
  intro L rep fresh
  have ev : clearStepEvents D.m b kk (ds.map D.root) (D.stem i) = clearEvents (fun e => (macroWord D.m e).length)
      (clearAux b kk (ds.map D.root)) (D.stem i) ts (sweepName b kk 0) (chainOut (sweepName b kk 0) ts) :=
    ite_eq_right hs
  rw [ev]
  obtain ⟨r, off⟩ := T.leafClearChainGen_replays D.m hW.wf (M.shore i) (D.root i) (ds.map D.root) (D.stem i) X b kk
    e₀ hs ts sc hn nd cw slots (clearAux b kk (ds.map D.root)) (clearAux_injective b kk _) (fun j => ⟨_, rfl⟩)
    (clearAux_apart_chain b kk _) L rep (fun j => fresh _ ⟨kk, j, le_rfl, rfl⟩)
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [clearRootD, hs, ↓reduceIte]
    exact r
  · obtain ⟨k, j, hk, rfl⟩ := hx
    exact (off _ fun j' e => by have := (sweepName_injective b e).1; omega).trans (fresh _ ⟨k, j, by omega, rfl⟩)

/-- **A corner pass is a leaf-labelled run of one step** (Lemma 14.7, Theorem 14.10 and Lemmas 14.23 and 14.34): its
events write the
bundles and the renamed old ribbons of the passed leaves in the slots of the step. -/
theorem clearPassD_leafRun (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (b kk e₀ : ℕ) (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (ws : WordProgram) (_pre : ∃ more, D.m.1 = ws ++ more) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 1)) (fun _ => []) D.m (T.clearPassD M D i b kk e₀).m
      (passEventsD D i b kk) := by
  by_cases hfs : D.fringe i = []
  · have e : T.clearPassD M D i b kk e₀ = D := by simp [clearPassD, hfs]
    have ev : passEventsD D i b kk = [] := by simp [passEventsD, hfs]
    rw [e, ev]
    exact (LeafRun.refl _ _ D.m).weaken (fun x hx => hx) (fun x hx => sweepFrom_mono (Nat.le_succ kk) hx)
  simp only [clearPassD, passEventsD, hfs, ↓reduceIte]
  set olds := (D.fringe i).flatMap leafOld with holds
  set σ := passName b kk 3 olds with hσ
  have ndOlds : olds.Nodup := (List.nodup_flatMap.mp hW.leafOlds).1 i hi
  obtain ⟨freshNew, ndFresh⟩ := passFresh_slots slots ndOlds
  have C := T.leafPassCorner_written M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root
    D.stem D.fringe hW hi hfs σ (sweepName b kk 0) (sweepName b kk 1) (sweepName b kk 2) e₀ freshNew ndFresh empty helen
  obtain ⟨-, -, -, -, -, -, -, -, replay, -⟩ := C
  have inj : ∀ {a c d e : ℕ}, sweepName b a c = sweepName b d e → a = d ∧ c = e := fun h => sweepName_injective b h
  have σlt : ∀ e ∈ olds, olds.idxOf e < olds.length := fun e he => List.idxOf_lt_length_of_mem he
  intro L rep fresh
  obtain ⟨r, off⟩ := replay (fun j => sweepName b kk (3 + olds.length + j))
    (fun a c e => by have := (inj e).2; omega) L rep (fun j => fresh _ ⟨kk, _, le_rfl, rfl⟩)
    (fresh _ ⟨kk, 1, le_rfl, rfl⟩) (fresh _ ⟨kk, 2, le_rfl, rfl⟩)
    (fun e _ => fresh _ ⟨kk, 3 + olds.idxOf e, le_rfl, rfl⟩)
    (fun j => ⟨slots.fresh _, fun e => by have := (inj e).2; omega, fun e => by have := (inj e).2; omega,
      fun e he h => by have := (inj h).2; have := σlt e he; omega⟩)
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨k, j, hk, rfl⟩ := hx
  have ne : ∀ j', sweepName b k j ≠ sweepName b kk j' := fun j' e => by have := (inj e).1; omega
  have notσ : sweepName b k j ∉ olds.map σ := fun hσ' => by
    obtain ⟨e, -, h'⟩ := List.mem_map.mp hσ'
    exact ne _ h'.symm
  exact (off _ (ne 1) (ne 2) notσ fun j' h' => ne _ h').trans (fresh _ ⟨k, j, by omega, rfl⟩)

end ReplayTable

end SymPlGH.Record.Direct
