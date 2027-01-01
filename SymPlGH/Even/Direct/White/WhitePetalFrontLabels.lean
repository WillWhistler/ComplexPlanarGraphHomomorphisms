module

public import SymPlGH.Even.Direct.White.WhitePetalConnectLabels
public import SymPlGH.Even.Direct.White.WhitePetalShapeHyps
public import SymPlGH.Even.Direct.White.WhitePetalShapeLoop

/-!
# The labels through the front of the move of a white petal

Lemmas 14.11 and 14.34. The front of
a white petal (`ReplayTable.petalFront`) contracts the stem of the corner of the leaf and makes the connection of the
petal. The contraction carries the labels on states whose strips carry equal replays (`mergeStem_carriesOwners`), so
the front does, with the owner labels, and keeps the replay facts (`ReplayTable.PetalFrontHyps.labelStep`). On a
written state the swept front of the move appends the empty word, lists the hub COPY node from the root of the hub
corner and makes the front, its events those of the connection read off the drawing after the contraction
(`ReplayTable.tag4FrontEvents`); so it carries the labels on states whose strips carry equal replays, and the owner
labels (`ReplayTable.tag4Swept_labelStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The front of a petal carries the labels on states whose strips carry equal replays, and the owner labels, and
keeps the replay facts** (Lemmas 14.11 and 14.34), named at the steps `0` to `2` of a base above every ribbon
of the drawing: the contraction of the stem of the corner of the leaf, then the connection, its events read off the
contracted drawing. -/
theorem PetalFrontHyps.labelStep {st : MacroState} {s : Bool} {rv : ℕ} {Lv : List StripLink} {av bv rx : ℕ}
    {Lx : List StripLink} {ax hx : ℕ} {fx fv : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink}
    {hb : ℕ} {σ : ℕ → ℕ} {b e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalFrontHyps st.1 s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0) (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0))
      e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters st.1)
    (below : ∀ e ∈ st.1.2.1.map Prod.fst, e < b) (σname : ∀ e, ∃ j, σ e = sweepName b 0 j)
    (rec : WiringWellFormed (st.wiring ++ T.petalConnectEvents
      (st.1.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv)) s rx Lx ax hx
      (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx)
      Ob Lb σ b e₀))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.petalFront st.1 s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀) (T.petalConnectEvents
          (st.1.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv)) s rx Lx ax hx
          (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx)
          Ob Lb σ b e₀)) ∧
      LabelReplay T (st.afterMove (T.petalFront st.1 s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀) (T.petalConnectEvents
          (st.1.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv)) s rx Lx ax hx
          (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx)
          Ob Lb σ b e₀))
        (replayRecord L (T.petalConnectEvents
          (st.1.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv)) s rx Lx ax hx
          (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx)
          Ob Lb σ b e₀))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.petalFront st.1 s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0)
        (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀) (T.petalConnectEvents
          (st.1.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv)) s rx Lx ax hx
          (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx)
          Ob Lb σ b e₀)) := by
  set mz := st.1.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv) with hmz
  have hM := T.mergeStem_carriesOwners listOne tsrc st H.wf (!s) rv av bv Lv _ H.hn H.ndv H.cwv H.wav H.wbv lr
  obtain ⟨⟨c₁, lr₁⟩, o₁⟩ := hM
  have HC := H.connect.2.2
  have opp₁ : OldOpposite T.oldLetters mz :=
    mergeStem_opposite T st.1 H.wf (!s) rv av bv Lv _ H.hn H.ndv H.cwv H.wav opp
  have below₁ : ∀ e ∈ mz.2.1.map Prod.fst, e < b := fun e he =>
    below e ((Macro.mem_names_mergeRegion _ _ _ _ e).mp he).1
  have rec₁ : WiringWellFormed ((st.afterMove mz []).wiring ++ T.petalConnectEvents mz s rx Lx ax hx
      (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx)
      Ob Lb σ b e₀) := by
    rw [MacroState.wiring_afterMove, List.append_nil]
    exact rec
  have hC := PetalConnectHyps.labelStep T listOne tsrc (st := st.afterMove mz []) HC mates opp₁ below₁ σname rec₁ lr₁
    emptyL
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := hC
  have e := MacroState.afterMove_afterMove st mz (T.petalConnect mz s rx Lx ax hx
    (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv)))) (mergeRename (stemPairs av bv Lv) bx) rb
    Ob Lb hb σ (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ob 0) (sweepName b 2 0)
    (chainOut (sweepName b 2 0) (clearChain b 2 Ob 0)) e₀) []
    (T.petalConnectEvents mz s rx Lx ax hx (fx ++ fv.map (FringeLeaf.renameAll (mergeRename (stemPairs av bv Lv))))
      (mergeRename (stemPairs av bv Lv) bx) Ob Lb σ b e₀)
  rw [List.nil_append] at e
  exact ⟨⟨(c₁.trans c₂.on).of_eq e, lr₂.of_eq e⟩, (CarriesOwners.trans_on c₁ o₁ o₂).of_eq e⟩

/-- **The events of the front of the move of a white petal** (for Lemma 14.13): those of the
connection, read off the drawing
after the contraction of the stem of the corner of the leaf. -/
def tag4FrontEvents (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : List WiringEvent :=
  T.petalConnectEvents (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
    (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
    (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
      (hostIn (M.face (M.rot d))))
    ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail) (stem (M.face (M.rot d)))
    (tag4Rename M fringe d base) base m.1.length

/-- **The swept front of the move of a white petal carries the labels on states whose strips carry equal replays, and
the owner labels, and keeps the replay facts** (for Lemma 14.13): on a written state, named above
its fresh base: the empty word, the listing of the hub COPY node from the root of the hub corner and the front, on
replay facts whose labelled letters are empty on the names of the move. -/
theorem tag4Swept_labelStep {R : RouteTyping} (P : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (opp : OldOpposite T.oldLetters s.1) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (rec : WiringWellFormed (s.wiring ++ T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1))
    {L : ℕ → LabelledWord} (lr : LabelReplay T s L) (emptyL : ∀ k j, L (sweepName s.freshBase k j) = []) :
    (CarriesLabelsOn T listOne tsrc s (s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1)) ∧
      LabelReplay T (s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1))
        (replayRecord L (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1))) ∧
      CarriesOwners T listOne tsrc s (s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1)) := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have recS : WiringWellFormed s.wiring := wiringWellFormed_of_append_left rec
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have hFr := T.tag4Swept_fresh M s.1 hostIn legs physical old root stem fringe W d w hub s.freshBase hbase
  obtain ⟨fresh,freshOut,-⟩ := hFr
  have hFH := T.tag4Front_hyps R P M s.1 hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d s.freshBase) (sweepName s.freshBase 0 0) (sweepName s.freshBase 0 1)
    (sweepName s.freshBase 0 2) (tag4Chain M legs root d s.freshBase) (sweepName s.freshBase 2 0)
    (chainOut (sweepName s.freshBase 2 0) (tag4Chain M legs root d s.freshBase)) fresh freshOut
    (clearChain_fst s.freshBase 2 _ 0) rfl
  obtain ⟨-,-,-,-,names₁,-,HF⟩ := hFH
  set b := M.face (M.rot d) with hb
  set Ob := (rotateAt (root b) (legs (M.vertex b))).tail with hOb
  set m₀ := s.1.extendWords [.empty] with hm₀
  set m₁ := T.permCopy m₀ (legs (M.vertex b)) (root b :: Ob) with hm₁
  -- the empty word
  have hA := T.extendWords_carries listOne tsrc s [.empty] recS W.wf lr
  obtain ⟨c₁, lr₁⟩ := hA
  have o₁ : CarriesOwners T listOne tsrc s (s.afterMove m₀ []) := fun _ hs =>
    T.extendWords_owners listOne tsrc s [.empty] recS W.wf hs
  -- the listing of the hub COPY node from the root of the hub corner
  have wf₀ : m₀.WellFormed := s.1.wellFormed_extendWords W.wf _
  have rec₀ : WiringWellFormed (s.afterMove m₀ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using recS
  have rbIn : root b ∈ legs (M.vertex b) := by
    have p := W.copyLegs (M.vertex b) (col.vertex_mem_reps _ blt)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨bB,by simp⟩))
  have permHub : (legs (M.vertex b)).Perm (root b :: Ob) := perm_cons_rotateAt_tail rbIn
  have mem₀ : copyNode T.L (legs (M.vertex b)) ∈ m₀.2.2 :=
    W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨M.vertex b, col.vertex_mem_reps b blt, rfl⟩)))))
  have phys₀ : ∀ e ∈ legs (M.vertex b), ∀ a ∈ macroWord m₀ e, a.1 ∉ T.oldLetters := fun e he a ha => by
    rw [macroWord_extendEmpty s.1 W.wf e, W.copy_leg_word bB e he, List.mem_singleton] at ha
    rw [ha]
    exact T.strand_not_old _
  have hB := T.permCopy_carries listOne tsrc (s.afterMove m₀ []) (legs (M.vertex b)) (root b :: Ob) permHub rec₀ wf₀
    (m₀.2.2.erase (copyNode T.L (legs (M.vertex b)))) (List.perm_cons_erase mem₀) phys₀ lr₁
  obtain ⟨c₂, lr₂⟩ := hB
  have o₂ : CarriesOwners T listOne tsrc (s.afterMove m₀ []) ((s.afterMove m₀ []).afterMove m₁ []) := fun _ hs =>
    T.permCopy_owners listOne tsrc (s.afterMove m₀ []) (legs (M.vertex b)) (root b :: Ob) permHub rec₀ wf₀
      (m₀.2.2.erase (copyNode T.L (legs (M.vertex b)))) (List.perm_cons_erase mem₀) phys₀ hs
  -- the front
  have opp₀ : OldOpposite T.oldLetters m₀ := OldOpposite.extendWords (m := s.1) opp (NamesOK.of_wellFormed W.wf) _
  have opp₁ : OldOpposite T.oldLetters m₁ := T.oldOpposite_permCopy m₀ opp₀ (legs (M.vertex b)) (root b :: Ob)
    (List.singleton_sublist.mpr mem₀).subperm fun x hx => permHub.subset hx
  have below₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < s.freshBase := by
    rw [names₁]
    exact hbase
  have σname : ∀ e, ∃ j, tag4Rename M fringe d s.freshBase e = sweepName s.freshBase 0 j := fun e => ⟨_, rfl⟩
  have rec₁ : WiringWellFormed (((s.afterMove m₀ []).afterMove m₁ []).wiring ++
      T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using rec
  have hF := PetalFrontHyps.labelStep T listOne tsrc (st := (s.afterMove m₀ []).afterMove m₁ []) HF T.matesOn_old
    opp₁ below₁ σname rec₁ lr₂ emptyL
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := hF
  have e : ((s.afterMove m₀ []).afterMove m₁ []).afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d
      s.freshBase s.1) (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1) =
      s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
    rw [MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, List.nil_append, List.nil_append]
  exact ⟨⟨((c₁.trans c₂).on.trans c₃).of_eq e, lr₃.of_eq e⟩,
    (CarriesOwners.trans_on (c₁.trans c₂).on (CarriesOwners.trans c₁ o₁ o₂) o₃).of_eq e⟩

end ReplayTable

end SymPlGH.Record.Direct
