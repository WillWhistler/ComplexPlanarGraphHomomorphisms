module

public import SymPlGH.Even.Direct.CloseCarries
public import SymPlGH.Even.Direct.MergeRegionLabels
public import SymPlGH.Even.Direct.Tag1PrepareCarries
public import SymPlGH.Even.Direct.ShapeLabelReplay
public import SymPlGH.Even.Direct.Bigon.BigonTag1Shape

/-!
# The black bigon move carries the label invariants

Lemmas 14.9 and 14.23. After the preparation and the sweep, the
closing of the face and the two merges carry the label invariants and keep the replay facts
(`ReplayTable.tag1_closeCarries`). From the replay facts of a state that writes the live map (`Shape.labelReplay`), the
preparation (`tag1_prepareCarries`), the sweep (`sweep_carries`) and the closing carry the label invariants, along the
record of the move split at its stages: the state after the black bigon move has the label components and the strip
labels of the state before it (`ReplayTable.tag1State_labels`). The same derivation carries the owner labels: the
state after the move has the owner labels of the state before it on a state whose strips carry equal replays
(`ReplayTable.tag1State_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A well-formed record with the events of three stages appended is well formed after each stage. -/
theorem wiringWellFormed_stages {w P S C C' : List WiringEvent} (h : WiringWellFormed (w ++ (((P ++ S) ++ C) ++ C'))) :
    WiringWellFormed (w ++ P) ∧ WiringWellFormed ((w ++ P) ++ S) ∧ WiringWellFormed (((w ++ P) ++ S) ++ (C ++ C')) := by
  have h' : WiringWellFormed (((w ++ P) ++ S) ++ (C ++ C')) := by simpa only [List.append_assoc] using h
  exact ⟨wiringWellFormed_of_append_left (wiringWellFormed_of_append_left h'), wiringWellFormed_of_append_left h', h'⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The closing of the face and the two merges of the black bigon move carry the labels and the owner labels and
keep the replay facts** (for Lemma 14.13): from a state whose drawing is the end of the sweep that the
preparation reaches, with labelled letters empty on the names of the steps from `8 + 2n` on. -/
theorem tag1_closeCarriesOwners (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X)
    (st : MacroState) (SE : List WiringEvent) :
    let bx := M.rotBefore (M.pair (M.face d))
    let ay := M.rot (M.rot (M.face d))
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    let hx := ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn bx,sweepName b 0 3])).2.headD (0,false)).1
    let cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn ay,sweepName b 0 4])
    let hy := (cy.2.headD (0,false)).1
    let hy' := ((cy.2.drop 1).headD (0,false)).1
    let CE := clearStepEvents mS b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)] ++
      clearStepEvents (T.clearOpt mS (!se) E.2.1.n [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]
        (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0) (sweepName b (8 + 2 * n) 0)
        (chainOut (sweepName b (8 + 2 * n) 0) (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0))
        m.1.length) b (8 + 2 * n + 1) (E.1.r :: E.1.others) [(E.1.y₁,E.1.y₂,E.1.ℓ,false)]
    WiringWellFormed ((st.afterMove mS SE).wiring ++ CE) →
    ∀ {L : ℕ → LabelledWord}, LabelReplay T (st.afterMove mS SE) L →
      (∀ k' j, 8 + 2 * n ≤ k' → L (sweepName b k' j) = []) →
      (CarriesLabels T listOne tsrc (st.afterMove mS SE) ((st.afterMove mS SE).afterMove
        ((mC.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]).mergeRegion
          [copyNode T.L [hy,hy']] [] [(hy,hy')]) CE) ∧
      LabelReplay T ((st.afterMove mS SE).afterMove
        ((mC.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]).mergeRegion
          [copyNode T.L [hy,hy']] [] [(hy,hy')]) CE) (replayRecord L CE)) ∧
      CarriesOwners T listOne tsrc (st.afterMove mS SE) ((st.afterMove mS SE).afterMove
        ((mC.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]).mergeRegion
          [copyNode T.L [hy,hy']] [] [(hy,hy')]) CE) := by
  intro bx ay se U V fs vIn n E mS mC hx cy hy hy' CE rec L lr emptyL
  obtain ⟨X',Sf,-,ndOU,ndOV,wOU,wOV⟩ :=
    T.tag1Close_inputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  -- the closing of the face
  obtain ⟨⟨c₁,lr₁⟩,o₁⟩ := T.closeFace_carriesOwners listOne tsrc (st.afterMove mS SE) se E.1 E.2.1 (hostIn (M.face d))
    E.2.2 b m.1.length (8 + 2 * n) X' Sf mates ndOU ndOV wOU wOV rec lr emptyL
  -- the two merges
  obtain ⟨-,-,wx,w₁,wy,w₂,a₁,a₂,a₃,a₄⟩ :=
    T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨⟨c₂,lr₂⟩,o₂⟩ := T.mergeHostCopy_carriesOwners listOne tsrc ((st.afterMove mS SE).afterMove mC CE) hx
    (sweepName b 0 3) a₁ wx w₁ lr₁
  have wy' : macroWord (mC.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]) hy =
      [(T.L.host,false)] := by
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ (by simp)
      (by simp only [List.map_cons,List.map_nil,List.mem_singleton]; exact a₃)]
    exact wy
  have w₂' : macroWord (mC.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]) hy' =
      [(T.L.host,false)] := by
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ (by simp)
      (by simp only [List.map_cons,List.map_nil,List.mem_singleton]; exact a₄)]
    exact w₂
  obtain ⟨⟨c₃,lr₃⟩,o₃⟩ := T.mergeHostCopy_carriesOwners listOne tsrc (((st.afterMove mS SE).afterMove mC CE).afterMove
    (mC.mergeRegion [copyNode T.L [hx,sweepName b 0 3]] [] [(hx,sweepName b 0 3)]) []) hy hy' a₂ wy' w₂' lr₂
  exact ⟨⟨((c₁.trans c₂).trans c₃).of_eq (by
      simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]),
    lr₃.of_eq (by simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil])⟩,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ o₁ o₂) o₃).of_eq (by
      simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil])⟩

/-- **The black bigon move carries the label invariants and the owner labels** (for Lemma 14.13): on a
state that writes the live map at a black bigon, the state after the move has the label components, the strip labels
and the owner labels whenever the state before it has them. -/
theorem tag1State_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    CarriesLabels T listOne tsrc s (T.tag1State M hostIn legs root stem fringe d s) ∧
      CarriesOwners T listOne tsrc s (T.tag1State M hostIn legs root stem fringe d s) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  obtain ⟨Wh,-,-,lr,emptyAbove⟩ := shape.labelReplay
  have emptyL : ∀ k j, replayRecord (entranceLabel Wh) s.wiring (sweepName s.freshBase k j) = [] :=
    fun k j => emptyAbove _ (sweepName_ge _ k j)
  have recAll : WiringWellFormed (s.wiring ++ T.tag1Events M hostIn legs root stem fringe d s.freshBase s.1) :=
    (T.tag1State_recordAll entrance M s hostIn legs physical old root stem fringe shape W d bb mates hrx hry).1
  obtain ⟨recP,recS,recC⟩ := wiringWellFormed_stages recAll
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb mates
    hrx hry
  have opp₈ := T.tag1Prepare_opposite M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb mates hrx
    hry shape.opposite
  -- the preparation
  obtain ⟨⟨c₁,lr₁,e₁⟩,o₁⟩ := T.tag1_prepareCarriesOwners listOne tsrc M s hostIn legs physical old root stem fringe W d
    bb s.freshBase hb mates hrx hry shape.opposite lr emptyL recP
  -- the sweep
  obtain ⟨⟨c₂,lr₂⟩,o₂⟩ := T.sweep_carriesOwners listOne tsrc (M.shore (M.face d)) s.freshBase s.1.1.length mates
    (tag1Interval M hostIn fringe d s.freshBase).length 8 (tag1Interval M hostIn fringe d s.freshBase)
    (s.afterMove (T.tag1Prepare M hostIn legs root stem fringe d s.freshBase s.1) _)
    (tag1SideY M legs root stem d s.freshBase) (tag1SideX M legs root stem fringe d s.freshBase) (hostIn (M.face d))
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl St opp₈ recS _ lr₁
    fun k' j h => e₁ k' j (by omega)
  obtain ⟨-,offS⟩ := T.sweep_replays (M.shore (M.face d)) s.freshBase s.1.1.length mates
    (tag1Interval M hostIn fringe d s.freshBase).length 8 (tag1Interval M hostIn fringe d s.freshBase) _
    (tag1SideY M legs root stem d s.freshBase) (tag1SideX M legs root stem fringe d s.freshBase) (hostIn (M.face d))
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl St _ lr₁.replays
    fun k' j h => e₁ k' j (by omega)
  -- the closing and the merges
  obtain ⟨⟨c₃,lr₃⟩,o₃⟩ := T.tag1_closeCarriesOwners listOne tsrc M s.1 hostIn legs physical old root stem fringe W d bb
    s.freshBase hb mates hrx hry X St (s.afterMove (T.tag1Prepare M hostIn legs root stem fringe d s.freshBase s.1) _)
    _ recC lr₂ fun k' j h =>
      (offS _ fun k'' j' h₁ h₂ e => by have := (sweepName_injective s.freshBase e).1; omega).trans
        (e₁ k' j (by omega))
  refine ⟨((c₁.trans c₂).trans c₃).of_eq ?e,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ o₁ o₂) o₃).of_eq ?e⟩
  unfold tag1State tag1Write tag1Events
  simp only [MacroState.afterMove_afterMove, List.append_assoc]

end ReplayTable

end SymPlGH.Record.Direct
