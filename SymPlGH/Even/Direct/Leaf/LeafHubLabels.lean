module

public import SymPlGH.Even.Direct.Leaf.LeafHubPrepCarries
public import SymPlGH.Even.Direct.Leaf.LeafHubSweepCarries
public import SymPlGH.Even.Direct.Leaf.LeafHubCloseCarries
public import SymPlGH.Even.Direct.Leaf.LeafHubShape
public import SymPlGH.Even.Direct.Tag1StateLabels

/-!
# The black leaf petal with a hub of degree at least three carries the label invariants

Lemmas 14.9, 14.23 and 14.34. From the replay facts of a
state that writes the live map (`Shape.labelReplay`), the preparation (`ReplayTable.tag2_prepareCarriesOwners`), the
sweep (`ReplayTable.sweep2_carriesOwners`), the closing (`ReplayTable.close2_carriesOwners`,
`ReplayTable.closeBare_carriesOwners`) and the merge of the two-leg COPY node of the bare corner of the hub carry the
labels on states whose strips carry equal replays and the owner labels, along the record of the move split at its
stages (`ReplayTable.tag2Write_carriesOwners`, `ReplayTable.tag2WriteBare_carriesOwners`); so does the state after the
move (`ReplayTable.tag2StateHub_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The writer of the black leaf petal with grafts carries the labels on states whose strips carry equal replays and
the owner labels** (Lemmas 14.9, 14.23 and 14.34): the preparation, the sweep, the closing of the face and the merge of
the two-leg COPY node of the bare corner of the hub, from replay facts whose labelled letters are empty on the names
of the move. -/
theorem tag2Write_carriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d))
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = [])
    (rec : WiringWellFormed (st.wiring ++ T.tag2Events M hostIn legs root stem fringe d b st.1)) :
    CarriesLabelsOn T listOne tsrc st (st.afterMove (T.tag2Write M hostIn legs root stem fringe d b st.1)
        (T.tag2Events M hostIn legs root stem fringe d b st.1)) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.tag2Write M hostIn legs root stem fringe d b st.1)
        (T.tag2Events M hostIn legs root stem fringe d b st.1)) := by
  -- the record at its stages
  have rec' := rec
  unfold tag2Events tag2SweptEvents at rec'
  dsimp only at rec'
  obtain ⟨recP, recS, recC⟩ := wiringWellFormed_stages rec'
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
    b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b st.1 with hm₈
  set PE := T.tag2PrepEvents M hostIn legs root stem fringe d b st.1 with hPE
  set mS := T.sweep2 se b st.1.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set SE := T.sweepEvents2 se b st.1.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hSE
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) st.1.1.length with hmC
  set hy := sweepTrackName2 se b n 8 fs U V (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := sweepTrackName2 se b n 8 fs U V U.bin with hhy'
  -- the preparation
  obtain ⟨⟨c₁, lr₁, e₁⟩, o₁⟩ := T.tag2_prepareCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe
    W d bl hub b hb mates hry opp lr emptyL recP
  -- the sweep
  obtain ⟨-, X, St⟩ := T.tag2Prepare_state M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have F₁ := T.tag2Prepare_facts M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have pre₈ : ∃ more, m₈.1 = st.1.1 ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T ⟨[],(List.append_nil _).symm⟩
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := T.sweep2_carriesOwners listOne tsrc se b st.1.1.length mates n 8 fs (st.afterMove m₈ PE) U
    V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn X le_rfl St (F₁.opposite opp) recS _ lr₁
    (fun k' j h => e₁ k' j (by omega))
  have F₂ := T.sweep2_facts se b st.1.1.length mates st.1.1 n 8 fs m₈ U V (hostIn (M.face d))
    (hostName (M.name (M.face d))) vIn X le_rfl St pre₈
  obtain ⟨-, offS⟩ := F₂.replays _ lr₁.replays (fun x ⟨k', j, h, hk⟩ => by rw [h]; exact e₁ k' j (by omega))
  -- the closing of the face
  have K := T.tag2Close_keep M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  have D := T.tag2Merge_data M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  dsimp only at K D
  obtain ⟨X', Sf, -, -, -, ndOU, ndOV, oneV, wOU⟩ := K
  obtain ⟨-, wy, w₂, a₂⟩ := D
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := T.close2_carriesOwners listOne tsrc ((st.afterMove m₈ PE).afterMove mS SE) se E.1 E.2.1
    (hostIn (M.face d)) E.2.2 b st.1.1.length (8 + 2 * n) X' Sf mates ndOU ndOV oneV wOU recC lr₂
    (fun k' j hk => offS _ ⟨k', j, rfl, hk⟩)
  -- the merge of the two-leg COPY node of the bare corner of the hub
  obtain ⟨⟨c₄, -⟩, o₄⟩ := T.mergeHostCopy_carriesOwners listOne tsrc
    (((st.afterMove m₈ PE).afterMove mS SE).afterMove mC _) hy hy' a₂ wy w₂ lr₃
  refine ⟨(((c₁.trans c₂.on).trans c₃.on).trans c₄.on).of_eq ?_,
    (CarriesOwners.trans_on ((c₁.trans c₂.on).trans c₃.on)
      (CarriesOwners.trans_on (c₁.trans c₂.on) (CarriesOwners.trans_on c₁ o₁ o₂) o₃) o₄).of_eq ?_⟩ <;>
  · simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]
    unfold tag2Write tag2Events tag2SweptEvents
    simp only [List.append_assoc]
    rfl

/-- **The writer of the black leaf petal without grafts carries the labels on states whose strips carry equal replays
and the owner labels** (Lemmas 14.9, 14.23 and 14.34): as `tag2Write_carriesOwners`, when every leaf of the interval
has the shore of the hub; the closing merges the endpoint of degree two into the host identity. -/
theorem tag2WriteBare_carriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d))
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = [])
    (rec : WiringWellFormed (st.wiring ++ T.tag2EventsBare M hostIn legs root stem fringe d b st.1)) :
    CarriesLabelsOn T listOne tsrc st (st.afterMove (T.tag2WriteBare M hostIn legs root stem fringe d b st.1)
        (T.tag2EventsBare M hostIn legs root stem fringe d b st.1)) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.tag2WriteBare M hostIn legs root stem fringe d b st.1)
        (T.tag2EventsBare M hostIn legs root stem fringe d b st.1)) := by
  -- the record at its stages
  have rec' := rec
  unfold tag2EventsBare tag2SweptEvents at rec'
  dsimp only at rec'
  rw [← List.append_assoc, ← List.append_assoc] at rec'
  have recS := wiringWellFormed_of_append_left rec'
  have recP := wiringWellFormed_of_append_left recS
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
    b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b st.1 with hm₈
  set PE := T.tag2PrepEvents M hostIn legs root stem fringe d b st.1 with hPE
  set mS := T.sweep2 se b st.1.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set SE := T.sweepEvents2 se b st.1.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hSE
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) st.1.1.length with hmC
  set hy := sweepTrackName2 se b n 8 fs U V (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := sweepTrackName2 se b n 8 fs U V U.bin with hhy'
  -- the preparation
  obtain ⟨⟨c₁, lr₁, e₁⟩, o₁⟩ := T.tag2_prepareCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe
    W d bl hub b hb mates hry opp lr emptyL recP
  -- the sweep
  obtain ⟨-, X, St⟩ := T.tag2Prepare_state M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have F₁ := T.tag2Prepare_facts M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have pre₈ : ∃ more, m₈.1 = st.1.1 ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T ⟨[],(List.append_nil _).symm⟩
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := T.sweep2_carriesOwners listOne tsrc se b st.1.1.length mates n 8 fs (st.afterMove m₈ PE) U
    V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn X le_rfl St (F₁.opposite opp) recS _ lr₁
    (fun k' j h => e₁ k' j (by omega))
  have F₂ := T.sweep2_facts se b st.1.1.length mates st.1.1 n 8 fs m₈ U V (hostIn (M.face d))
    (hostName (M.name (M.face d))) vIn X le_rfl St pre₈
  obtain ⟨-, offS⟩ := F₂.replays _ lr₁.replays (fun x ⟨k', j, h, hk⟩ => by rw [h]; exact e₁ k' j (by omega))
  -- the closing without grafts
  have Dm := T.tag2BareMerge_data M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare
  have D := T.tag2BareClose_data M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare X St
  dsimp only at Dm D
  obtain ⟨-,wy,w₂,a₂⟩ := Dm
  obtain ⟨X',Sf,-,eV,-,-,-,-,-⟩ := D
  have Ys := T.tag2_yStage M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at Ys
  obtain ⟨-,-,-,-,-,words₈,-,-,-,-,othNd,-,-,-⟩ := Ys
  obtain ⟨-,er,-,eo,-,-,-,-⟩ := sweepEnd2_sides se b n 8 fs U V vIn
  have frame := T.sweep2_frame se b st.1.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have C := St.core
  have oIn : ∀ o ∈ U.others, o ∈ m₈.2.1.map Prod.fst := fun o ho => C.othersIn T o (List.mem_append_left _ ho)
  have oF : ∀ o ∈ U.others, macroWord mS o = macroWord m₈ o := fun o ho =>
    (frame o (oIn o ho) (C.others o (List.mem_append_left _ ho))).2
  have ndOU : (E.1.r :: E.1.others).Nodup := by
    rw [er,eo]
    refine List.nodup_cons.mpr ⟨fun h => C.others _ (List.mem_append_left _ h) (by simp [coreNames,hU]),othNd⟩
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [oF o ho]
    exact words₈ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))
  have bareV : E.2.1.others = [] := by rw [eV]; rfl
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := T.closeBare_carriesOwners listOne tsrc ((st.afterMove m₈ PE).afterMove mS SE) se E.1 E.2.1
    (hostIn (M.face d)) E.2.2 b st.1.1.length (8 + 2 * n) X' Sf mates ndOU bareV wOU rec' lr₂
    (fun k' j hk => offS _ ⟨k', j, rfl, hk⟩)
  -- the merge of the two-leg COPY node of the bare corner of the hub
  obtain ⟨⟨c₄, -⟩, o₄⟩ := T.mergeHostCopy_carriesOwners listOne tsrc
    (((st.afterMove m₈ PE).afterMove mS SE).afterMove mC _) hy hy' a₂ wy w₂ lr₃
  refine ⟨(((c₁.trans c₂.on).trans c₃).trans c₄.on).of_eq ?_,
    (CarriesOwners.trans_on ((c₁.trans c₂.on).trans c₃)
      (CarriesOwners.trans_on (c₁.trans c₂.on) (CarriesOwners.trans_on c₁ o₁ o₂) o₃) o₄).of_eq ?_⟩ <;>
  · simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]
    unfold tag2WriteBare tag2EventsBare tag2SweptEvents
    simp only [List.append_assoc]
    rfl

/-- **The black leaf petal with a hub of degree at least three carries the labels on states whose strips carry equal
replays and the owner labels** (Lemmas 14.9, 14.23 and 14.34): on a state that writes the live map at a black leaf
petal whose hub has degree at least three, the state after the move has the label components and the owner labels
whenever the state before it has them and its strips carry equal replays. -/
theorem tag2StateHub_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    CarriesLabelsOn T listOne tsrc s (T.tag2StateHub M hostIn legs root stem fringe d s) ∧
      CarriesOwners T listOne tsrc s (T.tag2StateHub M hostIn legs root stem fringe d s) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  obtain ⟨Wh, -, -, lr, emptyAbove⟩ := shape.labelReplay
  have emptyL : ∀ k j, replayRecord (entranceLabel Wh) s.wiring (sweepName s.freshBase k j) = [] :=
    fun k j => emptyAbove _ (sweepName_ge _ k j)
  have recAll := (T.tag2StateHub_recordAll entrance M s hostIn legs physical old root stem fringe shape W d bl hub
    mates).1
  have hry := W.tag2_hry bl hub
  unfold tag2StateHub at recAll ⊢
  rw [MacroState.wiring_afterMove] at recAll
  unfold tag2EventsHub at recAll
  unfold tag2WriteHub tag2EventsHub
  split_ifs at recAll ⊢ with h
  · exact T.tag2WriteBare_carriesOwners listOne tsrc M s hostIn legs physical old root stem fringe W d bl hub
      s.freshBase hb mates hry h shape.opposite lr emptyL recAll
  · push Not at h
    exact T.tag2Write_carriesOwners listOne tsrc M s hostIn legs physical old root stem fringe W d bl hub s.freshBase hb
      mates hry h shape.opposite lr emptyL recAll

end ReplayTable

end SymPlGH.Record.Direct
