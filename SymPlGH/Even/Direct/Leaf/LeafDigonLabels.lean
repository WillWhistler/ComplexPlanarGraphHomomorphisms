module

public import SymPlGH.Even.Direct.Leaf.LeafDigonPrepCarries
public import SymPlGH.Even.Direct.Leaf.LeafDigonSweepCarries
public import SymPlGH.Even.Direct.Leaf.LeafDigonCloseCarries
public import SymPlGH.Even.Direct.Leaf.LeafDigonShape
public import SymPlGH.Even.Direct.ShapeLabelReplay

/-!
# The black leaf petal whose hub has degree two carries the label invariants

Lemmas 14.9, 14.11, 14.23 and 14.34. From the replay
facts of a state that writes the live map (`Shape.labelReplay`), the preparation of the digon
(`ReplayTable.digonPrepare_carriesOwners`), its sweep (`ReplayTable.sweepT_carriesOwners`) and its closing
(`ReplayTable.closeDigon_carriesOwners`) carry the labels on states whose strips carry equal replays and the owner
labels, along the record of the move split at its stages (`ReplayTable.tag2WriteDigon_carriesOwners`); so does the
state after the move (`ReplayTable.tag2StateDigon_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The writer of the black leaf petal whose hub has degree two carries the labels on states whose strips carry equal
replays and the owner labels** (Lemmas 14.9, 14.11, 14.23 and 14.34): the preparation, the sweep and the closing
of the digon, from replay facts whose labelled letters are empty on the names of the move. -/
theorem tag2WriteDigon_carriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = [])
    (rec : WiringWellFormed (st.wiring ++ T.tag2EventsDigon M hostIn root stem fringe d b st.1)) :
    CarriesLabelsOn T listOne tsrc st (st.afterMove (T.tag2WriteDigon M hostIn root stem fringe d b st.1)
        (T.tag2EventsDigon M hostIn root stem fringe d b st.1)) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.tag2WriteDigon M hostIn root stem fringe d b st.1)
        (T.tag2EventsDigon M hostIn root stem fringe d b st.1)) := by
  set se := M.shore (M.face d) with hse
  set U := leafSide (root (M.face d)) (stem (M.face d)) b 4 with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
    b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2PrepareT M hostIn root stem fringe d b st.1 with hm₈
  set EV := (if fringe d = [] then [] else passEvents (fun x => (macroWord (st.1.extendWords [.empty]) x).length)
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) with hEV
  set mS := T.sweepT se b st.1.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set SE := T.sweepEventsT se b st.1.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hSE
  set E := sweepEndT se b n 8 fs U V (hostName (M.name (M.face d))) vIn with hE
  set CE := T.closeDigonEvents mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) st.1.1.length with hCE
  -- the record at its stages
  have recC : WiringWellFormed (((st.wiring ++ EV) ++ SE) ++ CE) := by
    have rec' := rec
    unfold tag2EventsDigon at rec'
    simpa only [List.append_assoc] using rec'
  have recS := wiringWellFormed_of_append_left recC
  have recP := wiringWellFormed_of_append_left recS
  -- the preparation
  have hP := T.digonPrepare_carriesOwners listOne tsrc M st hostIn legs physical old root stem fringe W d bl rr b hb
    mates opp lr emptyL
  dsimp only at hP
  obtain ⟨⟨c₁, lr₁, e₁⟩, o₁⟩ := hP recP
  -- the sweep
  obtain ⟨-, ⟨X, St⟩, -⟩ := T.digonPrepare_state M st.1 hostIn legs physical old root stem fringe W d bl rr b hb mates
  have F₁ := T.digonPrepare_facts M st.1 hostIn legs physical old root stem fringe W d bl rr b hb mates
  have pre₈ := T.progExtends_tag2PrepareT M hostIn root stem fringe d b st.1
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := T.sweepT_carriesOwners listOne tsrc se b st.1.1.length mates n 8 fs (st.afterMove m₈ EV) U
    V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn X le_rfl St (F₁.opposite opp) recS _ lr₁
    (fun k' j h => e₁ k' j (by omega))
  have F₂ := T.sweepT_facts se b st.1.1.length mates st.1.1 n 8 fs m₈ U V (hostIn (M.face d))
    (hostName (M.name (M.face d))) vIn X le_rfl St pre₈
  obtain ⟨-, offS⟩ := F₂.replays _ lr₁.replays (fun x ⟨k', j, h, hk⟩ => by rw [h]; exact e₁ k' j (by omega))
  obtain ⟨-, X', St'⟩ := T.sweepT_spec se b st.1.1.length mates n 8 fs m₈ U V (hostIn (M.face d))
    (hostName (M.name (M.face d))) vIn X le_rfl St
  -- the closing of the digon
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := T.closeDigon_carriesOwners listOne tsrc ((st.afterMove m₈ EV).afterMove mS SE) se E.1
    E.2.1 (hostIn (M.face d)) E.2.2 b st.1.1.length (8 + 2 * n) X' St' mates recC lr₂
    (fun k' j hk => offS _ ⟨k', j, rfl, hk⟩)
  refine ⟨((c₁.trans c₂.on).trans c₃).of_eq ?_,
    (CarriesOwners.trans_on (c₁.trans c₂.on) (CarriesOwners.trans_on c₁ o₁ o₂) o₃).of_eq ?_⟩ <;>
  · simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst]
    unfold tag2WriteDigon tag2EventsDigon
    simp only [List.append_assoc]
    rfl

/-- **The state after the black leaf petal whose hub has degree two carries the labels on states whose strips carry
equal replays and the owner labels** (Lemmas 14.9, 14.11, 14.23 and 14.34): on a written shape, from its replay
facts, whose labelled letters are empty above the fresh base. -/
theorem tag2StateDigon_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    CarriesLabelsOn T listOne tsrc s (T.tag2StateDigon M hostIn root stem fringe d s) ∧
      CarriesOwners T listOne tsrc s (T.tag2StateDigon M hostIn root stem fringe d s) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  obtain ⟨Wh, -, -, lr, emptyAbove⟩ := shape.labelReplay
  have emptyL : ∀ k j, replayRecord (entranceLabel Wh) s.wiring (sweepName s.freshBase k j) = [] :=
    fun k j => emptyAbove _ (sweepName_ge _ k j)
  have recAll := (T.tag2StateDigon_recordAll entrance M s hostIn legs physical old root stem fringe shape W d bl rr
    mates).1
  unfold tag2StateDigon at recAll ⊢
  rw [MacroState.wiring_afterMove] at recAll
  exact T.tag2WriteDigon_carriesOwners listOne tsrc M s hostIn legs physical old root stem fringe W d bl rr s.freshBase
    hb mates shape.opposite lr emptyL recAll

end ReplayTable

end SymPlGH.Record.Direct
