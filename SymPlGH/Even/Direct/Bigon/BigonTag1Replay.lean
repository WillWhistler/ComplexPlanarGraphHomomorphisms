module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Opposite
public import SymPlGH.Even.Direct.SweepReplay
public import SymPlGH.Even.Direct.ShapeHistory

/-!
# The history after the black bigon move

See Section 14. Labelled words that reproduce the ribbons of
old letters of a written drawing, and are empty on the names above the base, reproduce those of the drawing of the black
bigon move after its events (`tag1Write_replays`): the preparation (`tag1Prepare_replays`), the sweep
(`sweep_replays`), the closing of the face (`tag1Close_keep`) and the two merges, which keep every remaining ribbon with
its word. So the state after the move keeps the history of the state before it (`tag1State_history`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 1600000 in
/-- **The replay of the black bigon move** (Section 14). -/
theorem tag1Write_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    ReplaysOn T.oldLetters (T.tag1Write M hostIn legs root stem fringe d b m)
      (replayRecord L (T.tag1Events M hostIn legs root stem fringe d b m)) := by
  obtain ⟨r₈,e₈⟩ := T.tag1Prepare_replays M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry L rep
    emptyL
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨rS,offS⟩ := T.sweep_replays (M.shore (M.face d)) b m.1.length mates (tag1Interval M hostIn fringe d b).length
    8 (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl
    St _ r₈ fun k' j h => e₈ k' j (by omega)
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,rC,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  have rC' := rC _ rS fun k' j h => by
    rw [offS _ fun k'' j' h₁ h₂ e => by have := (sweepName_injective b e).1; omega]
    exact e₈ k' j (by omega)
  unfold tag1Write tag1Events
  dsimp only at rC' ⊢
  simp only [replayRecord_append] at rC' ⊢
  exact (rC'.mergeRegion _ _ _).mergeRegion _ _ _

set_option maxHeartbeats 800000 in
/-- **The history after the black bigon move** (Section 14): the replay of the record of the state after the
move, from the words of the starts emptied above the base, reproduces the ribbons of old letters of the new drawing;
the starts stay the positions of these words. -/
theorem tag1State_history (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag1State M hostIn legs root stem fringe d s).StartsOf Wh ∧
      (T.tag1State M hostIn legs root stem fringe d s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh) (T.tag1State M hostIn legs root stem fringe d s).wiring) := by
  obtain ⟨Wh,agree,hstarts,hist,empty⟩ := shape.history_starts
  refine ⟨Wh,agree,hstarts.of_strands (by unfold tag1State; rw [MacroState.afterMove_strands]),?_⟩
  have r := T.tag1Write_replays M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry _ hist fun k j => empty _ (sweepName_ge _ k j)
  -- the drawing and the record of the state after the move
  have d1 : (T.tag1State M hostIn legs root stem fringe d s).1 =
      T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1 := by
    simp only [tag1State,MacroState.afterMove]
  have dw : (T.tag1State M hostIn legs root stem fringe d s).wiring =
      s.wiring ++ T.tag1Events M hostIn legs root stem fringe d s.freshBase s.1 := by
    simp only [tag1State,MacroState.afterMove,MacroState.wiring]
  unfold MacroState.ReplaysOld
  rw [dw,d1,replayRecord_append]
  exact r

end ReplayTable

end SymPlGH.Record.Direct
