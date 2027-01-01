module

public import SymPlGH.Even.Direct.Leaf.LeafHubShape

/-!
# The state after the move of tag 2

See Section 14. The state after a black leaf petal
(`tag2State`) is that of the digon when the hub has degree two and that of the hub otherwise; its history and its old
steps follow the two cases (`tag2State_history`, `tag2State_oldSteps`), and
it writes the live map after the cut (`Shape.tag2State_next_of`): the empty live map at the digon, and at the hub the
live map after the cut, from the written data of the hub writer with its detached COPY node and its face assignment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The state after the move of tag 2 at a digon. -/
theorem tag2State_digon (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (rr : M.rot (M.rot (M.face d)) = M.face d) :
    T.tag2State M hostIn legs root stem fringe d s = T.tag2StateDigon M hostIn root stem fringe d s := by
  unfold tag2State; exact ite_eq_left_of_eq_true _ _ (eq_true rr)

/-- The state after the move of tag 2 at a hub of degree at least three. -/
theorem tag2State_hub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    T.tag2State M hostIn legs root stem fringe d s = T.tag2StateHub M hostIn legs root stem fringe d s := by
  unfold tag2State; exact ite_eq_right_of_eq_false _ _ (eq_false hub)

/-- **The move of tag 2 writes junctions on old words and new words of old and physical letters**
(Lemmas 14.9 and 14.23): old steps from the word program of the state to the drawing after the move. -/
theorem tag2State_oldSteps (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∃ σ : ℕ → ℕ, T.OldSteps s.1.1 s.1.1.length σ s.1 (T.tag2State M hostIn legs root stem fringe d s).1 := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  by_cases rr : M.rot (M.rot (M.face d)) = M.face d
  · rw [T.tag2State_digon M hostIn legs root stem fringe d s rr]
    exact (T.tag2WriteDigon_facts M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb mates).old
  · rw [T.tag2State_hub M hostIn legs root stem fringe d s rr]
    exact (T.tag2WriteHub_facts M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb mates).old

end ReplayTable

/-- **The state after the move of tag 2 writes the live map after the cut** (for Lemma 14.13), from
the physical data of the state before the move: at the digon, the empty live map with its detached
COPY nodes, when the cut leaves no dart; at a hub of degree at least three, the live map after the cut, given the
written data of the hub writer with its detached COPY node and its face assignment there. -/
theorem Shape.tag2State_next_of {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (entrance : MacroState)
    (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ)
    (bl : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (last : M.rot (M.rot (M.face d)) = M.face d → M'.count = 0)
    (hubData : M.rot (M.rot (M.face d)) ≠ M.face d →
      ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (detached' : List (List ℕ)) (grafts' : List GraftedDecoder)
        (physical' : List MacroVertex) (root' : ℕ → ℕ) (stem' : ℕ → List StripLink) (fringe' : ℕ → List FringeLeaf),
        WrittenGrafts T M' (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1) hostIn' legs' detached'
          grafts' physical' (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1).2.2) root'
          stem' fringe' ∧
        ∃ ribbonFace : ℕ → ℕ, StemFaces T M' (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1)
          (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1).2.2) stem' fringe' ribbonFace ∧
          ∀ ls ∈ detached', ∀ g ∈ grafts', ∀ g' ∈ grafts', g.root ∈ ls → g'.root ∈ ls →
            ∀ e ∈ g.oldRibbons, ∀ e' ∈ g'.oldRibbons, M'.SameFace (ribbonFace e) (ribbonFace e')) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (detached' : List (List ℕ)) (physical' old' : List MacroVertex),
      Shape T entrance M' (T.tag2State M hostIn legs root stem fringe d s) hostIn' legs' detached' physical' old' := by
  by_cases rr : M.rot (M.rot (M.face d)) = M.face d
  · rw [T.tag2State_digon M hostIn legs root stem fringe d s rr]
    exact ⟨_,_,_,_,_,T.tag2StateDigon_shape entrance M M' s hostIn legs physical old root stem fringe shape W d bl rr
      step (last rr)⟩
  · rw [T.tag2State_hub M hostIn legs root stem fringe d s rr]
    obtain ⟨hostIn',legs',detached',grafts',physical',root',stem',fringe',W',faces⟩ := hubData rr
    exact ⟨_,_,_,_,_,T.tag2StateHub_shape entrance M M' s hostIn legs physical old root stem fringe shape W d bl rr W'
      faces⟩

end SymPlGH.Record.Direct
