module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Faces
public import SymPlGH.Even.Direct.Bigon.BigonTag1Shape
public import SymPlGH.Even.Direct.Bigon.BigonTag1Planar
public import SymPlGH.Even.Direct.Bigon.BigonTag1Based
public import SymPlGH.Even.Direct.Bigon.BigonTag1Replay
public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesB

/-!
# The state after the black bigon move writes the live map after the cut

See Section 14. From a written state at a black bigon, the
state after the move of tag 1 writes the live map after the cut (`Shape.tag1State_next_of`, from the physical data and
the face assignment of the state; `Shape.tag1State_next`, the analogue of `Shape.tag0StateB_next`, reading them off the
shape with `Shape.writtenFaces`): the legs of the endpoints read from the corners of the face (`WrittenData.tag1_hrx`,
`WrittenData.tag1_hry`), the plane drawing and the based words of the writer (`tag1Write_isPlanar`, `tag1Write_based`),
the history of the state (`tag1State_history`) and the face assignment after the cut (`tag1_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the black bigon move writes the live map after the cut** (for Lemma 14.13), from
the physical data and the face assignment of the state before the move. -/
theorem Shape.tag1State_next_of (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs [] physical old)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (d : ℕ) (bb : M.BlackBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    Shape T entrance M' (T.tag1State M hostIn legs root stem fringe d s)
      (hostInBigon M hostIn legs root stem fringe d s.freshBase)
      (legsBigon M hostIn legs root stem fringe d s.freshBase) []
      (T.physicalBigon M M' hostIn legs root stem fringe d s.freshBase)
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have hrx := W.tag1_hrx bb
  have hry := W.tag1_hry bb
  obtain ⟨rf',F'⟩ := T.tag1_faces M M' s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb
    T.matesOn_old (fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)) shape.oldPorts rf F col' step
  exact T.tag1State_shape_of entrance M M' s hostIn legs physical old root stem fringe shape W d bb T.matesOn_old hrx
    hry col' sh' step
    (T.tag1Write_isPlanar M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb T.matesOn_old hrx hry
      shape.plane.planar)
    (T.tag1Write_based M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb T.matesOn_old hrx hry
      shape.oldBased)
    (T.tag1State_history entrance M s hostIn legs physical old root stem fringe shape W d bb T.matesOn_old hrx hry)
    ⟨rf',F'.darts,F'.olds,F'.leaves,F'.stems⟩

/-- **The state after the black bigon move writes the live map after the cut** (for Lemma 14.13),
with its face assignment read at the first white survivor of each face, when no physical node is a host passage. -/
theorem Shape.tag1State_next (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs [] physical old)
    (col : M.Coloured) (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) (d : ℕ) (bb : M.BlackBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf),
      WrittenData T M s.1 hostIn legs physical old root stem fringe ∧
      Shape T entrance M' (T.tag1State M hostIn legs root stem fringe d s)
        (hostInBigon M hostIn legs root stem fringe d s.freshBase)
        (legsBigon M hostIn legs root stem fringe d s.freshBase) []
        (T.physicalBigon M M' hostIn legs root stem fringe d s.freshBase)
        (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2) := by
  obtain ⟨root,stem,fringe,W,rf,f₁,f₂,f₃,f₄⟩ := shape.writtenFaces T col sh noPass
  exact ⟨root,stem,fringe,W,Shape.tag1State_next_of T entrance M M' s hostIn legs physical old shape W
    ⟨f₁,f₂,f₃,f₄⟩ d bb col' sh' step⟩

end SymPlGH.Record.Direct
