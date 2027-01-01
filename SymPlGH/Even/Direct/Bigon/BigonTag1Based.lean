module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Write
public import SymPlGH.Even.Direct.Bigon.BigonSweepBased

/-!
# The black bigon move keeps the based words of the old ribbons

See Lemmas 14.9, 14.20 and 14.23 (the moves write whole based words between
junctions). On a written state at a black bigon the writer of tag 1 keeps every ribbon of old letters on a word based
at the source one (`tag1Write_based`): the preparation (`tag1Prepare_based`: the pass and the preparations of both
endpoints), the sweep (`sweep_based`), the closing of the face (`tag1Close_keep`) and the two merges of the identity
COPY nodes, which keep the words of the ribbons they keep.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The preparation of the black bigon move keeps the based words of the old ribbons** (Lemma 14.9): the pass and the
preparations of both endpoints. -/
theorem tag1Prepare_based (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (based : T.OldBased m) :
    T.OldBased (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,b₄⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,b₆⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,b₈⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  exact b₈ (b₆ (b₄ based))

/-- **The black bigon move keeps the based words of the old ribbons** (Lemmas 14.9 and 14.23): every
ribbon of old letters
of the drawing it writes carries a word based at the source one, when the written drawing has this property. -/
theorem tag1Write_based (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (based : T.OldBased m) :
    T.OldBased (T.tag1Write M hostIn legs root stem fringe d b m) := by
  have b₈ := T.tag1Prepare_based M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry based
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have bS := T.sweep_based (M.shore (M.face d)) b m.1.length mates (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl
    St b₈
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,hC⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  exact ((hC bS).mergeRegion _ _ _).mergeRegion _ _ _

end ReplayTable

end SymPlGH.Record.Direct
