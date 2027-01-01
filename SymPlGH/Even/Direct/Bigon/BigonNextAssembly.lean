module

public import SymPlGH.Even.Direct.Bigon.BigonNextKeep

/-!
# The nodes written by the black bigon move

See Section 14. The nodes of the drawing written by the black bigon move are
the corners and COPY nodes of the live map after the cut, its physical material, and the non-physical nodes
(`tag1Write_nodes`): the old nodes of the written state, followed by the grouping junctions of the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The nodes after the black bigon move** (Section 14): the corners and COPY nodes of the live map after the
cut, the physical material after the move and the non-physical nodes. -/
theorem tag1Write_nodes (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndCX : ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]).Nodup)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (ndCY : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (T.tag1Write M hostIn legs root stem fringe d b m).2.2.Perm
      (M'.corners T.L (hostInBigon M hostIn legs root stem fringe d b) ++
        M'.copies T.L (legsBigon M hostIn legs root stem fringe d b) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
        T.physicalBigon M M' hostIn legs root stem fringe d b ++
        T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2) := by
  have lay := T.tag1Write_layout M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP ndAX
    ndBX ndCX ndAY ndBY ndCY col' step
  refine (T.physOf_nonPhys_perm _).trans ?_
  simp only [List.map_nil,List.append_nil]
  exact lay.append_right _

end ReplayTable

end SymPlGH.Record.Direct
