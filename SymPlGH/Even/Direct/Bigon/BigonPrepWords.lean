module

public import SymPlGH.Even.Direct.Bigon.BigonNextPrep

/-!
# The words of the strips moved by the preparation of the black bigon move

See Section 14. After the preparation of both endpoints of the black
bigon move, the new legs of the four clearings on the other legs carry the strand letter of their shore, and the wires
of each clearing, its bundle included, read one word of old letters based at the source one
(`tag1Prepare_chainWords`): the preparation of `y` keeps every ribbon written at `x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The wires of a clearing chain, its bundle included, are named at its step. -/
theorem clearWires_named (base K : ℕ) (os : List ℕ) (i : ℕ) :
    ∀ y ∈ sweepName base K i :: (clearChain base K os i).map (·.2.2), ∃ j, y = sweepName base K j := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨i,rfl⟩
  · obtain ⟨j,-,e⟩ := (clearChain_fresh base K os i).2 y (List.mem_append_right _ hy)
    exact ⟨j,e⟩

/-- The new legs of a clearing chain, read in reverse, are named at its step. -/
theorem clearLegs_named (base K : ℕ) (os : List ℕ) (i : ℕ) :
    ∀ x ∈ ((clearChain base K os i).map (·.2.1)).reverse, ∃ j, x = sweepName base K j := by
  intro x hx
  obtain ⟨j,-,e⟩ := (clearChain_fresh base K os i).2 x (List.mem_append_left _ (List.mem_reverse.mp hx))
  exact ⟨j,e⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words of the strips moved by the preparation of the black bigon move** (Section 14): in the
prepared drawing the new legs on the other legs at `x` and `y` carry the strand letter of their shore, and the wires of
each of the four clearings read one word of old letters based at the source one. -/
theorem tag1Prepare_chainWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    (∀ x ∈ tag1RestX M legs root d b ++ (tag1SideX M legs root stem fringe d b).others,
      x ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ x = [(T.L.strand (M.shore d),false)]) ∧
    (∀ y ∈ sweepName b 2 0 :: (clearChain b 2 (tag1OthersX M legs root d ++
        [root (M.rotBefore (M.pair (M.face d)))]).reverse 0).map (·.2.2),
      y ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ y = macroWord m₈ (sweepName b 2 0)) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 2 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 2 0)) ∧
    (∀ y ∈ sweepName b 3 0 :: (clearChain b 3 (linkEnd (root d) La :: tag1RestX M legs root d b).reverse 0).map
        (·.2.2),
      y ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ y = macroWord m₈ (sweepName b 3 0)) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 3 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 3 0)) ∧
    (∀ x ∈ tag1RestY M legs root d b ++ (tag1SideY M legs root stem d b).others,
      x ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ x = [(T.L.strand (M.shore (M.face d)),false)]) ∧
    (∀ y ∈ sweepName b 5 0 :: (clearChain b 5 (root (M.rot (M.rot (M.face d))) ::
        tag1OthersY M legs root d).reverse 0).map (·.2.2),
      y ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ y = macroWord m₈ (sweepName b 5 0)) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 5 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 5 0)) ∧
    (∀ y ∈ sweepName b 6 0 :: (clearChain b 6 (tag1RestY M legs root d b ++
        [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0).map (·.2.2),
      y ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ y = macroWord m₈ (sweepName b 6 0)) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 6 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 6 0)) := by
  intro m₈ La
  have Xs := T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Ys := T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at Xs Ys
  obtain ⟨-,wf₆,⟨Z₆,n₆⟩,-,-,words₆,-,-,-,othxJ,-,-,-,wr₆,wA₆,oA₆,pA₆,wB₆,oB₆,pB₆,-⟩ := Xs
  obtain ⟨-,wf₈,⟨Z₈,n₈⟩,keep₈,-,words₈,-,old₈,based₈,-,-,-,-,wr₈,wA₈,oA₈,pA₈,wB₈,-⟩ := Ys
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- the preparation of `y` keeps the ribbons named at the steps of `x`
  have K8 : ∀ x ∈ (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.1.map Prod.fst,
      x ∉ linkLegs (root (M.face d)) (stem (M.face d)) ++
        sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
          linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) →
      x ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ x = macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) x :=
    keep₈
  have outY : ∀ k j, k ≠ 5 → sweepName b k j ∉ linkLegs (root (M.face d)) (stem (M.face d)) ++
      sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
    intro k j hk h
    have ge := sweepName_ge b k j
    rcases List.mem_append.mp h with h | h
    · have := hb _ (W.stemNames eB _ (List.mem_append_left _ h)); omega
    · rcases List.mem_cons.mp h with h | h
      · exact hk (sweepName_injective b h).1
      · have := hb _ (W.stemNames ayB _ (List.mem_append_left _ h)); omega
  have keepN : ∀ k j, k ≠ 5 → sweepName b k j ∈ (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.1.map Prod.fst →
      sweepName b k j ∈ m₈.2.1.map Prod.fst ∧
        macroWord m₈ (sweepName b k j) = macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m)
            (sweepName b k j) :=
    fun k j hk h => K8 _ h (outY k j hk)
  -- the facts of the preparation of `x`, on the drawing after it
  have WR : ∀ x ∈ tag1RestX M legs root d b, x ∈ (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) x = [(T.L.strand (M.shore d),false)] := wr₆
  have WA : ∀ y ∈ sweepName b 2 0 :: (clearChain b 2 (tag1OthersX M legs root d ++
      [root (M.rotBefore (M.pair (M.face d)))]).reverse 0).map (·.2.2),
      y ∈ (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) (sweepName b 2 0) := wA₆
  have OA : ∀ a ∈ macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) (sweepName b 2 0),
      a.1 ∈ T.oldLetters := oA₆
  have PA : PathChain T.letterPath 1 (macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m)
      (sweepName b 2 0)) := pA₆
  have WB : ∀ y ∈ sweepName b 3 0 :: (clearChain b 3 (linkEnd (root d) La :: tag1RestX M legs root d b).reverse 0).map
      (·.2.2), y ∈ (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) (sweepName b 3 0) := wB₆
  have OB : ∀ a ∈ macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) (sweepName b 3 0),
      a.1 ∈ T.oldLetters := oB₆
  have PB : PathChain T.letterPath 1 (macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m)
      (sweepName b 3 0)) := pB₆
  have WX : ∀ x ∈ (tag1SideX M legs root stem fringe d b).others,
      macroWord (T.tag1Pre₆ M hostIn legs root stem fringe d b m) x = [(T.L.strand (M.shore d),false)] :=
    fun x hx => words₆ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have NX : ∀ x ∈ (tag1SideX M legs root stem fringe d b).others,
      x ∈ (T.tag1Pre₆ M hostIn legs root stem fringe d b m).2.1.map Prod.fst := fun x hx =>
    wf₆.ports _ (n₆.symm.subset (List.mem_append_left _ List.mem_cons_self)) (x,false)
      (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
  have JX : ∀ x ∈ (tag1SideX M legs root stem fringe d b).others, ∃ j, x = sweepName b 3 j := othxJ
  -- the facts of the preparation of `y`
  have NY : ∀ x ∈ (tag1SideY M legs root stem d b).others, x ∈ m₈.2.1.map Prod.fst := fun x hx =>
    wf₈.ports _ (n₈.symm.subset (List.mem_append_left _ List.mem_cons_self)) (x,false)
      (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have WY : ∀ x ∈ (tag1SideY M legs root stem d b).others,
      macroWord m₈ x = [(T.L.strand (M.shore (M.face d)),false)] :=
    fun x hx => words₈ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have k20 := keepN 2 0 (by omega) (WA _ List.mem_cons_self).1
  have k30 := keepN 3 0 (by omega) (WB _ List.mem_cons_self).1
  refine ⟨fun x hx => ?_,fun y hy => ?_,?_,?_,fun y hy => ?_,?_,?_,fun x hx => ?_,wA₈,oA₈,pA₈,wB₈,old₈,based₈⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j,rfl⟩ := clearLegs_named b 2 _ 2 x hx
      have k := keepN 2 j (by omega) (WR _ hx).1
      exact ⟨k.1,k.2.trans (WR _ hx).2⟩
    · obtain ⟨j,rfl⟩ := JX x hx
      have k := keepN 3 j (by omega) (NX _ hx)
      exact ⟨k.1,k.2.trans (WX _ hx)⟩
  · obtain ⟨j,rfl⟩ := clearWires_named b 2 _ 0 y hy
    have k := keepN 2 j (by omega) (WA _ hy).1
    exact ⟨k.1,k.2.trans ((WA _ hy).2.trans k20.2.symm)⟩
  · rw [k20.2]; exact OA
  · rw [k20.2]; exact PA
  · obtain ⟨j,rfl⟩ := clearWires_named b 3 _ 0 y hy
    have k := keepN 3 j (by omega) (WB _ hy).1
    exact ⟨k.1,k.2.trans ((WB _ hy).2.trans k30.2.symm)⟩
  · rw [k30.2]; exact OB
  · rw [k30.2]; exact PB
  · rcases List.mem_append.mp hx with hx | hx
    · exact wr₈ x hx
    · exact ⟨NY x hx,WY x hx⟩

end ReplayTable

end SymPlGH.Record.Direct
