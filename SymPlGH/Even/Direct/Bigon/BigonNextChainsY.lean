module

public import SymPlGH.Even.Direct.Bigon.BigonNextChainsX

/-!
# The stems at the endpoint `y` after the black bigon move

See Lemma 14.9. After the black bigon move the stem of a dart at `y` other than
`e = face d` and `ay` is the strip of each of the three clearings there followed by its old stem (`tag1Stem`); each of
the three carries the strand letter on its legs and one word of old letters based at the source one on its two `Y`
ribbons, and the old stem keeps its words (`tag1_chainY`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 2400000 in
/-- **The stem of a dart at `y` after the black bigon move carries its words** (Section 14): the strips of
the closing clearing, of the clearing of `ay` and of the first clearing there, then the old stem. -/
theorem tag1_chainY (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (o : ℕ) (oB : o ∈ M.blackDarts) (oe : o ≠ M.face d) (oay : o ≠ M.rot (M.rot (M.face d)))
    (hy : M.vertex o = M.vertex (M.face d)) :
    ChainWords (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
      (T.L.strand (M.shore (M.face d))) (tag1Root M hostIn legs root stem fringe d b o)
      (tag1Stem M hostIn legs root stem fringe d b o) := by
  obtain ⟨nd4,inB,vbx,vay,vde,-,-,-,-,-,vy⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨-,⟨-,eay⟩,-⟩ := nd
  have od : o ≠ d := fun h => vde (by rw [← hy,h])
  have obx : o ≠ M.rotBefore (M.pair (M.face d)) := fun h => vde (by rw [← vbx,← h,hy])
  have hnx : M.vertex o ≠ M.vertex d := fun h => vde (by rw [← h,hy])
  have col := W.coloured
  have olt : o < M.count := ((M.mem_blackDarts o).mp oB).1
  have elt : M.face d < M.count := ((M.mem_blackDarts _).mp eB).1
  have so : M.shore o = M.shore (M.face d) := shore_of_vertex col W.shored olt elt hy
  -- the root of `o` is one of the other legs at `y`
  have ro : root o ∈ tag1OthersY M legs root d := by
    have p := roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
      (tag1OthersY M legs root d) (W.copyLegs _ vy) (tag1_legsPerm M legs root d hrx hry).2 eB ayB rfl vay eay
    exact p.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,by simp [hy,oe,oay]⟩))
  -- the facts of the preparation, the sweep, the closing and the merges
  obtain ⟨-,-,-,-,-,-,-,wrY,wAY,oAY,pAY,wBY,oBY,pBY⟩ :=
    T.tag1Prepare_chainWords M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,lCY,wCY,oCY,pCY⟩ :=
    T.tag1_closeWords M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have PK := T.tag1_stripPortKeep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP
  have restW := T.tag1_restWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP o oB od
    oe obx oay
  -- the three strips at `o`
  have ayFst : root o ∈ (tag1ChainAY M legs root d b).map (·.1) := by
    rw [tag1ChainAY_eq,clearChain_fst]; exact List.mem_append_left _ (List.mem_reverse.mpr ro)
  obtain ⟨lA,hlA,lA₃,lA₄,lA₁,lA₂,-,-⟩ := clearLinks_lookup (sweepName b 5 0) (tag1ChainAY M legs root d b) (root o)
    ayFst
  have r₁mem : clearLeg (tag1ChainAY M legs root d b) (root o) ∈ tag1RestY M legs root d b := by
    rw [← tag1ChainAY_legs M legs root d b ndAY]; exact List.mem_map_of_mem ro
  have byFst : clearLeg (tag1ChainAY M legs root d b) (root o) ∈ (tag1ChainBY M legs root stem d b).map (·.1) := by
    rw [tag1ChainBY_eq,clearChain_fst]; exact List.mem_cons_of_mem _ (List.mem_reverse.mpr r₁mem)
  obtain ⟨lB,hlB,lB₃,lB₄,lB₁,lB₂,-,-⟩ := clearLinks_lookup (sweepName b 6 0) (tag1ChainBY M legs root stem d b)
    _ byFst
  have r₂mem : clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)) ∈
      (tag1SideY M legs root stem d b).others := by
    rw [← tag1ChainBY_legs M legs root stem d b ndBY]; exact List.mem_map_of_mem r₁mem
  have cyFst : clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)) ∈
      (tag1ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
    unfold tag1ChainCY
    rw [revChain_fst,clearChain_fst]
    exact List.mem_reverse.mpr (List.mem_cons_of_mem _ r₂mem)
  obtain ⟨lC,hlC,lC₃,-,lC₁,lC₂,lCleg,-⟩ := clearLinks_lookup
    (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
    (tag1ChainCY M hostIn legs root stem fringe d b) _ cyFst
  -- the strips of the first two clearings at `o` are nodes moved by the preparation
  have nodeA : stripNode (T.strip (M.shore (M.face d))) (root o) lA.1 lA.2.1
      (clearLeg (tag1ChainAY M legs root d b) (root o)) ∈
      T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++ T.tag1StripsAY M legs root d b ++
        T.tag1StripsBY M legs root d b := by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [← T.tag1ChainAY_sum M legs root d b ndAY]
    refine List.mem_flatMap.mpr ⟨root o,List.mem_reverse.mpr ro,?_⟩
    rw [clearLink_node _ _ _ _ lA hlA lA₃ lA₄]
    exact List.mem_singleton_self _
  have nodeB : stripNode (T.strip (M.shore (M.face d))) (clearLeg (tag1ChainAY M legs root d b) (root o)) lB.1 lB.2.1
      (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) ∈
      T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++ T.tag1StripsAY M legs root d b ++
        T.tag1StripsBY M legs root d b := by
    refine List.mem_append_right _ ?_
    rw [← T.tag1ChainBY_sum M legs root stem d b ndBY]
    refine List.mem_flatMap.mpr ⟨_,List.mem_reverse.mpr r₁mem,?_⟩
    rw [clearLink_node _ _ _ _ lB hlB lB₃ lB₄]
    exact List.mem_singleton_self _
  -- the names of the strips
  have hAY : tag1ChainAY M legs root d b =
      clearChain b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d).reverse 0 := by
    rw [tag1ChainAY_eq,List.reverse_cons]
  have hBY : tag1ChainBY M legs root stem d b =
      clearChain b 6 (tag1RestY M legs root d b ++ [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0 := by
    rw [tag1ChainBY_eq,List.reverse_append,List.reverse_singleton,List.singleton_append]
  have lA₁' : lA.1 ∈ sweepName b 5 0 :: (clearChain b 5 (root (M.rot (M.rot (M.face d))) ::
      tag1OthersY M legs root d).reverse 0).map (·.2.2) := by rw [← hAY]; exact lA₁
  have lA₂' : lA.2.1 ∈ sweepName b 5 0 :: (clearChain b 5 (root (M.rot (M.rot (M.face d))) ::
      tag1OthersY M legs root d).reverse 0).map (·.2.2) := by rw [← hAY]; exact List.mem_cons_of_mem _ lA₂
  have lB₁' : lB.1 ∈ sweepName b 6 0 :: (clearChain b 6 (tag1RestY M legs root d b ++
      [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0).map (·.2.2) := by rw [← hBY]; exact lB₁
  have lB₂' : lB.2.1 ∈ sweepName b 6 0 :: (clearChain b 6 (tag1RestY M legs root d b ++
      [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0).map (·.2.2) := by
    rw [← hBY]; exact List.mem_cons_of_mem _ lB₂
  -- the words in the written drawing of the ribbons of the first two strips
  have keepP : ∀ v ∈ T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++
      T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b, ∀ p ∈ v.2, ∀ K j, K ≠ 0 → K < 8 →
      p.1 = sweepName b K j → macroWord (T.tag1Write M hostIn legs root stem fringe d b m) p.1 =
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) p.1 := fun v hv p hp K j h₀ h₈ e =>
    (PK v hv p hp K j h₀ h₈ e).2
  have wA : ∀ y ∈ sweepName b 5 0 :: (clearChain b 5 (root (M.rot (M.rot (M.face d))) ::
      tag1OthersY M legs root d).reverse 0).map (·.2.2), ∀ p ∈ (stripNode (T.strip (M.shore (M.face d))) (root o)
        lA.1 lA.2.1 (clearLeg (tag1ChainAY M legs root d b) (root o))).2, p.1 = y →
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m) y =
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) (sweepName b 5 0) := by
    intro y hy p hp e
    obtain ⟨j,hj⟩ := clearWires_named b 5 _ 0 y hy
    rw [← e,keepP _ nodeA p hp 5 j (by omega) (by omega) (e.trans hj),e]
    exact (wAY y hy).2
  have wB : ∀ y ∈ sweepName b 6 0 :: (clearChain b 6 (tag1RestY M legs root d b ++
      [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0).map (·.2.2),
      ∀ p ∈ (stripNode (T.strip (M.shore (M.face d))) (clearLeg (tag1ChainAY M legs root d b) (root o)) lB.1 lB.2.1
        (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))).2,
      p.1 = y → macroWord (T.tag1Write M hostIn legs root stem fringe d b m) y =
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) (sweepName b 6 0) := by
    intro y hy p hp e
    obtain ⟨j,hj⟩ := clearWires_named b 6 _ 0 y hy
    rw [← e,keepP _ nodeB p hp 6 j (by omega) (by omega) (e.trans hj),e]
    exact (wBY y hy).2
  -- the old stem keeps its words
  have cw₀ : ChainWords (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
      (T.L.strand (M.shore (M.face d))) (root o) (stem o) := by
    have c := W.chains o oB
    rw [so] at c
    exact ChainWords.of_eqOn (fun e he => (restW e he).2) c
  -- assemble the stem
  have hed : M.vertex (M.face d) ≠ M.vertex d := fun h => vde h.symm
  have hR : tag1Root M hostIn legs root stem fringe d b o = clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
      (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
    simp only [tag1Root,obx,oay,hnx,hy,hed,↓reduceIte]
  have hS : tag1Stem M hostIn legs root stem fringe d b o = lC :: lB :: lA :: stem o := by
    simp only [tag1Stem,obx,oay,hnx,hy,hed,↓reduceIte]
    rw [hlA,hlB,hlC]; rfl
  rw [hR,hS]
  refine chainWords_cons ?_ ?_ ?_
  · -- the new leg of the closing clearing
    have legMem : clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
        (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) ∈
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
      have h := lCleg
      unfold tag1ChainCY at h ⊢
      rw [revChain_new] at h
      exact List.mem_reverse.mp h
    exact (lCY _ legMem).2
  · -- the strip of the closing clearing
    have out : ∀ y ∈ (tag1ChainCY M hostIn legs root stem fringe d b).map (·.2.2),
        y ∈ sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0 ::
          (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
            ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2) :=
      fun y hy => by
        unfold tag1ChainCY at hy; rw [revChain_out] at hy; exact List.mem_cons_of_mem _ hy
    have w₁ := (wCY lC.1 (by
      rcases List.mem_cons.mp lC₁ with h | h
      · rw [h]; exact List.mem_cons_self
      · exact out _ h)).2
    have w₂ := (wCY lC.2.1 (out _ lC₂)).2
    refine ⟨w₂.trans w₁.symm,?_,?_⟩
    · rw [w₁]; exact oCY
    · rw [w₁]; exact pCY
  · rw [lC₃]
    refine chainWords_cons ?_ ?_ ?_
    · -- the new leg of the clearing of `ay`
      have p : (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)),
          false) ∈ (stripNode (T.strip (M.shore (M.face d))) (clearLeg (tag1ChainAY M legs root d b) (root o)) lB.1
            lB.2.1 (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b)
              (root o)))).2 := by simp [stripNode]
      obtain ⟨j,hj⟩ := clearLegs_named b 6 _ 2 _ r₂mem
      exact (keepP _ nodeB _ p 6 j (by omega) (by omega) (by dsimp only; exact hj)).trans
          (wrY _ (List.mem_append_right _ r₂mem)).2
    · -- the strip of the clearing of `ay`
      have w₁ := wB lB.1 lB₁' (lB.1,false) (by simp [stripNode]) rfl
      have w₂ := wB lB.2.1 lB₂' (lB.2.1,true) (by simp [stripNode]) rfl
      refine ⟨w₂.trans w₁.symm,?_,?_⟩
      · rw [w₁]; exact oBY
      · rw [w₁]; exact pBY
    · rw [lB₃]
      refine chainWords_cons ?_ ?_ ?_
      · -- the new leg of the first clearing
        have p : (clearLeg (tag1ChainAY M legs root d b) (root o),false) ∈
            (stripNode (T.strip (M.shore (M.face d))) (root o) lA.1 lA.2.1
              (clearLeg (tag1ChainAY M legs root d b) (root o))).2 := by simp [stripNode]
        obtain ⟨j,hj⟩ := clearLegs_named b 5 _ 0 _ r₁mem
        exact (keepP _ nodeA _ p 5 j (by omega) (by omega) (by dsimp only; exact hj)).trans
            (wrY _ (List.mem_append_left _ r₁mem)).2
      · -- the strip of the first clearing
        have w₁ := wA lA.1 lA₁' (lA.1,false) (by simp [stripNode]) rfl
        have w₂ := wA lA.2.1 lA₂' (lA.2.1,true) (by simp [stripNode]) rfl
        refine ⟨w₂.trans w₁.symm,?_,?_⟩
        · rw [w₁]; exact oAY
        · rw [w₁]; exact pAY
      · rw [lA₃]; exact cw₀

end ReplayTable

end SymPlGH.Record.Direct
