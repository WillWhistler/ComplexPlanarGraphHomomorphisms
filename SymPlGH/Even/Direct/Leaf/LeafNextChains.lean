module

public import SymPlGH.Even.Direct.Leaf.LeafNextSeparate

/-!
# The stems after the black leaf petal

See Section 14. The strips that the two clearings of the preparation
moved onto the other legs at the hub are other nodes of the sweep, named below the base or at the steps `5` and `6`;
their ribbons keep their words from the prepared drawing to the written one (`tag2_stripPortKeep`). With the words of
the clearing that closes the face at the hub (its new legs read the strand letter of the hub, its wires one word of
old letters based at the source one), every stem after the move carries its words (`tag2_chains`): a dart at the hub
other than `ay` carries the strips of the three clearings there, then its old stem; `ay` carries the first strip of
the closing clearing on its corner leg; every other stem is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ribbons of the strips moved by the preparation of the hub keep their words to the written drawing**
(Lemma 14.9): a port of one of the strips that the two clearings at the hub moved onto the other legs keeps its name and
its word from the prepared drawing. -/
theorem tag2_stripPortKeep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∀ v ∈ T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b, ∀ (x : ℕ) (fl : Bool), (x,fl) ∈ v.2 →
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x := by
  intro v hv x fl hp
  generalize hpp : (x,fl) = p at hp
  have hx : x = p.1 := by rw [← hpp]
  rw [hx]
  have hry := W.tag2_hry bl hub
  obtain ⟨-,-,-,-,-,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have osyLt : ∀ x ∈ tag1OthersY M legs root d, x < b := by
    intro x hx
    have pr := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [hry] at pr
    exact hb x (W.copy_leg_names vy x (pr.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
  -- the ports of the two families of strips
  have form : p.1 < b ∨ ∃ j, p.1 = sweepName b 5 j ∨ p.1 = sweepName b 6 j := by
    rcases List.mem_append.mp hv with hv | hv
    · rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
      · exact Or.inr ⟨0,Or.inl h⟩
      · rw [clearChain_fst] at h
        exact Or.inl (osyLt _ (List.mem_reverse.mp h))
      · obtain ⟨j,-,e⟩ := (clearChain_fresh b 5 _ 0).2 _ (List.mem_append_left _ h)
        exact Or.inr ⟨j,Or.inl e⟩
      · obtain ⟨j,-,e⟩ := (clearChain_fresh b 5 _ 0).2 _ (List.mem_append_right _ h)
        exact Or.inr ⟨j,Or.inl e⟩
    · rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
      · exact Or.inr ⟨2,Or.inr h⟩
      · rw [clearChain_fst] at h
        obtain ⟨j,e⟩ := clearLegs_named b 5 _ 0 _ (List.mem_reverse.mp h)
        exact Or.inr ⟨j,Or.inl e⟩
      · obtain ⟨j,-,e⟩ := (clearChain_fresh b 6 _ 2).2 _ (List.mem_append_left _ h)
        exact Or.inr ⟨j,Or.inr e⟩
      · obtain ⟨j,-,e⟩ := (clearChain_fresh b 6 _ 2).2 _ (List.mem_append_right _ h)
        exact Or.inr ⟨j,Or.inr e⟩
  -- the node is among the other nodes of the sweep
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have rp := T.tag2Prepare_restPhys M m hostIn legs physical old root stem fringe W d bl hub b hb hry oldNP X St
  have vPrep : v ∈ T.tag2PrepRest M hostIn legs root stem fringe d b := by
    unfold tag2PrepRest
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ (List.mem_append_right _ hv)
    · exact List.mem_append_right _ hv
  have vX : v ∈ X := (List.mem_filter.mp (rp.symm.subset vPrep)).1
  have fixp : tag2Track M hostIn legs root stem fringe d b p.1 = p.1 := by
    rcases form with h | ⟨j,h | h⟩
    · exact tag2_rename_below M fringe hostIn legs root stem d b _ h
    · rw [h]
      exact sweepTrackName2_fix _ b _ 8 _ _ _ _ (fun k' hk e => by have := (sweepName_injective b e).1; omega)
        (fun e => by have := (sweepName_injective b e).1; omega)
    · rw [h]
      exact sweepTrackName2_fix _ b _ 8 _ _ _ _ (fun k' hk e => by have := (sweepName_injective b e).1; omega)
        (fun e => by have := (sweepName_injective b e).1; omega)
  have n04 : p.1 ≠ sweepName b 0 4 := by
    rcases form with h | ⟨j,h | h⟩ <;> intro e
    · have := sweepName_ge b 0 4; omega
    · have := (sweepName_injective b (h.symm.trans e)).1; omega
    · have := (sweepName_injective b (h.symm.trans e)).1; omega
  have n12 : p.1 ≠ sweepName b 1 2 := by
    rcases form with h | ⟨j,h | h⟩ <;> intro e
    · have := sweepName_ge b 1 2; omega
    · have := (sweepName_injective b (h.symm.trans e)).1; omega
    · have := (sweepName_injective b (h.symm.trans e)).1; omega
  exact T.tag2WriteHub_keepX M m hostIn legs physical old root stem fringe W d bl hub b hb mates X St v vX p hp fixp n04
    n12

/-- **The stem of a dart at the hub after the black leaf petal carries its words** (Section 14), given
the words of the clearing that closes the face at the hub: the strips of the closing clearing, of the clearing of `ay`
and of the first clearing there, then the old stem. -/
theorem tag2_chainHub (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (lCY : ∀ x ∈ (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1),
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x = [(T.L.strand (M.shore (M.face d)),false)])
    (wCY : ∀ y ∈ sweepName b (tag2StepY M hostIn fringe d b) 0 :: (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2),
      y ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
            (sweepName b (tag2StepY M hostIn fringe d b) 0))
    (oCY : ∀ a ∈ macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (sweepName b (tag2StepY M hostIn fringe d b) 0), a.1 ∈ T.oldLetters)
    (pCY : PathChain T.letterPath 1 (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (sweepName b (tag2StepY M hostIn fringe d b) 0)))
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) (oay : o ≠ M.rot (M.rot (M.face d)))
    (hy : M.vertex o = M.vertex (M.face d)) :
    ChainWords (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
      (T.L.strand (M.shore (M.face d))) (tag2Root M hostIn legs root stem fringe d b o)
      (tag2Stem M hostIn legs root stem fringe d b o) := by
  have hry := W.tag2_hry bl hub
  obtain ⟨nd3,inB,vay,vde,-,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd := nd3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨-,eay⟩ := nd
  obtain ⟨ndAY,ndBY,-⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have py₂ : (legs (M.vertex (M.face d))).Perm
      (root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) := by
    have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [hry] at p
    exact p
  have col := W.coloured
  have olt : o < M.count := ((M.mem_blackDarts o).mp oB).1
  have elt : M.face d < M.count := ((M.mem_blackDarts _).mp eB).1
  have so : M.shore o = M.shore (M.face d) := shore_of_vertex col W.shored olt elt hy
  -- the root of `o` is one of the other legs at the hub
  have ro : root o ∈ tag1OthersY M legs root d := by
    have p := roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
      (tag1OthersY M legs root d) (W.copyLegs _ vy) py₂ eB ayB rfl vay eay
    exact p.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,by simp [hy,oe,oay]⟩))
  -- the words of the preparation of the hub and the strips it moved
  have Yw := T.tag2_yWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  obtain ⟨wrY,wAY,oAY,pAY,wBY,oBY,pBY,wO⟩ := Yw
  have PK := T.tag2_stripPortKeep M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
  have restW := T.tag2_restWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP o oB od oe oay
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
      (tag2ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
    unfold tag2ChainCY
    rw [revChain_fst,clearChain_fst]
    exact List.mem_reverse.mpr (List.mem_cons_of_mem _ r₂mem)
  obtain ⟨lC,hlC,lC₃,-,lC₁,lC₂,lCleg,-⟩ := clearLinks_lookup (sweepName b (tag2StepY M hostIn fringe d b) 0)
    (tag2ChainCY M hostIn legs root stem fringe d b) _ cyFst
  -- the strips of the first two clearings at `o` are nodes moved by the preparation
  have nodeA : stripNode (T.strip (M.shore (M.face d))) (root o) lA.1 lA.2.1
      (clearLeg (tag1ChainAY M legs root d b) (root o)) ∈
      T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b := by
    refine List.mem_append_left _ ?_
    rw [← T.tag1ChainAY_sum M legs root d b ndAY]
    refine List.mem_flatMap.mpr ⟨root o,List.mem_reverse.mpr ro,?_⟩
    rw [clearLink_node _ _ _ _ lA hlA lA₃ lA₄]
    exact List.mem_singleton_self _
  have nodeB : stripNode (T.strip (M.shore (M.face d))) (clearLeg (tag1ChainAY M legs root d b) (root o)) lB.1 lB.2.1
      (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) ∈
      T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b := by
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
  have wA : ∀ y ∈ sweepName b 5 0 :: (clearChain b 5 (root (M.rot (M.rot (M.face d))) ::
      tag1OthersY M legs root d).reverse 0).map (·.2.2), ∀ p ∈ (stripNode (T.strip (M.shore (M.face d))) (root o)
        lA.1 lA.2.1 (clearLeg (tag1ChainAY M legs root d b) (root o))).2, p.1 = y →
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) y =
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 5 0) := by
    intro y hy p hp e
    rw [← e,(PK _ nodeA p.1 p.2 hp).2,e]
    exact (wAY y hy).2
  have wB : ∀ y ∈ sweepName b 6 0 :: (clearChain b 6 (tag1RestY M legs root d b ++
      [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0).map (·.2.2),
      ∀ p ∈ (stripNode (T.strip (M.shore (M.face d))) (clearLeg (tag1ChainAY M legs root d b) (root o)) lB.1 lB.2.1
        (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))).2,
      p.1 = y → macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) y =
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 6 0) := by
    intro y hy p hp e
    rw [← e,(PK _ nodeB p.1 p.2 hp).2,e]
    exact (wBY y hy).2
  -- the old stem keeps its words
  have cw₀ : ChainWords (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
      (T.L.strand (M.shore (M.face d))) (root o) (stem o) := by
    have c := W.chains o oB
    rw [so] at c
    exact ChainWords.of_eqOn (fun e he => (restW e he).2) c
  -- assemble the stem
  have hR : tag2Root M hostIn legs root stem fringe d b o = clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)
      (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
    simp only [tag2Root,oay,hy,↓reduceIte]
  have hS : tag2Stem M hostIn legs root stem fringe d b o = lC :: lB :: lA :: stem o := by
    simp only [tag2Stem,oay,hy,↓reduceIte]
    rw [hlA,hlB,hlC]; rfl
  rw [hR,hS]
  refine chainWords_cons ?_ ?_ ?_
  · -- the new leg of the closing clearing
    have legMem : clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)
        (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) ∈
        (clearChain b (tag2StepY M hostIn fringe d b)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
      have h := lCleg
      unfold tag2ChainCY at h ⊢
      rw [revChain_new] at h
      exact List.mem_reverse.mp h
    exact (lCY _ legMem).2
  · -- the strip of the closing clearing
    have out : ∀ y ∈ (tag2ChainCY M hostIn legs root stem fringe d b).map (·.2.2),
        y ∈ sweepName b (tag2StepY M hostIn fringe d b) 0 :: (clearChain b (tag2StepY M hostIn fringe d b)
            ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2) :=
      fun y hy => by
        unfold tag2ChainCY at hy; rw [revChain_out] at hy; exact List.mem_cons_of_mem _ hy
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
              (root o)))).2 := (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact (PK _ nodeB _ _ p).2.trans (wO _ r₂mem)
    · -- the strip of the clearing of `ay`
      have w₁ := wB lB.1 lB₁' (lB.1,false) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have w₂ := wB lB.2.1 lB₂' (lB.2.1,true)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
      refine ⟨w₂.trans w₁.symm,?_,?_⟩
      · rw [w₁]; exact oBY
      · rw [w₁]; exact pBY
    · rw [lB₃]
      refine chainWords_cons ?_ ?_ ?_
      · -- the new leg of the first clearing
        have p : (clearLeg (tag1ChainAY M legs root d b) (root o),false) ∈
            (stripNode (T.strip (M.shore (M.face d))) (root o) lA.1 lA.2.1
              (clearLeg (tag1ChainAY M legs root d b) (root o))).2 :=
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact (PK _ nodeA _ _ p).2.trans (wrY _ r₁mem).2
      · -- the strip of the first clearing
        have w₁ := wA lA.1 lA₁' (lA.1,false) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have w₂ := wA lA.2.1 lA₂' (lA.2.1,true)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        refine ⟨w₂.trans w₁.symm,?_,?_⟩
        · rw [w₁]; exact oAY
        · rw [w₁]; exact pAY
      · rw [lA₃]; exact cw₀

/-- **The stems after the black leaf petal carry their words** (Section 14), given the words of
the clearing that closes the face at the hub. -/
theorem tag2_chains (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (lCY : ∀ x ∈ (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1),
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x = [(T.L.strand (M.shore (M.face d)),false)])
    (wCY : ∀ y ∈ sweepName b (tag2StepY M hostIn fringe d b) 0 :: (clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2),
      y ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
            (sweepName b (tag2StepY M hostIn fringe d b) 0))
    (oCY : ∀ a ∈ macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (sweepName b (tag2StepY M hostIn fringe d b) 0), a.1 ∈ T.oldLetters)
    (pCY : PathChain T.letterPath 1 (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (sweepName b (tag2StepY M hostIn fringe d b) 0)))
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ChainWords (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)) T.oldLetters
      T.letterPath (T.L.strand (M'.shore k)) (rootPetal M hostIn legs root stem fringe d b k)
      (stemPetal M hostIn legs root stem fringe d b k) := by
  intro k hk
  have col := W.coloured
  obtain ⟨klt,oB,od,oe⟩ := tag2_survivor col W.shored bl step hk
  obtain ⟨-,inB,vay,-,-,-,say,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have elt : M.face d < M.count := ((M.mem_blackDarts _).mp eB).1
  rw [step.shore k klt]
  show ChainWords _ _ _ (T.L.strand (M.shore (srcA M d k))) (tag2Root M hostIn legs root stem fringe d b (srcA M d k))
    (tag2Stem M hostIn legs root stem fringe d b (srcA M d k))
  generalize srcA M d k = o at oB od oe
  have olt : o < M.count := ((M.mem_blackDarts o).mp oB).1
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · -- the bare corner `ay`: the first strip of the closing clearing on its corner leg
    subst h₂
    rw [say]
    have rFst : (tag1SideY M legs root stem d b).r ∈ (tag2ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag2ChainCY
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr List.mem_cons_self
    obtain ⟨l,hl,l₃,-,l₁,l₂,lleg,-⟩ := clearLinks_lookup (sweepName b (tag2StepY M hostIn fringe d b) 0)
      (tag2ChainCY M hostIn legs root stem fringe d b) _ rFst
    have hR : tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) =
        clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r := by
      simp only [tag2Root,↓reduceIte]; rfl
    have hS : tag2Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) = [l] := by
      simp only [tag2Stem,↓reduceIte]
      have e : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) =
          (tag1SideY M legs root stem d b).r := rfl
      rw [e,hl]; rfl
    rw [hR,hS]
    refine chainWords_cons ?_ ?_ ?_
    · have legMem : clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r ∈
          (clearChain b (tag2StepY M hostIn fringe d b)
            ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
        have h := lleg
        unfold tag2ChainCY at h ⊢
        rw [revChain_new] at h
        exact List.mem_reverse.mp h
      exact (lCY _ legMem).2
    · have out : ∀ y ∈ (tag2ChainCY M hostIn legs root stem fringe d b).map (·.2.2),
          y ∈ sweepName b (tag2StepY M hostIn fringe d b) 0 :: (clearChain b (tag2StepY M hostIn fringe d b)
              ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.2) :=
        fun y hy => by
          unfold tag2ChainCY at hy; rw [revChain_out] at hy; exact List.mem_cons_of_mem _ hy
      have w₁ := (wCY l.1 (by
        rcases List.mem_cons.mp l₁ with h | h
        · rw [h]; exact List.mem_cons_self
        · exact out _ h)).2
      have w₂ := (wCY l.2.1 (out _ l₂)).2
      refine ⟨w₂.trans w₁.symm,?_,?_⟩
      · rw [w₁]; exact oCY
      · rw [w₁]; exact pCY
    · rw [l₃]
      refine ⟨fun e he => ?_,fun l' hl' => absurd hl' List.not_mem_nil⟩
      simp only [linkLegs,List.mem_singleton] at he
      rw [he]
      exact (T.tag2_ayWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates).1.2
  by_cases hy : M.vertex o = M.vertex (M.face d)
  · rw [shore_of_vertex col W.shored olt elt hy]
    exact T.tag2_chainHub M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP lCY wCY oCY pCY o
      oB od oe h₂ hy
  · have hR : tag2Root M hostIn legs root stem fringe d b o = root o := by
      simp only [tag2Root,h₂,hy,↓reduceIte]
    have hS : tag2Stem M hostIn legs root stem fringe d b o = stem o := by
      simp only [tag2Stem,h₂,hy,↓reduceIte]
    rw [hR,hS]
    have restW := T.tag2_restWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP o oB od oe
      h₂
    exact ChainWords.of_eqOn (fun e he => (restW e he).2) (W.chains o oB)

end ReplayTable

end SymPlGH.Record.Direct
