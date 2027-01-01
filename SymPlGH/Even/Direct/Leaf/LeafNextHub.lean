module

public import SymPlGH.Even.Direct.Leaf.LeafNextMerge

/-!
# The stems at the hub after the black leaf petal

See Section 14. The preparation of the hub of the black leaf petal is
that of the endpoint `y` of the black bigon: the corner of `e` is cleared onto the bare corner `ay` and the other legs
(step 5), then `ay` onto the other legs and `e` (step 6); the closing clears the strip of `e` onto `ay` and the other
legs at the step `tag2StepY`. The old legs of the three clearings are distinct (`tag2_nds`). After the move the stem of
a dart at the hub other than `e` and `ay` is the strip of each of the three clearings followed by its old stem
(`tag2Stem_y`), the stem of `ay` is the first strip of the closing clearing (`tag2Stem_ay`) and the other stems are kept
(`tag2Stem_rest`); summed over the darts at the hub, the moved strips are the three moved chains (`tag2_sumY`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Stems

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- **The stem of a dart at the hub after the black leaf petal**: the strips of the three clearings there, then its old
stem. -/
theorem tag2Stem_y (label o : ℕ) (h₂ : o ≠ M.rot (M.rot (M.face d))) (hy : M.vertex o = M.vertex (M.face d)) :
    linkNodes label (tag2Root M hostIn legs root stem fringe d b o) (tag2Stem M hostIn legs root stem fringe d b o) =
      linkNodes label (clearLeg (tag2ChainCY M hostIn legs root stem fringe d b)
          (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))))
        ((clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
          (tag2ChainCY M hostIn legs root stem fringe d b)).lookup (clearLeg (tag1ChainBY M legs root stem d b)
            (clearLeg (tag1ChainAY M legs root d b) (root o)))).toList ++
      linkNodes label (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))
        ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup
          (clearLeg (tag1ChainAY M legs root d b) (root o))).toList ++
      linkNodes label (clearLeg (tag1ChainAY M legs root d b) (root o))
        ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup (root o)).toList ++
      linkNodes label (root o) (stem o) := by
  simp only [tag2Root,tag2Stem,h₂,hy,↓reduceIte]
  rw [List.append_assoc,List.append_assoc,linkNodes_clearPrefix,linkNodes_clearPrefix,linkNodes_clearPrefix]
  simp only [List.append_assoc]

/-- The stem of a dart away from the hub is kept by the black leaf petal. -/
theorem tag2Stem_rest (label o : ℕ) (h₂ : o ≠ M.rot (M.rot (M.face d))) (hny : M.vertex o ≠ M.vertex (M.face d)) :
    linkNodes label (tag2Root M hostIn legs root stem fringe d b o) (tag2Stem M hostIn legs root stem fringe d b o) =
      linkNodes label (root o) (stem o) := by
  simp only [tag2Root,tag2Stem,h₂,hny,↓reduceIte]

/-- The stem of the bare corner `ay` after the black leaf petal: the first strip of the closing clearing at the hub. -/
theorem tag2Stem_ay (label : ℕ) :
    linkNodes label (tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
        (tag2Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) =
      linkNodes label (clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r)
        ((clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
          (tag2ChainCY M hostIn legs root stem fringe d b)).lookup (tag1SideY M legs root stem d b).r).toList := by
  simp only [tag2Root,tag2Stem,↓reduceIte]
  rfl

end Stems

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The strips moved by the clearing that closes the face at the hub, read at the legs there. -/
theorem tag2ChainCY_sum (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (nd : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup) :
    (((tag1SideY M legs root stem d b).others.reverse ++ [(tag1SideY M legs root stem d b).r]).flatMap
        fun o => linkNodes (T.strip (M.shore (M.face d))) (clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) o)
          ((clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
            (tag2ChainCY M hostIn legs root stem fringe d b)).lookup o).toList) =
      stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
        (tag2ChainCY M hostIn legs root stem fringe d b) := by
  have h := revChain_sum (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
    (clearChain b (tag2StepY M hostIn fringe d b)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
    (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst,List.reverse_cons] at h
  exact h

/-- **The old legs of the three clearings at the hub of the black leaf petal are distinct** (Lemma 14.9): the other legs
at the hub and the root of the bare corner are distinct, the new legs of a clearing are distinct names of its step,
and the corner legs lie below the base. -/
theorem tag2_nds (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup ∧
    (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup ∧
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup := by
  obtain ⟨-,inB,vay,-,-,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have py₂ : (legs (M.vertex (M.face d))).Perm
      (root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) := by
    have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [W.tag2_hry bl hub] at p
    exact p
  obtain ⟨-,ndM,-⟩ := blackLeaf_separation T m hostIn legs physical old root stem fringe W d bl _ ayB vay hub
    (tag1OthersY M legs root d) py₂
  have ndY : (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d).Nodup :=
    nodup_of_count_le ndM fun x => by
      rw [linkLegs_eq_cons_tail (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))]
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
  have legLow : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) < b := fun i hi => by
    rw [W.ends i hi]; exact hb _ (W.names_of_black T hi).1
  have newGe : ∀ t j, b ≤ sweepName b t j := fun t j => sweepName_ge b t j
  refine ⟨((List.perm_append_singleton _ _).trans (List.Perm.cons _ (List.reverse_perm _))).nodup_iff.mpr ndY,?_,?_⟩
  · -- the second clearing at the hub
    obtain ⟨nd,names⟩ := clearChain_new_nodup b 5 (tag1OthersY M legs root d).reverse 0
    have hR : (tag1RestY M legs root d b).reverse =
        (clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.2.1) := by
      unfold tag1RestY; rw [List.reverse_reverse]
    rw [hR]
    refine List.nodup_cons.mpr ⟨fun h => ?_,nd⟩
    obtain ⟨j,-,e⟩ := names _ h
    have := legLow _ eB
    have := newGe 5 j
    omega
  · -- the closing clearing at the hub
    obtain ⟨nd,names⟩ := clearChain_new_nodup b 6 (tag1RestY M legs root d b).reverse 2
    show (linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ::
      ((clearChain b 6 (tag1RestY M legs root d b).reverse 2).map (·.2.1)).reverse).Nodup
    refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_reverse.mpr nd⟩
    obtain ⟨j,-,e⟩ := names _ (List.mem_reverse.mp h)
    have := legLow _ ayB
    have := newGe 6 j
    omega

/-- **The stems at the hub after the black leaf petal**: with the stem of `ay`, the stems of the darts at the hub other
than `e` and `ay` are the chains moved by the second clearing and the closing there, the strips the first clearing
moved onto them, and their old stems. -/
theorem tag2_sumY (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    (linkNodes (T.strip (M.shore (M.face d))) (tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
        (tag2Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) ++
      (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
        i ≠ M.rot (M.rot (M.face d)))).flatMap
        fun o => linkNodes (T.strip (M.shore (M.face d))) (tag2Root M hostIn legs root stem fringe d b o)
          (tag2Stem M hostIn legs root stem fringe d b o)).Perm
      (stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
          (tag2ChainCY M hostIn legs root stem fringe d b) ++
        T.tag1StripsBY M legs root d b ++ T.tag1StripsAY M legs root d b ++
        (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
          i ≠ M.rot (M.rot (M.face d)))).flatMap fun o =>
            linkNodes (T.strip (M.shore (M.face d))) (root o) (stem o)) := by
  obtain ⟨ndAY,ndBY,ndCY⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  obtain ⟨nd3,inB,vay,-,-,-,-,-,vyR,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd := nd3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨-,eay⟩ := nd
  have py₂ : (legs (M.vertex (M.face d))).Perm
      (root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) := by
    have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [W.tag2_hry bl hub] at p
    exact p
  set L := T.strip (M.shore (M.face d)) with hL
  set Sy := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
    i ≠ M.rot (M.rot (M.face d))) with hSy
  have memSy : ∀ o ∈ Sy, M.vertex o = M.vertex (M.face d) ∧ o ≠ M.face d ∧ o ≠ M.rot (M.rot (M.face d)) :=
    fun o ho => by simpa using (List.mem_filter.mp ho).2
  -- the roots at the hub
  have rootsY : (Sy.map root).Perm (tag1OthersY M legs root d) :=
    roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
      (tag1OthersY M legs root d) (W.copyLegs _ vyR) py₂ eB ayB rfl vay eay
  -- the strips each clearing writes at an old leg
  set gA : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainAY M legs root d b) r)
    ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup r).toList with hgA
  set gB : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainBY M legs root stem d b) r)
    ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup r).toList with hgB
  set gC : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag2ChainCY M hostIn legs root stem fringe d b) r)
    ((clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
      (tag2ChainCY M hostIn legs root stem fringe d b)).lookup r).toList with hgC
  -- the per-dart decomposition
  have dec : ∀ o ∈ Sy, linkNodes L (tag2Root M hostIn legs root stem fringe d b o)
      (tag2Stem M hostIn legs root stem fringe d b o) =
        gC (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) ++
        gB (clearLeg (tag1ChainAY M legs root d b) (root o)) ++ gA (root o) ++ linkNodes L (root o) (stem o) :=
    fun o ho => tag2Stem_y M hostIn legs root stem fringe d b L o (memSy o ho).2.2 (memSy o ho).1
  rw [List.flatMap_congr dec]
  -- the strips of the first clearing
  have sA : (Sy.flatMap fun o => gA (root o)).Perm (T.tag1StripsAY M legs root d b) := by
    rw [← List.flatMap_map]
    refine (rootsY.flatMap_right gA).trans ((List.reverse_perm _).symm.flatMap_right gA |>.trans (List.Perm.of_eq ?_))
    exact T.tag1ChainAY_sum M legs root d b ndAY
  -- the strips of the second clearing
  have sB : (Sy.flatMap fun o => gB (clearLeg (tag1ChainAY M legs root d b) (root o))).Perm
      (T.tag1StripsBY M legs root d b) := by
    have e : (Sy.flatMap fun o => gB (clearLeg (tag1ChainAY M legs root d b) (root o))) =
        ((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).flatMap gB := by
      rw [List.flatMap_map,List.flatMap_map]
    rw [e]
    have p : ((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).Perm (tag1RestY M legs root d b) := by
      rw [← tag1ChainAY_legs M legs root d b ndAY]; exact rootsY.map _
    refine (p.flatMap_right gB).trans ((List.reverse_perm _).symm.flatMap_right gB |>.trans (List.Perm.of_eq ?_))
    exact T.tag1ChainBY_sum M legs root stem d b ndBY
  -- the strips of the closing clearing, with the one at `ay`
  have sC : (gC (tag1SideY M legs root stem d b).r ++ Sy.flatMap fun o => gC (clearLeg
      (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))).Perm
      (stripChain L (sweepName b (tag2StepY M hostIn fringe d b) 0)
        (tag2ChainCY M hostIn legs root stem fringe d b)) := by
    have e : (Sy.flatMap fun o => gC (clearLeg (tag1ChainBY M legs root stem d b)
        (clearLeg (tag1ChainAY M legs root d b) (root o)))) =
        (((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).map
          (clearLeg (tag1ChainBY M legs root stem d b))).flatMap gC := by
      rw [List.flatMap_map,List.flatMap_map,List.flatMap_map]
    rw [e]
    have p : (((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).map
        (clearLeg (tag1ChainBY M legs root stem d b))).Perm (tag1SideY M legs root stem d b).others := by
      rw [← tag1ChainBY_legs M legs root stem d b ndBY,← tag1ChainAY_legs M legs root d b ndAY]
      exact (rootsY.map _).map _
    have s := T.tag2ChainCY_sum M hostIn legs root stem fringe d b ndCY
    rw [← s,List.flatMap_append,List.flatMap_singleton]
    refine List.perm_append_comm.trans (List.Perm.append_right _ ?_)
    exact (p.flatMap_right gC).trans ((List.reverse_perm _).symm.flatMap_right gC)
  -- assembly
  have hay : linkNodes L (tag2Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
      (tag2Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) =
        gC (tag1SideY M legs root stem d b).r := tag2Stem_ay M hostIn legs root stem fringe d b L
  rw [hay]
  have split := flatMap_append_perm (fun o => gC (clearLeg (tag1ChainBY M legs root stem d b)
    (clearLeg (tag1ChainAY M legs root d b) (root o))) ++ gB (clearLeg (tag1ChainAY M legs root d b) (root o)) ++
      gA (root o)) (fun o => linkNodes L (root o) (stem o)) Sy
  have split₂ := flatMap_append_perm (fun o => gC (clearLeg (tag1ChainBY M legs root stem d b)
    (clearLeg (tag1ChainAY M legs root d b) (root o))) ++ gB (clearLeg (tag1ChainAY M legs root d b) (root o)))
    (fun o => gA (root o)) Sy
  have split₃ := flatMap_append_perm (fun o => gC (clearLeg (tag1ChainBY M legs root stem d b)
    (clearLeg (tag1ChainAY M legs root d b) (root o))))
    (fun o => gB (clearLeg (tag1ChainAY M legs root d b) (root o))) Sy
  rw [List.perm_iff_count]
  intro v
  have c₁ := split.count_eq v
  have c₂ := split₂.count_eq v
  have c₃ := split₃.count_eq v
  have cA := sA.count_eq v
  have cB := sB.count_eq v
  have cC := sC.count_eq v
  simp only [List.count_append] at c₁ c₂ c₃ cA cB cC ⊢
  omega

end ReplayTable

end SymPlGH.Record.Direct
