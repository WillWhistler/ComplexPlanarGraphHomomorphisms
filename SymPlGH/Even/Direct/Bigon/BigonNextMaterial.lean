module

public import SymPlGH.Even.Direct.Bigon.BigonNextPhys
public import SymPlGH.Even.Direct.Bigon.BigonSlide

/-!
# The physical material after the black bigon move

See Lemma 14.9. Summed over the darts at `x`, the strips the three clearings there
moved onto the other legs are the three moved chains, the bare corner `bx` holding the last strip of the closing one
(`tag1_sumX`); likewise at `y` (`tag1_sumY`). So the stems and fringe leaves of the darts after the cut are the stems
away from the move, the renamed fringe leaves, the slid leaves and the moved chains (`tag1_physical`).

* `stripChain_portCases`, `clearChain_new_nodup`: the ribbons of a moved chain; its new legs are distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The ports of a moved chain of strips, by kind (`stripChain_ports`): its incoming wire, its old legs, its new legs
and its outgoing wires. -/
theorem stripChain_portCases (label yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) : ∀ v ∈ stripChain label yIn ts, ∀ p ∈ v.2,
    p.1 = yIn ∨ p.1 ∈ ts.map (·.1) ∨ p.1 ∈ ts.map (·.2.1) ∨ p.1 ∈ ts.map (·.2.2) := fun v hv p hp => by
  rcases List.mem_cons.mp (stripChain_ports label ts yIn v hv p hp) with h | h
  · exact Or.inl h
  · unfold chainNames at h
    obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨t,ht,hx.symm⟩))
    · exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨t,ht,hx.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨t,ht,hx.symm⟩)))

/-- The new legs of a clearing chain are distinct names of its step, above its first slot. -/
theorem clearChain_new_nodup (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ),
    ((clearChain base K os i).map (·.2.1)).Nodup ∧
      ∀ x ∈ (clearChain base K os i).map (·.2.1), ∃ j, i < j ∧ x = sweepName base K j
  | [], _ => by simp [clearChain]
  | o :: os, i => by
      obtain ⟨nd,mem⟩ := clearChain_new_nodup base K os (i+2)
      simp only [clearChain,List.map_cons,List.nodup_cons,List.mem_cons]
      refine ⟨⟨fun h => ?_,nd⟩,fun x hx => ?_⟩
      · obtain ⟨j,hj,e⟩ := mem _ h
        have := (sweepName_injective base e).2; omega
      · rcases hx with rfl | hx
        · exact ⟨i+1,by omega,rfl⟩
        · obtain ⟨j,hj,e⟩ := mem x hx
          exact ⟨j,by omega,e⟩

/-- The outgoing wires of a clearing chain are names of its step above its first slot. -/
theorem clearChain_out_mem (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), ∀ x ∈ (clearChain base K os i).map (·.2.2),
    ∃ j, i < j ∧ x = sweepName base K j
  | [], _, x, hx => by simp [clearChain] at hx
  | o :: os, i, x, hx => by
      simp only [clearChain,List.map_cons,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨i+2,by omega,rfl⟩
      · obtain ⟨j,hj,e⟩ := clearChain_out_mem base K os (i+2) x hx
        exact ⟨j,by omega,e⟩

/-- The roots of the darts at a vertex other than two of them are the other legs of its COPY node. -/
theorem roots_others_perm (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (v a c : ℕ) (os : List ℕ)
    (hl : (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (ho : (legs v).Perm (root a :: root c :: os)) (ha : a ∈ M.blackDarts) (hc : c ∈ M.blackDarts)
    (va : M.vertex a = v) (vc : M.vertex c = v) (ac : a ≠ c) :
    ((M.blackDarts.filter fun i => decide (M.vertex i = v ∧ i ≠ a ∧ i ≠ c)).map root).Perm os := by
  have sp := perm_split (M.blackDarts.filter fun i => M.vertex i = v) [a,c] (M.blackDarts_nodup.filter _)
    (List.nodup_cons.mpr ⟨by simpa using ac,List.nodup_singleton _⟩) (by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact List.mem_filter.mpr ⟨ha,by simpa using va⟩
      · exact List.mem_filter.mpr ⟨hc,by simpa using vc⟩)
  have ef : ((M.blackDarts.filter fun i => M.vertex i = v).filter fun x => decide (x ∉ [a,c])) =
      M.blackDarts.filter fun i => decide (M.vertex i = v ∧ i ≠ a ∧ i ≠ c) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases h₁ : M.vertex i = v <;> by_cases h₂ : i = a <;> by_cases h₃ : i = c <;> simp [h₁,h₂,h₃]
  rw [ef] at sp
  have p := (ho.symm.trans hl).trans (sp.map root)
  simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at p
  exact ((p.cons_inv).cons_inv).symm

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The stems at `x` after the black bigon move**: with the stem of `bx`, the stems of the darts at `x` other than
`d` and `bx` are the chains moved by the second clearing and the closing there, the strips the first clearing moved onto
them, and their old stems. -/
theorem tag1_sumX (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndCX : ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]).Nodup) :
    (linkNodes (T.strip (M.shore d)) (tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))))
        (tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d)))) ++
      (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex d ∧ i ≠ d ∧ i ≠
          M.rotBefore (M.pair (M.face d)))).flatMap
        fun o => linkNodes (T.strip (M.shore d)) (tag1Root M hostIn legs root stem fringe d b o)
          (tag1Stem M hostIn legs root stem fringe d b o)).Perm
      (stripChain (T.strip (M.shore d)) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
          (tag1ChainCX M hostIn legs root stem fringe d b) ++
        T.tag1StripsBX M legs root d b ++ T.tag1StripsAX M legs root d b ++
        (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex d ∧ i ≠ d ∧ i ≠
            M.rotBefore (M.pair (M.face d)))).flatMap
          fun o => linkNodes (T.strip (M.shore d)) (root o) (stem o)) := by
  have col := W.coloured
  obtain ⟨nd4,inB,vbx,vay,vde,-,se',-,-,vxR,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨⟨-,dbx,-⟩,-,-⟩ := nd
  set L := T.strip (M.shore d) with hL
  set Sx := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex d ∧ i ≠ d ∧ i ≠ M.rotBefore (M.pair (M.face d)))
    with hSx
  have memSx : ∀ o ∈ Sx, M.vertex o = M.vertex d ∧ o ≠ d ∧ o ≠ M.rotBefore (M.pair (M.face d)) := fun o ho => by
    simpa using (List.mem_filter.mp ho).2
  -- the roots at `x`
  have rootsX : (Sx.map root).Perm (tag1OthersX M legs root d) :=
    roots_others_perm M legs root (M.vertex d) d (M.rotBefore (M.pair (M.face d))) (tag1OthersX M legs root d)
      (W.copyLegs _ vxR) (tag1_legsPerm M legs root d hrx hry).1 dB bxB rfl vbx dbx
  -- the strips each clearing writes at an old leg
  set gA : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainAX M legs root d b) r)
    ((clearLinks (sweepName b 2 0) (tag1ChainAX M legs root d b)).lookup r).toList with hgA
  set gB : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainBX M legs root stem fringe d b) r)
    ((clearLinks (sweepName b 3 0) (tag1ChainBX M legs root stem fringe d b)).lookup r).toList with hgB
  set gC : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) r)
    ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (tag1ChainCX M hostIn legs root stem fringe d b)).lookup r).toList with hgC
  -- the per-dart decomposition
  have dec : ∀ o ∈ Sx, linkNodes L (tag1Root M hostIn legs root stem fringe d b o)
      (tag1Stem M hostIn legs root stem fringe d b o) =
        gC (clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o))) ++
        gB (clearLeg (tag1ChainAX M legs root d b) (root o)) ++ gA (root o) ++ linkNodes L (root o) (stem o) :=
    fun o ho => tag1Stem_x M hostIn legs root stem fringe d b L o (memSx o ho).2.2
      (fun h => vde (by rw [← (memSx o ho).1,h,vay])) (memSx o ho).1
  rw [List.flatMap_congr dec]
  -- the strips of the first clearing
  have sA : (Sx.flatMap fun o => gA (root o)).Perm (T.tag1StripsAX M legs root d b) := by
    rw [← List.flatMap_map]
    refine (rootsX.flatMap_right gA).trans ((List.reverse_perm _).symm.flatMap_right gA |>.trans (List.Perm.of_eq ?_))
    exact T.tag1ChainAX_sum M legs root d b ndAX
  -- the strips of the second clearing
  have sB : (Sx.flatMap fun o => gB (clearLeg (tag1ChainAX M legs root d b) (root o))).Perm
      (T.tag1StripsBX M legs root d b) := by
    have e : (Sx.flatMap fun o => gB (clearLeg (tag1ChainAX M legs root d b) (root o))) =
        ((Sx.map root).map (clearLeg (tag1ChainAX M legs root d b))).flatMap gB := by
      rw [List.flatMap_map,List.flatMap_map]
    rw [e]
    have p : ((Sx.map root).map (clearLeg (tag1ChainAX M legs root d b))).Perm (tag1RestX M legs root d b) := by
      rw [← tag1ChainAX_legs M legs root d b ndAX]; exact rootsX.map _
    refine (p.flatMap_right gB).trans ((List.reverse_perm _).symm.flatMap_right gB |>.trans (List.Perm.of_eq ?_))
    exact T.tag1ChainBX_sum M legs root stem fringe d b ndBX
  -- the strips of the closing clearing, with the one at `bx`
  have sC : (gC (tag1SideX M legs root stem fringe d b).r ++ Sx.flatMap fun o => gC (clearLeg
      (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o)))).Perm
      (stripChain L (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
        (tag1ChainCX M hostIn legs root stem fringe d b)) := by
    have e : (Sx.flatMap fun o => gC (clearLeg (tag1ChainBX M legs root stem fringe d b)
        (clearLeg (tag1ChainAX M legs root d b) (root o)))) =
        (((Sx.map root).map (clearLeg (tag1ChainAX M legs root d b))).map
          (clearLeg (tag1ChainBX M legs root stem fringe d b))).flatMap gC := by
      rw [List.flatMap_map,List.flatMap_map,List.flatMap_map]
    rw [e]
    have p : (((Sx.map root).map (clearLeg (tag1ChainAX M legs root d b))).map
        (clearLeg (tag1ChainBX M legs root stem fringe d b))).Perm (tag1SideX M legs root stem fringe d b).others := by
      rw [← tag1ChainBX_legs M legs root stem fringe d b ndBX,← tag1ChainAX_legs M legs root d b ndAX]
      exact (rootsX.map _).map _
    have lab : T.strip (!M.shore (M.face d)) = L := by rw [hL,se']; simp
    have s := T.tag1ChainCX_sum M hostIn legs root stem fringe d b ndCX
    rw [lab] at s
    rw [← s,List.flatMap_cons]
    exact List.Perm.append_left _ ((p.flatMap_right gC).trans ((List.reverse_perm _).symm.flatMap_right gC))
  -- assembly
  have hbx : linkNodes L (tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))))
      (tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d)))) =
        gC (tag1SideX M legs root stem fringe d b).r := tag1Stem_bx M hostIn legs root stem fringe d b L
  rw [hbx]
  have split := flatMap_append_perm (fun o => gC (clearLeg (tag1ChainBX M legs root stem fringe d b)
    (clearLeg (tag1ChainAX M legs root d b) (root o))) ++ gB (clearLeg (tag1ChainAX M legs root d b) (root o)) ++
      gA (root o)) (fun o => linkNodes L (root o) (stem o)) Sx
  have split₂ := flatMap_append_perm (fun o => gC (clearLeg (tag1ChainBX M legs root stem fringe d b)
    (clearLeg (tag1ChainAX M legs root d b) (root o))) ++ gB (clearLeg (tag1ChainAX M legs root d b) (root o)))
    (fun o => gA (root o)) Sx
  have split₃ := flatMap_append_perm (fun o => gC (clearLeg (tag1ChainBX M legs root stem fringe d b)
    (clearLeg (tag1ChainAX M legs root d b) (root o))))
        (fun o => gB (clearLeg (tag1ChainAX M legs root d b) (root o))) Sx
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

/-- **The stems at `y` after the black bigon move**: with the stem of `ay`, the stems of the darts at `y` other than
`e` and `ay` are the chains moved by the second clearing and the closing there, the strips the first clearing moved onto
them, and their old stems. -/
theorem tag1_sumY (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (ndCY : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup) :
    (linkNodes (T.strip (M.shore (M.face d))) (tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
        (tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) ++
      (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
        i ≠ M.rot (M.rot (M.face d)))).flatMap
        fun o => linkNodes (T.strip (M.shore (M.face d))) (tag1Root M hostIn legs root stem fringe d b o)
          (tag1Stem M hostIn legs root stem fringe d b o)).Perm
      (stripChain (T.strip (M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
          (tag1ChainCY M hostIn legs root stem fringe d b) ++
        T.tag1StripsBY M legs root d b ++ T.tag1StripsAY M legs root d b ++
        (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
          i ≠ M.rot (M.rot (M.face d)))).flatMap fun o =>
              linkNodes (T.strip (M.shore (M.face d))) (root o) (stem o)) := by
  have col := W.coloured
  obtain ⟨nd4,inB,vbx,vay,vde,-,-,-,-,-,vyR⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨-,⟨-,eay⟩,bxay⟩ := nd
  set L := T.strip (M.shore (M.face d)) with hL
  set Sy := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
    i ≠ M.rot (M.rot (M.face d))) with hSy
  have memSy : ∀ o ∈ Sy, M.vertex o = M.vertex (M.face d) ∧ o ≠ M.face d ∧ o ≠ M.rot (M.rot (M.face d)) :=
    fun o ho => by simpa using (List.mem_filter.mp ho).2
  -- the roots at `y`
  have rootsY : (Sy.map root).Perm (tag1OthersY M legs root d) :=
    roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
      (tag1OthersY M legs root d) (W.copyLegs _ vyR) (tag1_legsPerm M legs root d hrx hry).2 eB ayB rfl vay eay
  -- the strips each clearing writes at an old leg
  set gA : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainAY M legs root d b) r)
    ((clearLinks (sweepName b 5 0) (tag1ChainAY M legs root d b)).lookup r).toList with hgA
  set gB : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainBY M legs root stem d b) r)
    ((clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup r).toList with hgB
  set gC : ℕ → List MacroVertex := fun r => linkNodes L (clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) r)
    ((clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
      (tag1ChainCY M hostIn legs root stem fringe d b)).lookup r).toList with hgC
  -- the per-dart decomposition
  have dec : ∀ o ∈ Sy, linkNodes L (tag1Root M hostIn legs root stem fringe d b o)
      (tag1Stem M hostIn legs root stem fringe d b o) =
        gC (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) ++
        gB (clearLeg (tag1ChainAY M legs root d b) (root o)) ++ gA (root o) ++ linkNodes L (root o) (stem o) := by
    intro o ho
    have nx : M.vertex o ≠ M.vertex d := fun h => vde (h.symm.trans (memSy o ho).1)
    exact tag1Stem_y M hostIn legs root stem fringe d b L o (fun h => nx (by rw [h,vbx])) (memSy o ho).2.2 nx
      (memSy o ho).1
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
      (stripChain L (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
        (tag1ChainCY M hostIn legs root stem fringe d b)) := by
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
    have s := T.tag1ChainCY_sum M hostIn legs root stem fringe d b ndCY
    rw [← s,List.flatMap_append,List.flatMap_singleton]
    refine List.perm_append_comm.trans (List.Perm.append_right _ ?_)
    exact (p.flatMap_right gC).trans ((List.reverse_perm _).symm.flatMap_right gC)
  -- assembly
  have hay : linkNodes L (tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
      (tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) =
        gC (tag1SideY M legs root stem d b).r := tag1Stem_ay M hostIn legs root stem fringe d b L (Ne.symm bxay)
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

/-- **The renaming of the black bigon move fixes the names of its preparation**, and the merges fix the names of its
closing. -/
theorem tag1Rename_fix_steps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    (∀ K j, 1 ≤ K → K < 8 → tag1Merge M hostIn legs root stem fringe d b
      (tag1Track M hostIn legs root stem fringe d b (sweepName b K j)) = sweepName b K j) ∧
    (∀ K j, 1 ≤ K → (K < 8 ∨ 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K) →
      tag1Merge M hostIn legs root stem fringe d b (sweepName b K j) = sweepName b K j) := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbxb := hb _ (W.names_of_black T bxB).2
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e' => by
    have := sweepName_ge b k j; omega
  have img := sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (fun k' hk e => by have := (sweepName_injective b e).1; omega) (fun k' hk e => below _ hbxb k' 1 e)
    (fun e => below _ hbxb 0 4 e.symm)
  have μK : ∀ K j, 1 ≤ K → (K < 8 ∨ 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K) →
      tag1Merge M hostIn legs root stem fringe d b (sweepName b K j) = sweepName b K j := by
    intro K j h1 hK
    refine tag1Merge_fix M hostIn legs root stem fringe d b _ (fun e => ?_) (fun e => ?_)
    · have := (sweepName_injective b e).1; omega
    · rcases img with h | ⟨k',hk,hk',h⟩
      · have := (sweepName_injective b (e.trans h)).1; omega
      · have := (sweepName_injective b (e.trans h)).1; omega
  refine ⟨fun K j h1 h7 => ?_,μK⟩
  have τK : tag1Track M hostIn legs root stem fringe d b (sweepName b K j) = sweepName b K j :=
    sweepTrackName_fix _ b _ 8 _ _ _ _ (fun k' hk e => by have := (sweepName_injective b e).1; omega)
      (fun e => by have := (sweepName_injective b e).1; omega) (fun e => below _ hbxb K j e.symm)
  rw [τK]
  exact μK K j h1 (Or.inl h7)

/-- The black dart `pair (rot e)` before the bare corner `ay` in its face survives the cut, and its face successor is
`ay`. -/
theorem tag1_py (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) :
    M.pair (M.rot (M.face d)) ∈ M.blackDarts ∧ M.pair (M.rot (M.face d)) ≠ d ∧
      M.pair (M.rot (M.face d)) ≠ M.face d ∧ M.face (M.pair (M.rot (M.face d))) = M.rot (M.rot (M.face d)) := by
  have col := W.coloured
  obtain ⟨elt,eb,-,-,pe,-,-,rpe,rpd,-⟩ := bb.facts col
  obtain ⟨nd4,-,-,-,vde,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨-,⟨-,eay⟩,-⟩ := nd
  have rlt := col.rotLt _ elt
  have plt := col.pairLt _ rlt
  have rw' : M.black (M.rot (M.face d)) = false := by rw [col.black_rot _ elt,eb]; rfl
  have pb : M.black (M.pair (M.rot (M.face d))) = true := by rw [col.blackPair _ rlt,rw']; rfl
  refine ⟨(M.mem_blackDarts _).mpr ⟨plt,pb⟩,fun h => ?_,fun h => ?_,?_⟩
  · -- `pair (rot e) = d` would make `ay = e`
    have : M.rot (M.face d) = M.pair d := by
      have h' := congrArg M.pair h
      rwa [col.pairPair _ rlt] at h'
    exact eay (by rw [this,rpd])
  · -- `pair (rot e) = e` would put `e` at `x`
    have : M.rot (M.face d) = M.pair (M.face d) := by
      have h' := congrArg M.pair h
      rwa [col.pairPair _ rlt] at h'
    apply vde
    calc M.vertex d = M.vertex (M.rot (M.pair (M.face d))) := by rw [rpe]
      _ = M.vertex (M.pair (M.face d)) := col.vertex_rot _ pe
      _ = M.vertex (M.rot (M.face d)) := by rw [this]
      _ = M.vertex (M.face d) := col.vertex_rot _ elt
  · show M.rot (M.pair (M.pair (M.rot (M.face d)))) = _
    rw [col.pairPair _ rlt]

/-- The darts after the cut of a black bigon, read before the cut: the two bare corners, the other darts at `x`, those
at `y` and those away from both. -/
theorem tag1_survivors_split (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) :
    (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).Perm
      (M.rot (M.rot (M.face d)) :: M.rotBefore (M.pair (M.face d)) ::
        ((M.blackDarts.filter fun i => decide (M.vertex i = M.vertex d ∧ i ≠ d ∧ i ≠ M.rotBefore (M.pair (M.face d))))
            ++
         (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
           i ≠ M.rot (M.rot (M.face d)))) ++
         (M.blackDarts.filter fun i => decide (M.vertex i ≠ M.vertex d ∧ M.vertex i ≠ M.vertex (M.face d))))) := by
  obtain ⟨nd4,inB,vbx,vay,vde,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨⟨de,dbx,day⟩,⟨ebx,eay⟩,bxay⟩ := nd
  have ndB := M.blackDarts_nodup
  refine (List.perm_ext_iff_of_nodup (ndB.filter _) ?_).mpr fun i => ?_
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,?_⟩⟩
    · simp only [List.mem_cons,List.mem_append,List.mem_filter,decide_eq_true_eq,not_or,and_assoc]
      refine ⟨Ne.symm bxay,fun h => ?_,fun h => ?_,fun h => ?_⟩
      · exact vde (h.2.1.symm.trans vay)
      · exact h.2.2.2 rfl
      · exact h.2.2 vay
    · simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,not_or,and_assoc]
      refine ⟨fun h => h.2.2.2 rfl,fun h => vde (vbx.symm.trans h.2.1),fun h => h.2.1 vbx⟩
    · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndB.filter _,ndB.filter _,?_⟩,ndB.filter _,?_⟩
      · intro a ha c hc e
        subst e
        simp only [List.mem_filter,decide_eq_true_eq] at ha hc
        exact vde (ha.2.1.symm.trans hc.2.1)
      · intro a ha c hc e
        subst e
        simp only [List.mem_append,List.mem_filter,decide_eq_true_eq] at ha hc
        rcases ha with ha | ha
        · exact hc.2.1 ha.2.1
        · exact hc.2.2 ha.2.1
  · simp only [List.mem_cons,List.mem_append,List.mem_filter,decide_eq_true_eq,List.not_mem_nil,or_false,not_or]
    constructor
    · rintro ⟨iB,id,ie⟩
      by_cases hx : M.vertex i = M.vertex d
      · by_cases ib : i = M.rotBefore (M.pair (M.face d))
        · exact Or.inr (Or.inl ib)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨iB,hx,id,ib⟩)))
      · by_cases hy : M.vertex i = M.vertex (M.face d)
        · by_cases ia : i = M.rot (M.rot (M.face d))
          · exact Or.inl ia
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨iB,hy,ie,ia⟩)))
        · exact Or.inr (Or.inr (Or.inr ⟨iB,hx,hy⟩))
    · rintro (rfl | rfl | ((⟨iB,hx,id,-⟩ | ⟨iB,hy,ie,-⟩) | ⟨iB,hx,hy⟩))
      · exact ⟨ayB,Ne.symm day,Ne.symm eay⟩
      · exact ⟨bxB,Ne.symm dbx,Ne.symm ebx⟩
      · exact ⟨iB,id,fun h => vde (by rw [← hx,h])⟩
      · exact ⟨iB,fun h => vde (by rw [← hy,h]),ie⟩
      · exact ⟨iB,fun h => hx (by rw [h]),fun h => hy (by rw [h])⟩

/-- The darts after the cut of a black bigon, read before the cut: the two bare corners and the darts away from the
move. -/
theorem tag1_survivors_corners (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) :
    (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).Perm
      (M.rot (M.rot (M.face d)) :: M.rotBefore (M.pair (M.face d)) ::
        M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
          M.rot (M.rot (M.face d))])) := by
  obtain ⟨nd4,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨⟨-,dbx,day⟩,⟨ebx,eay⟩,bxay⟩ := nd
  have sp := perm_split (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]))
    [M.rot (M.rot (M.face d)),M.rotBefore (M.pair (M.face d))] (M.blackDarts_nodup.filter _)
    (List.nodup_cons.mpr ⟨by simpa using Ne.symm bxay,List.nodup_singleton _⟩) (by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · simp [ayB,Ne.symm day,Ne.symm eay]
      · simp [bxB,Ne.symm dbx,Ne.symm ebx])
  have ef : ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).filter fun x =>
      decide (x ∉ [M.rot (M.rot (M.face d)),M.rotBefore (M.pair (M.face d))])) =
      M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
        M.rot (M.rot (M.face d))]) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases a : i = d <;> by_cases c : i = M.face d <;> by_cases e : i = M.rotBefore (M.pair (M.face d)) <;>
      by_cases f : i = M.rot (M.rot (M.face d)) <;> simp [a,c,e,f]
  rw [ef] at sp
  exact sp

/-- **The physical material after the black bigon move** (Lemma 14.9): the stems and fringe leaves of the darts of the
live map after the cut are the renamed fringe leaves of the survivors, the stems away from `x` and `y`, the strips of
the
four clearings of the preparation, the slid leaves and the two chains moved by the closing. -/
theorem tag1_physical (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndCX : ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]).Nodup)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (ndCY : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (T.physicalBigon M M' hostIn legs root stem fringe d b).Perm
      ((((fringe (M.rotBefore (M.pair (M.face d)))).flatMap (FringeLeaf.nodes T) ++
          (fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
          (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
            M.rot (M.rot (M.face d))])).flatMap fun i => (fringe i).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b))) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
          M.rot (M.rot (M.face d))])).flatMap fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)) ++
        T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++
        T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b ++
        ((tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b)) ++
        ((tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b)) ++
        stripChain (T.strip (!M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
          (tag1ChainCX M hostIn legs root stem fringe d b) ++
        stripChain (T.strip (M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
            0)
          (tag1ChainCY M hostIn legs root stem fringe d b)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨nd4, inB, vbx, vay, vde, -, se', sbx, say, -, -⟩ :=
      blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨⟨-,dbx,day⟩,⟨ebx,eay⟩,bxay⟩ := nd
  obtain ⟨pyB,pyd,pye,-⟩ := T.tag1_py M m hostIn legs physical old root stem fringe W d bb
  have ltB : ∀ i ∈ M.blackDarts, i < M.count := fun i hi => ((M.mem_blackDarts i).mp hi).1
  -- the facts read from the lemmas, before the lists are named
  have split := T.tag1_survivors_split M m hostIn legs physical old root stem fringe W d bb
  have surv := T.tag1_survivors_corners M m hostIn legs physical old root stem fringe W d bb
  have sumX := T.tag1_sumX M m hostIn legs physical old root stem fringe W d bb b hrx hry ndAX ndBX ndCX
  have sumY := T.tag1_sumY M m hostIn legs physical old root stem fringe W d bb b hrx hry ndAY ndBY ndCY
  -- the stems and the fringe leaves after the move, read at the darts before the cut
  obtain ⟨A,hA⟩ : ∃ A : ℕ → List MacroVertex, A = fun o => linkNodes (T.strip (M.shore o))
      (tag1Root M hostIn legs root stem fringe d b o) (tag1Stem M hostIn legs root stem fringe d b o) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℕ → List MacroVertex, F = fun o =>
      (tag1Fringe M hostIn legs root stem fringe d b o).flatMap (FringeLeaf.nodes T) := ⟨_,rfl⟩
  have e₀ : T.physicalBigon M M' hostIn legs root stem fringe d b =
      (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).flatMap fun o => A o ++ F o := by
    subst hA hF
    unfold physicalBigon
    rw [← blackBigon_survivors col bb step,List.flatMap_map]
    refine List.flatMap_congr fun k hk => ?_
    obtain ⟨klt,-⟩ := blackBigon_survivor col bb step hk
    show linkNodes (T.strip (M'.shore k)) _ _ ++ _ = _
    rw [step.shore k klt]
    rfl
  rw [e₀]
  set S := M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) with hS
  set Sx := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex d ∧ i ≠ d ∧ i ≠ M.rotBefore (M.pair (M.face d)))
    with hSx
  set Sy := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
    i ≠ M.rot (M.rot (M.face d))) with hSy
  set Sr := M.blackDarts.filter fun i => decide (M.vertex i ≠ M.vertex d ∧ M.vertex i ≠ M.vertex (M.face d)) with hSr
  set S4 := M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
    M.rot (M.rot (M.face d))]) with hS4
  have S4split : S4.Perm (Sx ++ Sy ++ Sr) := (List.perm_cons _).mp ((List.perm_cons _).mp (surv.symm.trans split))
  have Snd : S.Nodup := M.blackDarts_nodup.filter _
  refine (flatMap_append_perm A F S).trans ?_
  -- the stems
  have stemsSplit : (S.flatMap A).Perm (A (M.rot (M.rot (M.face d))) ++ A (M.rotBefore (M.pair (M.face d))) ++
      Sx.flatMap A ++ Sy.flatMap A ++ Sr.flatMap A) := by
    refine (split.flatMap_right A).trans (List.Perm.of_eq ?_)
    simp only [List.flatMap_cons,List.flatMap_append,List.append_assoc]
  have shX : ∀ o ∈ Sx, M.shore o = M.shore d := fun o ho => shore_of_vertex col sh (ltB o (List.mem_filter.mp ho).1)
    (ltB d dB) (of_decide_eq_true (List.mem_filter.mp ho).2).1
  have shY : ∀ o ∈ Sy, M.shore o = M.shore (M.face d) := fun o ho => shore_of_vertex col sh
    (ltB o (List.mem_filter.mp ho).1) (ltB _ eB) (of_decide_eq_true (List.mem_filter.mp ho).2).1
  have AX : Sx.flatMap A = Sx.flatMap fun o => linkNodes (T.strip (M.shore d))
      (tag1Root M hostIn legs root stem fringe d b o)
      (tag1Stem M hostIn legs root stem fringe d b o) :=
    List.flatMap_congr fun o ho => by simp only [hA,shX o ho]
  have AY : Sy.flatMap A = Sy.flatMap fun o => linkNodes (T.strip (M.shore (M.face d)))
      (tag1Root M hostIn legs root stem fringe d b o) (tag1Stem M hostIn legs root stem fringe d b o) :=
    List.flatMap_congr fun o ho => by simp only [hA,shY o ho]
  have Abx : A (M.rotBefore (M.pair (M.face d))) = linkNodes (T.strip (M.shore d))
      (tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))))
      (tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d)))) := by simp only [hA,sbx]
  have Aay : A (M.rot (M.rot (M.face d))) = linkNodes (T.strip (M.shore (M.face d)))
      (tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
      (tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) := by simp only [hA,say]
  have AR : Sr.flatMap A = Sr.flatMap fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o) := by
    refine List.flatMap_congr fun o ho => ?_
    have h := List.mem_filter.mp ho
    simp only [decide_eq_true_eq] at h
    simp only [hA]
    exact tag1Stem_rest M hostIn legs root stem fringe d b _ o (fun e => h.2.1 (by rw [e,vbx]))
      (fun e => h.2.2 (by rw [e,vay])) h.2.1 h.2.2
  have lab : T.strip (!M.shore (M.face d)) = T.strip (M.shore d) := by rw [se']; simp
  have restStems : (Sx.flatMap fun o => linkNodes (T.strip (M.shore d)) (root o) (stem o)) ++
      (Sy.flatMap fun o => linkNodes (T.strip (M.shore (M.face d))) (root o) (stem o)) ++
      (Sr.flatMap fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o)) =
      (Sx ++ Sy ++ Sr).flatMap fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) := by
    rw [List.flatMap_append,List.flatMap_append]
    congr 2
    · exact List.flatMap_congr fun o ho => by simp only [shX o ho]
    · exact List.flatMap_congr fun o ho => by simp only [shY o ho]
  -- the fringe leaves
  have Fdec : ∀ o, F o = ((if o = M.rotBefore (M.pair (M.face d)) then
        ((tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b)) else []) ++
      ((fringe o).flatMap (FringeLeaf.nodes T)).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b))) ++
      (if o = M.pair (M.rot (M.face d)) then
        ((tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b)) else []) := by
    intro o
    simp only [hF,tag1Fringe,List.flatMap_append]
    congr 1
    · congr 1
      · split_ifs <;> simp [List.flatMap_map,← fringeNodes_renameAll T,List.map_flatMap]
      · simp [List.flatMap_map,← fringeNodes_renameAll T,List.map_flatMap]
    · split_ifs <;> simp [List.flatMap_map,← fringeNodes_renameAll T,List.map_flatMap]
  have fr : (S.flatMap F).Perm
      (((tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b)) ++
        (S.flatMap fun o => ((fringe o).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b))) ++
        ((tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b))) := by
    rw [List.flatMap_congr fun o _ => Fdec o]
    refine (flatMap_append_perm _ _ S).trans ?_
    refine List.Perm.append ((flatMap_append_perm _ _ S).trans ?_) (List.Perm.of_eq ?_)
    · refine List.Perm.append_right _ (List.Perm.of_eq ?_)
      exact flatMap_ite_single (· = M.rotBefore (M.pair (M.face d))) _ _ S
        (List.mem_filter.mpr ⟨bxB,by simp [Ne.symm dbx,Ne.symm ebx]⟩) Snd (fun o _ h => h) rfl
    · exact flatMap_ite_single (· = M.pair (M.rot (M.face d))) _ _ S
        (List.mem_filter.mpr ⟨pyB,by simp [pyd,pye]⟩) Snd (fun o _ h => h) rfl
  have frSplit : (S.flatMap fun o => (fringe o).flatMap (FringeLeaf.nodes T)).Perm
      ((fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
        (fringe (M.rotBefore (M.pair (M.face d)))).flatMap (FringeLeaf.nodes T) ++
        S4.flatMap fun i => (fringe i).flatMap (FringeLeaf.nodes T)) := by
    refine (surv.flatMap_right _).trans (List.Perm.of_eq ?_)
    simp only [List.flatMap_cons,List.append_assoc]
  have frMap : (S.flatMap fun o => ((fringe o).flatMap (FringeLeaf.nodes T)).map
      (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b))) =
      (S.flatMap fun o => (fringe o).flatMap (FringeLeaf.nodes T)).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) := by
    rw [List.map_flatMap]
  -- assembly by counting
  rw [List.perm_iff_count]
  intro v
  have c₁ := stemsSplit.count_eq v
  have c₂ := sumX.count_eq v
  have c₃ := sumY.count_eq v
  have c₄ := fr.count_eq v
  have c₅ := ((frSplit.map (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘
    tag1Track M hostIn legs root stem fringe d b)))).count_eq v
  have c₆ := (S4split.flatMap_right fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)).count_eq v
  rw [AX,Abx] at c₁
  rw [AY,Aay,AR] at c₁
  rw [frMap] at c₄
  rw [← restStems] at c₆
  rw [lab]
  simp only [List.count_append,List.map_append] at c₁ c₂ c₃ c₄ c₅ c₆ ⊢
  omega

/-- The legs and `Y` ribbons of the stem of a black dart of a written state are not the host ribbon written by the
corner of a black dart. -/
theorem written_stem_ne_hostName {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i j : ℕ} (hi : i ∈ M.blackDarts)
    (hj : j ∈ M.blackDarts) : ∀ x ∈ linkLegs (root i) (stem i) ++ chainYs (stem i), x ≠ hostName (M.name j) := by
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  intro x hx e
  have hj' : x ∈ shapePiece M root stem fringe (1,j) := by rw [e]; exact List.mem_cons_self
  rcases List.mem_append.mp hx with h | h
  · exact slot_apart (shapePiece M root stem fringe) (shapeSlots M) ndG (mem_shapeSlots M 0 i (by omega) hi)
      (mem_shapeSlots M 1 j (by omega) hj) (by simp) (show x ∈ linkLegs (root i) (stem i) from h) hj'
  · exact sepG x (List.mem_flatMap.mpr ⟨(1,j),mem_shapeSlots M 1 j (by omega) hj,hj'⟩)
      (List.mem_flatMap.mpr ⟨i,hi,List.mem_append_left _ h⟩)

/-- A node whose ports are all fixed by a renaming is kept by it; so is a list of them. -/
theorem map_renameNode_fix (ρ : ℕ → ℕ) (L : List MacroVertex) (h : ∀ v ∈ L, ∀ p ∈ v.2, ρ p.1 = p.1) :
    L.map (renameNode ρ) = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun v hv => renameNode_eq_self ρ v (h v hv)

/-- **The renaming of the black bigon move fixes the strips moved by the preparation**, and the merges fix the chains
moved by the closing. -/
theorem tag1_strips_fix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    (T.tag1StripsAX M legs root d b).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) =
      T.tag1StripsAX M legs root d b ∧
    (T.tag1StripsBX M legs root d b).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) =
      T.tag1StripsBX M legs root d b ∧
    (T.tag1StripsAY M legs root d b).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) =
      T.tag1StripsAY M legs root d b ∧
    (T.tag1StripsBY M legs root d b).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) =
      T.tag1StripsBY M legs root d b ∧
    (stripChain (T.strip (!M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
        (tag1ChainCX M hostIn legs root stem fringe d b)).map
            (renameNode (tag1Merge M hostIn legs root stem fringe d b)) =
      stripChain (T.strip (!M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
        (tag1ChainCX M hostIn legs root stem fringe d b) ∧
    (stripChain (T.strip (M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
        (tag1ChainCY M hostIn legs root stem fringe d b)).map
            (renameNode (tag1Merge M hostIn legs root stem fringe d b)) =
      stripChain (T.strip (M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
        (tag1ChainCY M hostIn legs root stem fringe d b) := by
  obtain ⟨-,inB,vbx,vay,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨fixP,fixM⟩ := T.tag1Rename_fix_steps M m hostIn legs physical old root stem fringe W d bb b hb
  have hbxb := hb _ (W.names_of_black T bxB).2
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e' => by
    have := sweepName_ge b k j; omega
  -- the other legs at `x` and `y` are roots of black darts
  have legX : ∀ o ∈ tag1OthersX M legs root d, ∃ i ∈ M.blackDarts, o = root i := by
    intro o ho
    have h₁ : o ∈ legs (M.vertex d) := (tag1_legsPerm M legs root d hrx hry).1.symm.subset
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho))
    obtain ⟨i, hi, e⟩ := List.mem_map.mp ((W.copyLegs _
        (W.coloured.vertex_mem_reps d ((M.mem_blackDarts d).mp dB).1)).subset h₁)
    exact ⟨i,(List.mem_filter.mp hi).1,e.symm⟩
  have legY : ∀ o ∈ tag1OthersY M legs root d, ∃ i ∈ M.blackDarts, o = root i := by
    intro o ho
    have h₁ : o ∈ legs (M.vertex (M.face d)) := (tag1_legsPerm M legs root d hrx hry).2.symm.subset
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho))
    obtain ⟨i, hi, e⟩ := List.mem_map.mp ((W.copyLegs _
        (W.coloured.vertex_mem_reps _ ((M.mem_blackDarts _).mp eB).1)).subset h₁)
    exact ⟨i,(List.mem_filter.mp hi).1,e.symm⟩
  have rootFix : ∀ i ∈ M.blackDarts, tag1Merge M hostIn legs root stem fringe d b
      (tag1Track M hostIn legs root stem fringe d b (root i)) = root i := fun i hi =>
    tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ (W.stemNames hi _ (List.mem_append_left _ (by
      cases stem i <;> exact List.mem_cons_self)))) (written_root_ne_hostName T W hi bxB)
  -- the names of a step of the preparation are fixed
  have stepFix : ∀ K j, 1 ≤ K → K < 8 → (tag1Merge M hostIn legs root stem fringe d b ∘
      tag1Track M hostIn legs root stem fringe d b) (sweepName b K j) = sweepName b K j := fun K j h1 h8 =>
          fixP K j h1 h8
  have newMem : ∀ (K : ℕ) (os : List ℕ) (i x : ℕ), x ∈ (clearChain b K os i).map (·.2.1) ∨
      x ∈ (clearChain b K os i).map (·.2.2) → ∃ j, x = sweepName b K j := by
    intro K os i x hx
    rcases hx with hx | hx
    · obtain ⟨j,-,e⟩ := (clearChain_new_nodup b K os i).2 x hx; exact ⟨j,e⟩
    · obtain ⟨j,-,e⟩ := clearChain_out_mem b K os i x hx; exact ⟨j,e⟩
  have μlow : ∀ x, x < b → tag1Merge M hostIn legs root stem fringe d b x = x := by
    intro x hx
    refine tag1Merge_fix M hostIn legs root stem fringe d b x (below x hx 0 3) fun e => ?_
    rcases sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (fun k' hk e' => by have := (sweepName_injective b e').1; omega) (fun k' hk e' => below _ hbxb k' 1 e')
      (fun e' => below _ hbxb 0 4 e'.symm) with h | ⟨k',-,-,h⟩
    · exact below x hx 0 4 (e.trans h)
    · exact below x hx k' 1 (e.trans h)
  refine ⟨map_renameNode_fix _ _ fun v hv p hp => ?_,map_renameNode_fix _ _ fun v hv p hp => ?_,
    map_renameNode_fix _ _ fun v hv p hp => ?_,map_renameNode_fix _ _ fun v hv p hp => ?_,
    map_renameNode_fix _ _ fun v hv p hp => ?_,map_renameNode_fix _ _ fun v hv p hp => ?_⟩
  · -- the strips of the first clearing at `x`
    rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · rw [h]; exact stepFix 2 2 (by omega) (by omega)
    · rw [clearChain_fst,List.mem_reverse] at h
      obtain ⟨i,hi,e⟩ := legX _ h
      simp only [Function.comp_apply]; rw [e]; exact rootFix i hi
    · obtain ⟨j,e⟩ := newMem 2 _ _ _ (Or.inl h); rw [e]; exact stepFix 2 j (by omega) (by omega)
    · obtain ⟨j,e⟩ := newMem 2 _ _ _ (Or.inr h); rw [e]; exact stepFix 2 j (by omega) (by omega)
  · -- the strips of the second clearing at `x`
    rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · rw [h]; exact stepFix 3 0 (by omega) (by omega)
    · rw [clearChain_fst,List.mem_reverse] at h
      unfold tag1RestX at h
      rw [List.mem_reverse] at h
      obtain ⟨j,e⟩ := newMem 2 _ _ _ (Or.inl h); rw [e]; exact stepFix 2 j (by omega) (by omega)
    · obtain ⟨j,e⟩ := newMem 3 _ _ _ (Or.inl h); rw [e]; exact stepFix 3 j (by omega) (by omega)
    · obtain ⟨j,e⟩ := newMem 3 _ _ _ (Or.inr h); rw [e]; exact stepFix 3 j (by omega) (by omega)
  · -- the strips of the first clearing at `y`
    rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · rw [h]; exact stepFix 5 0 (by omega) (by omega)
    · rw [clearChain_fst,List.mem_reverse] at h
      obtain ⟨i,hi,e⟩ := legY _ h
      simp only [Function.comp_apply]; rw [e]; exact rootFix i hi
    · obtain ⟨j,e⟩ := newMem 5 _ _ _ (Or.inl h); rw [e]; exact stepFix 5 j (by omega) (by omega)
    · obtain ⟨j,e⟩ := newMem 5 _ _ _ (Or.inr h); rw [e]; exact stepFix 5 j (by omega) (by omega)
  · -- the strips of the second clearing at `y`
    rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · rw [h]; exact stepFix 6 2 (by omega) (by omega)
    · rw [clearChain_fst,List.mem_reverse] at h
      unfold tag1RestY at h
      rw [List.mem_reverse] at h
      obtain ⟨j,e⟩ := newMem 5 _ _ _ (Or.inl h); rw [e]; exact stepFix 5 j (by omega) (by omega)
    · obtain ⟨j,e⟩ := newMem 6 _ _ _ (Or.inl h); rw [e]; exact stepFix 6 j (by omega) (by omega)
    · obtain ⟨j,e⟩ := newMem 6 _ _ _ (Or.inr h); rw [e]; exact stepFix 6 j (by omega) (by omega)
  · -- the chain of the closing at `x`: legs of step 3 and of `bx`, wires of the closing
    rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · rw [h]; exact fixM _ 0 (by omega) (Or.inr le_rfl)
    · unfold tag1ChainCX at h
      rw [revChain_fst,clearChain_fst,List.mem_reverse,List.mem_append,List.mem_singleton] at h
      rcases h with h | h
      · simp only [tag1SideX] at h
        rw [List.mem_reverse] at h
        obtain ⟨j,e⟩ := newMem 3 _ _ _ (Or.inl h); rw [e]; exact fixM 3 j (by omega) (Or.inl (by omega))
      · rw [h]
        show tag1Merge M hostIn legs root stem fringe d b (linkEnd (root (M.rotBefore (M.pair (M.face d))))
          (stem (M.rotBefore (M.pair (M.face d))))) = linkEnd (root (M.rotBefore (M.pair (M.face d))))
          (stem (M.rotBefore (M.pair (M.face d))))
        rw [W.ends _ bxB]; exact μlow _ (hb _ (W.names_of_black T bxB).1)
    · unfold tag1ChainCX at h
      rw [revChain_new,List.mem_reverse] at h
      obtain ⟨j,e⟩ := newMem _ _ _ _ (Or.inl h); rw [e]; exact fixM _ j (by omega) (Or.inr le_rfl)
    · unfold tag1ChainCX at h
      rw [revChain_out] at h
      obtain ⟨j,e⟩ := newMem _ _ _ _ (Or.inr h); rw [e]; exact fixM _ j (by omega) (Or.inr le_rfl)
  · -- the chain of the closing at `y`: legs of step 6 and of `ay`, wires of the closing
    rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · rw [h]; exact fixM _ 0 (by omega) (Or.inr (by omega))
    · unfold tag1ChainCY at h
      rw [revChain_fst,clearChain_fst,List.mem_reverse,List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        show tag1Merge M hostIn legs root stem fringe d b (linkEnd (root (M.rot (M.rot (M.face d))))
          (stem (M.rot (M.rot (M.face d))))) = linkEnd (root (M.rot (M.rot (M.face d))))
          (stem (M.rot (M.rot (M.face d))))
        rw [W.ends _ ayB]; exact μlow _ (hb _ (W.names_of_black T ayB).1)
      · simp only [tag1SideY] at h
        rw [List.mem_reverse] at h
        obtain ⟨j,e⟩ := newMem 6 _ _ _ (Or.inl h); rw [e]; exact fixM 6 j (by omega) (Or.inl (by omega))
    · unfold tag1ChainCY at h
      rw [revChain_new,List.mem_reverse] at h
      obtain ⟨j,e⟩ := newMem _ _ _ _ (Or.inl h); rw [e]; exact fixM _ j (by omega) (Or.inr (by omega))
    · unfold tag1ChainCY at h
      rw [revChain_out] at h
      obtain ⟨j,e⟩ := newMem _ _ _ _ (Or.inr h); rw [e]; exact fixM _ j (by omega) (Or.inr (by omega))

/-- **The node layout after the black bigon move** (Section 14): the physical nodes of the written drawing are
the corners and COPY nodes of the live map after the cut and the physical material `physicalBigon`. -/
theorem tag1Write_layout (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    (T.physOf (T.tag1Write M hostIn legs root stem fringe d b m).2.2).Perm
      (M'.corners T.L (hostInBigon M hostIn legs root stem fringe d b) ++
        M'.copies T.L (legsBigon M hostIn legs root stem fringe d b) ++
        T.physicalBigon M M' hostIn legs root stem fringe d b) := by
  have pw := T.tag1Write_physOf M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP
  have co := T.tag1_corners M M' m hostIn legs physical old root stem fringe W d bb b hb step
  have cp := T.tag1_copies M M' m hostIn legs physical old root stem fringe W d bb b hb col' step
  have ph := T.tag1_physical M M' m hostIn legs physical old root stem fringe W d bb b hrx hry ndAX ndBX ndCX ndAY
    ndBY ndCY step
  obtain ⟨fAX, fBX, fAY, fBY, fCX, fCY⟩ := T.tag1_strips_fix M m hostIn legs physical old root stem fringe W d bb b hb
      hrx hry
  -- the stems away from the move are fixed by the renaming
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have stemFix : ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
      M.rot (M.rot (M.face d))])).flatMap fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)).map
      (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) =
      (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
      M.rot (M.rot (M.face d))])).flatMap fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) := by
    refine map_renameNode_fix _ _ fun v hv p hp => ?_
    obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
    have iB := (List.mem_filter.mp hi).1
    have hx : p.1 ∈ linkLegs (root i) (stem i) ++ chainYs (stem i) := by
      have h₁ : p.1 ∈ portList (linkNodes (T.strip (M.shore i)) (root i) (stem i)) :=
        List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
      rcases List.mem_append.mp ((linkNodes_portList _ (root i) (stem i)).subset h₁) with h | h
      · exact List.mem_append_left _ (List.dropLast_subset _ h)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (List.tail_subset _ h)
        · exact List.mem_append_right _ h
    exact tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ (W.stemNames iB _ hx))
      (written_stem_ne_hostName T W iB bxB _ hx)
  -- the rest of a written state, split into its blocks
  have restSplit : ((blackBigonRest T M hostIn legs [] root stem fringe d).map
      (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b))).Perm
      (((fringe (M.rotBefore (M.pair (M.face d)))).flatMap (FringeLeaf.nodes T) ++
          (fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
          (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
            M.rot (M.rot (M.face d))])).flatMap fun i => (fringe i).flatMap (FringeLeaf.nodes T)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
          M.rot (M.rot (M.face d))])).map (M.cornerOf T.L hostIn)).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) ++
        ((M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])).map
          (fun v => copyNode T.L (legs v))).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
          M.rot (M.rot (M.face d))])).flatMap fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i))) := by
    unfold blackBigonRest
    simp only [List.append_nil,List.map_append]
    rw [← stemFix]
    have sp := (flatMap_append_perm (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i))
      (fun i => (fringe i).flatMap (FringeLeaf.nodes T)) (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,
        M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))]))).map
      (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b))
    rw [List.perm_iff_count]
    intro v
    have c := sp.count_eq v
    simp only [List.map_append,List.count_append] at c ⊢
    omega
  -- assembly
  refine pw.trans ?_
  unfold tag1PhysPre
  have hmap : ∀ (L : List MacroVertex), (L.map (renameNode (tag1Track M hostIn legs root stem fringe d b))).map
      (renameNode (tag1Merge M hostIn legs root stem fringe d b)) =
      L.map (renameNode (tag1Merge M hostIn legs root stem fringe d b ∘
          tag1Track M hostIn legs root stem fringe d b)) :=
    fun L => by rw [List.map_map]; exact List.map_congr_left fun v _ => renameNode_renameNode _ _ v
  rw [List.perm_iff_count]
  intro v
  have c₁ := co.count_eq v
  have c₂ := cp.count_eq v
  have c₃ := ph.count_eq v
  have c₄ := restSplit.count_eq v
  simp only [List.map_append,List.map_cons,List.map_nil,hmap,fAX,fBX,fAY,fBY,fCX,fCY,List.count_append,
    List.count_cons,List.count_nil] at c₁ c₂ c₃ c₄ ⊢
  omega

end ReplayTable

end SymPlGH.Record.Direct
