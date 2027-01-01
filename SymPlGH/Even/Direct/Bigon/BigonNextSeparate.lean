module

public import SymPlGH.Even.Direct.Bigon.BigonNextHosts
public import SymPlGH.Even.Direct.Bigon.BigonSlidOlds
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextASeparate

/-!
# The separation of the ribbons after the black bigon move

See Section 14. The `Y` ribbons of a stem after the black bigon move are its
old `Y` ribbons and, at `x` and `y`, the two `Y` ribbons of each strip the three clearings there moved onto it, named at
the steps of the clearings; they are distinct (`tag1Stem_ys`). The second clearing at `y` moves its first strip onto the
corner of `e`, so the strips it moves onto the other legs do not read its incoming bundle wire `S₆,₀`.

The old ribbons of the fringe leaves after the move are those of the leaves of the darts other than `d` and `e`, which
the renamings of the move fix, and those of the slid leaves (`tag1_slidOlds`): old ribbons of the leaves of `e`, the
wire `S₆,₀`, the renamed old ribbons of the leaves of `d` named at the step `0` from the slot `5`, and ribbons named at
the steps of the sweep other than `1` there; the merges fix them too. Old names lie below the base and the created ones
at or above it, in distinct slots; hence the four separation clauses of the written data (`tag1_separate`).

* `clearLinks_lookup_ne`: the strip a clearing chain writes at an old leg other than its first.
* `clearLink_ys`: the two `Y` ribbons of a strip written by a clearing chain are distinct wires of its step.
* `clearChain_outs`: the outputs of a clearing chain are distinct wires of its step.
* `nodup_blocks`: pairs of distinct ribbons named at distinct steps, followed by distinct ribbons below the base, are
  distinct.
* `renameAll_olds_fix`, `tag1Interval_olds`, `tag1Merge_named`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Looking up a name other than the head in the clearing links skips the head. -/
theorem clearLinks_lookup_ne (yIn o f w : ℕ) (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) (h : r ≠ o) :
    (clearLinks yIn ((o,f,w) :: ts)).lookup r = (clearLinks w ts).lookup r := by
  simp only [clearLinks]
  simp [List.lookup,h,beq_false_of_ne h]

/-- The outputs of a clearing chain are distinct wires of its step. -/
theorem clearChain_outs (base K : ℕ) (os : List ℕ) (i : ℕ) :
    (∀ y ∈ (clearChain base K os i).map (·.2.2), ∃ j, i < j ∧ y = sweepName base K j) ∧
      ((clearChain base K os i).map (·.2.2)).Nodup := by
  obtain ⟨nd,names⟩ := clearChain_fresh base K os i
  exact ⟨fun y hy => names y (List.mem_append_right _ hy),(List.nodup_append.mp nd).2.1⟩

/-- **The two `Y` ribbons of a strip written by a clearing chain** are distinct wires of its step: the incoming one is
the bundle or an output, the outgoing one an output. -/
theorem clearLink_ys (base K i : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (outs : ∀ y ∈ ts.map (·.2.2), ∃ j, i < j ∧ y = sweepName base K j) (ndOut : (ts.map (·.2.2)).Nodup)
    (r : ℕ) (hr : r ∈ ts.map (·.1)) :
    ∃ l, (clearLinks (sweepName base K i) ts).lookup r = some l ∧ l.2.2.1 = r ∧
      (∃ j, i ≤ j ∧ l.1 = sweepName base K j) ∧ (∃ j, i < j ∧ l.2.1 = sweepName base K j) ∧ l.1 ≠ l.2.1 := by
  obtain ⟨l,hl,l₃,-,l₁,l₂,-,nd⟩ := clearLinks_lookup (sweepName base K i) ts r hr
  have nd' : (sweepName base K i :: ts.map (·.2.2)).Nodup := List.nodup_cons.mpr ⟨fun h => by
    obtain ⟨j,hj,e⟩ := outs _ h
    have := (sweepName_injective base e).2
    omega,ndOut⟩
  refine ⟨l,hl,l₃,?_,outs _ l₂,nd nd'⟩
  rcases List.mem_cons.mp l₁ with h | h
  · exact ⟨i,le_rfl,h⟩
  · obtain ⟨j,hj,e⟩ := outs _ h
    exact ⟨j,by omega,e⟩

/-- Pairs of distinct ribbons named at distinct steps, followed by distinct ribbons below the base, are distinct. -/
theorem nodup_blocks (base : ℕ) (old : List ℕ) (hold : old.Nodup) (low : ∀ y ∈ old, y < base) :
    ∀ (B : List (ℕ × ℕ × ℕ)), (B.map (·.1)).Nodup → (∀ t ∈ B, t.2.1 ≠ t.2.2) →
      ((B.flatMap fun t => [sweepName base t.1 t.2.1,sweepName base t.1 t.2.2]) ++ old).Nodup
  | [], _, _ => by simpa using hold
  | (K,j₁,j₂) :: B, hK, hj => by
      have ih := nodup_blocks base old hold low B (List.nodup_cons.mp hK).2
        (fun t ht => hj t (List.mem_cons_of_mem _ ht))
      have hK' : K ∉ B.map (·.1) := (List.nodup_cons.mp hK).1
      have notIn : ∀ j, sweepName base K j ∉
          (B.flatMap fun t => [sweepName base t.1 t.2.1,sweepName base t.1 t.2.2]) ++ old := by
        intro j h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with h | h
          · exact hK' (List.mem_map.mpr ⟨t,ht,(sweepName_injective base h).1.symm⟩)
          · exact hK' (List.mem_map.mpr ⟨t,ht,(sweepName_injective base h).1.symm⟩)
        · have := low _ h
          have := sweepName_ge base K j
          omega
      have ne : j₁ ≠ j₂ := hj (K,j₁,j₂) List.mem_cons_self
      show (sweepName base K j₁ :: sweepName base K j₂ ::
        ((B.flatMap fun t => [sweepName base t.1 t.2.1,sweepName base t.1 t.2.2]) ++ old)).Nodup
      refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_cons.mpr ⟨notIn j₂,ih⟩⟩
      rcases List.mem_cons.mp h with h | h
      · exact ne (sweepName_injective base h).2
      · exact notIn j₁ h

/-- A renaming that fixes the old ribbons of a list of leaves keeps them. -/
theorem renameAll_olds_fix (ρ : ℕ → ℕ) : ∀ (fs : List FringeLeaf), (∀ f ∈ fs, ∀ x ∈ leafOld f, ρ x = x) →
    (fs.map (FringeLeaf.renameAll ρ)).flatMap leafOld = fs.flatMap leafOld
  | [], _ => rfl
  | f :: fs, h => by
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,leafOld_renameAll_fix ρ f (h f List.mem_cons_self),
        renameAll_olds_fix ρ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))]

/-- The old ribbons of the interval of the sweep of the black bigon move: those of the leaves of `e`, and the renamed
ones of the leaves of `d`, named at the step `0` from the slot `5`. -/
theorem tag1Interval_olds (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    ∀ y ∈ (tag1Interval M hostIn fringe d b).flatMap leafOld,
      y ∈ (fringe (M.face d)).flatMap leafOld ∨ ∃ j, 5 ≤ j ∧ y = sweepName b 0 j := by
  intro y hy
  unfold tag1Interval at hy
  rw [List.flatMap_append,shiftPath_olds,renameLeaf_olds] at hy
  rcases List.mem_append.mp hy with h | h
  · exact Or.inl h
  · obtain ⟨x,-,rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨5 + ((fringe d).flatMap leafOld).idxOf x,by omega,rfl⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The `Y` ribbons of a stem after the black bigon move** (Section 14): its old `Y` ribbons and, at `x` (resp.
`y`), the ribbons of the steps of the three clearings there, those of the second clearing at `y` other than its
incoming bundle wire; they are distinct. -/
theorem tag1Stem_ys (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) :
    (∀ y ∈ chainYs (tag1Stem M hostIn legs root stem fringe d b o),
      y ∈ chainYs (stem o) ∨ ∃ t j, y = sweepName b t j ∧
        ((M.vertex o = M.vertex d ∧ (t = 2 ∨ t = 3 ∨ t = 8 + 2 * (tag1Interval M hostIn fringe d b).length)) ∨
          (M.vertex o = M.vertex (M.face d) ∧
            (t = 5 ∨ (t = 6 ∧ j ≠ 0) ∨ t = 8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)))) ∧
      (chainYs (tag1Stem M hostIn legs root stem fringe d b o)).Nodup := by
  obtain ⟨nd4,inB,vbx,vay,vde,-,-,-,-,vx,vy⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd
  obtain ⟨⟨-,dbx,-⟩,⟨-,eay⟩,bxay⟩ := nd
  have oldY : ∀ y ∈ chainYs (stem o), y < b := fun y hy =>
    hb y (W.stemNames oB y (List.mem_append_right _ hy))
  have oldNd : (chainYs (stem o)).Nodup := W.stemYs o oB
  -- the strips of the closing clearings
  obtain ⟨outsCX,ndCX⟩ := clearChain_outs b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0
  have linkC : ∀ r ∈ (tag1ChainCX M hostIn legs root stem fringe d b).map (·.1),
      ∃ l, (clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
        (tag1ChainCX M hostIn legs root stem fringe d b)).lookup r = some l ∧
        (∃ j, l.1 = sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) j) ∧
        (∃ j, l.2.1 = sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) j) ∧ l.1 ≠ l.2.1 := by
    intro r hr
    obtain ⟨l,hl,-,⟨j₁,-,e₁⟩,⟨j₂,-,e₂⟩,ne⟩ := clearLink_ys b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0
      (tag1ChainCX M hostIn legs root stem fringe d b)
      (by unfold tag1ChainCX; rw [revChain_out]; exact outsCX) (by unfold tag1ChainCX; rw [revChain_out]; exact ndCX)
      r hr
    exact ⟨l,hl,⟨j₁,e₁⟩,⟨j₂,e₂⟩,ne⟩
  obtain ⟨outsCY,ndCY⟩ := clearChain_outs b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0
  have linkCY : ∀ r ∈ (tag1ChainCY M hostIn legs root stem fringe d b).map (·.1),
      ∃ l, (clearLinks (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
        (tag1ChainCY M hostIn legs root stem fringe d b)).lookup r = some l ∧
        (∃ j, l.1 = sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) j) ∧
        (∃ j, l.2.1 = sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) j) ∧ l.1 ≠ l.2.1 := by
    intro r hr
    obtain ⟨l,hl,-,⟨j₁,-,e₁⟩,⟨j₂,-,e₂⟩,ne⟩ := clearLink_ys b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0
      (tag1ChainCY M hostIn legs root stem fringe d b)
      (by unfold tag1ChainCY; rw [revChain_out]; exact outsCY) (by unfold tag1ChainCY; rw [revChain_out]; exact ndCY)
      r hr
    exact ⟨l,hl,⟨j₁,e₁⟩,⟨j₂,e₂⟩,ne⟩
  by_cases h₁ : o = M.rotBefore (M.pair (M.face d))
  · -- the bare corner `bx`: the last strip of the closing clearing at `x`
    subst h₁
    have rFst : linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ∈
        (tag1ChainCX M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag1ChainCX
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨l,hl,⟨j₁,e₁⟩,⟨j₂,e₂⟩,ne⟩ := linkC _ rFst
    have hS : tag1Stem M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))) = [l] := by
      simp only [tag1Stem,↓reduceIte]
      rw [hl]; rfl
    rw [hS]
    have hys : chainYs [l] = [l.1,l.2.1] := rfl
    rw [hys]
    refine ⟨fun y hy => Or.inr ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_,j₁,e₁,Or.inl ⟨vbx,Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨_,j₂,e₂,Or.inl ⟨vbx,Or.inr (Or.inr rfl)⟩⟩
    · exact List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h),List.nodup_singleton _⟩
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · -- the bare corner `ay`: the first strip of the closing clearing at `y`
    subst h₂
    have rFst : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∈
        (tag1ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag1ChainCY
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr List.mem_cons_self
    obtain ⟨l,hl,⟨j₁,e₁⟩,⟨j₂,e₂⟩,ne⟩ := linkCY _ rFst
    have hS : tag1Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) = [l] := by
      simp only [tag1Stem,Ne.symm bxay,↓reduceIte]
      rw [hl]; rfl
    rw [hS]
    have hys : chainYs [l] = [l.1,l.2.1] := rfl
    rw [hys]
    refine ⟨fun y hy => Or.inr ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_,j₁,e₁,Or.inr ⟨vay,Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨_,j₂,e₂,Or.inr ⟨vay,Or.inr (Or.inr rfl)⟩⟩
    · exact List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h),List.nodup_singleton _⟩
  by_cases hx : M.vertex o = M.vertex d
  · -- a dart at `x`: the strips of the three clearings there, then its old stem
    have ro : root o ∈ tag1OthersX M legs root d := by
      have p := roots_others_perm M legs root (M.vertex d) d (M.rotBefore (M.pair (M.face d)))
        (tag1OthersX M legs root d) (W.copyLegs _ vx) (tag1_legsPerm M legs root d hrx hry).1 dB bxB rfl vbx dbx
      exact p.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,by simp [hx,od,h₁]⟩))
    obtain ⟨outsA,ndA⟩ := clearChain_outs b 2 (root (M.rotBefore (M.pair (M.face d))) ::
      (tag1OthersX M legs root d).reverse) 0
    obtain ⟨lA,hlA,-,⟨jA₁,-,eA₁⟩,⟨jA₂,-,eA₂⟩,neA⟩ := clearLink_ys b 2 0 (tag1ChainAX M legs root d b)
      (by rw [tag1ChainAX_eq]; exact outsA) (by rw [tag1ChainAX_eq]; exact ndA) (root o)
      (by rw [tag1ChainAX_eq,clearChain_fst]; exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ro))
    have r₁mem : clearLeg (tag1ChainAX M legs root d b) (root o) ∈ tag1RestX M legs root d b := by
      rw [← tag1ChainAX_legs M legs root d b ndAX]; exact List.mem_map_of_mem ro
    obtain ⟨outsB,ndB⟩ := clearChain_outs b 3 ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]) 0
    have bxFst : clearLeg (tag1ChainAX M legs root d b) (root o) ∈
        (tag1ChainBX M legs root stem fringe d b).map (·.1) := by
      rw [tag1ChainBX_eq,clearChain_fst]; exact List.mem_append_left _ (List.mem_reverse.mpr r₁mem)
    obtain ⟨lB,hlB,-,⟨jB₁,-,eB₁⟩,⟨jB₂,-,eB₂⟩,neB⟩ := clearLink_ys b 3 0 (tag1ChainBX M legs root stem fringe d b)
      (by rw [tag1ChainBX_eq]; exact outsB) (by rw [tag1ChainBX_eq]; exact ndB) _ bxFst
    have r₂mem : clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o)) ∈
        (tag1SideX M legs root stem fringe d b).others := by
      rw [← tag1ChainBX_legs M legs root stem fringe d b ndBX]; exact List.mem_map_of_mem r₁mem
    have cxFst : clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o)) ∈
        (tag1ChainCX M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag1ChainCX
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr (List.mem_append_left _ r₂mem)
    obtain ⟨lC,hlC,⟨jC₁,eC₁⟩,⟨jC₂,eC₂⟩,neC⟩ := linkC _ cxFst
    have hS : tag1Stem M hostIn legs root stem fringe d b o = lC :: lB :: lA :: stem o := by
      simp only [tag1Stem,h₁,h₂,hx,↓reduceIte]
      rw [hlA,hlB,hlC]; rfl
    rw [hS]
    have hys : chainYs (lC :: lB :: lA :: stem o) = lC.1 :: lC.2.1 :: lB.1 :: lB.2.1 :: lA.1 :: lA.2.1 ::
        chainYs (stem o) := rfl
    rw [hys]
    refine ⟨fun y hy => ?_,?_⟩
    · simp only [List.mem_cons] at hy
      rcases hy with h | h | h | h | h | h | h
      · exact Or.inr ⟨_,jC₁,h.trans eC₁,Or.inl ⟨hx,Or.inr (Or.inr rfl)⟩⟩
      · exact Or.inr ⟨_,jC₂,h.trans eC₂,Or.inl ⟨hx,Or.inr (Or.inr rfl)⟩⟩
      · exact Or.inr ⟨3,jB₁,h.trans eB₁,Or.inl ⟨hx,Or.inr (Or.inl rfl)⟩⟩
      · exact Or.inr ⟨3,jB₂,h.trans eB₂,Or.inl ⟨hx,Or.inr (Or.inl rfl)⟩⟩
      · exact Or.inr ⟨2,jA₁,h.trans eA₁,Or.inl ⟨hx,Or.inl rfl⟩⟩
      · exact Or.inr ⟨2,jA₂,h.trans eA₂,Or.inl ⟨hx,Or.inl rfl⟩⟩
      · exact Or.inl h
    · have hjC : jC₁ ≠ jC₂ := fun e => neC (by rw [eC₁,eC₂,e])
      have hjB : jB₁ ≠ jB₂ := fun e => neB (by rw [eB₁,eB₂,e])
      have hjA : jA₁ ≠ jA₂ := fun e => neA (by rw [eA₁,eA₂,e])
      have Ks : ([8 + 2 * (tag1Interval M hostIn fringe d b).length,3,2] : List ℕ).Nodup := List.nodup_cons.mpr
        ⟨by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,by decide⟩
      have h := nodup_blocks b (chainYs (stem o)) oldNd oldY
        [(8 + 2 * (tag1Interval M hostIn fringe d b).length,jC₁,jC₂),(3,jB₁,jB₂),(2,jA₁,jA₂)] Ks (by
        intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hjC
        · exact hjB
        · exact hjA)
      rw [eC₁,eC₂,eB₁,eB₂,eA₁,eA₂]
      exact h
  by_cases hy : M.vertex o = M.vertex (M.face d)
  · -- a dart at `y`: the strips of the three clearings there, then its old stem
    have hed : M.vertex (M.face d) ≠ M.vertex d := fun h => vde h.symm
    have ro : root o ∈ tag1OthersY M legs root d := by
      have p := roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
        (tag1OthersY M legs root d) (W.copyLegs _ vy) (tag1_legsPerm M legs root d hrx hry).2 eB ayB rfl vay eay
      exact p.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,by simp [hy,oe,h₂]⟩))
    obtain ⟨outsA,ndA⟩ := clearChain_outs b 5 ((tag1OthersY M legs root d).reverse ++
      [root (M.rot (M.rot (M.face d)))]) 0
    obtain ⟨lA,hlA,-,⟨jA₁,-,eA₁⟩,⟨jA₂,-,eA₂⟩,neA⟩ := clearLink_ys b 5 0 (tag1ChainAY M legs root d b)
      (by rw [tag1ChainAY_eq]; exact outsA) (by rw [tag1ChainAY_eq]; exact ndA) (root o)
      (by rw [tag1ChainAY_eq,clearChain_fst]; exact List.mem_append_left _ (List.mem_reverse.mpr ro))
    have r₁mem : clearLeg (tag1ChainAY M legs root d b) (root o) ∈ tag1RestY M legs root d b := by
      rw [← tag1ChainAY_legs M legs root d b ndAY]; exact List.mem_map_of_mem ro
    -- the strip of the second clearing lies after the first strip of its chain, on the corner of `e`
    have r₁ne : clearLeg (tag1ChainAY M legs root d b) (root o) ≠ linkEnd (root (M.face d)) (stem (M.face d)) :=
      fun e => (List.nodup_cons.mp ndBY).1 (by rw [← e]; exact List.mem_reverse.mpr r₁mem)
    obtain ⟨outsB,ndB⟩ := clearChain_outs b 6 (tag1RestY M legs root d b).reverse 2
    have hBY : tag1ChainBY M legs root stem d b = (linkEnd (root (M.face d)) (stem (M.face d)),sweepName b 6 1,
        sweepName b 6 2) :: clearChain b 6 (tag1RestY M legs root d b).reverse 2 := by
      rw [tag1ChainBY_eq]; rfl
    have byFst : clearLeg (tag1ChainAY M legs root d b) (root o) ∈
        (clearChain b 6 (tag1RestY M legs root d b).reverse 2).map (·.1) := by
      rw [clearChain_fst]; exact List.mem_reverse.mpr r₁mem
    obtain ⟨lB,hlB,-,⟨jB₁,hjB₁,eB₁⟩,⟨jB₂,hjB₂,eB₂⟩,neB⟩ := clearLink_ys b 6 2
      (clearChain b 6 (tag1RestY M legs root d b).reverse 2) outsB ndB _ byFst
    have hlB' : (clearLinks (sweepName b 6 0) (tag1ChainBY M legs root stem d b)).lookup
        (clearLeg (tag1ChainAY M legs root d b) (root o)) = some lB := by
      rw [hBY,clearLinks_lookup_ne _ _ _ _ _ _ r₁ne]; exact hlB
    have r₂mem : clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)) ∈
        (tag1SideY M legs root stem d b).others := by
      rw [← tag1ChainBY_legs M legs root stem d b ndBY]; exact List.mem_map_of_mem r₁mem
    have cyFst : clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)) ∈
        (tag1ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag1ChainCY
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr (List.mem_cons_of_mem _ r₂mem)
    obtain ⟨lC,hlC,⟨jC₁,eC₁⟩,⟨jC₂,eC₂⟩,neC⟩ := linkCY _ cyFst
    have hnx : M.vertex o ≠ M.vertex d := fun h => hed (hy.symm.trans h)
    have hS : tag1Stem M hostIn legs root stem fringe d b o = lC :: lB :: lA :: stem o := by
      simp only [tag1Stem,h₁,h₂,hnx,hy,hed,↓reduceIte]
      rw [hlA,hlB',hlC]; rfl
    rw [hS]
    have hys : chainYs (lC :: lB :: lA :: stem o) = lC.1 :: lC.2.1 :: lB.1 :: lB.2.1 :: lA.1 :: lA.2.1 ::
        chainYs (stem o) := rfl
    rw [hys]
    refine ⟨fun y hy' => ?_,?_⟩
    · simp only [List.mem_cons] at hy'
      rcases hy' with h | h | h | h | h | h | h
      · exact Or.inr ⟨_,jC₁,h.trans eC₁,Or.inr ⟨hy,Or.inr (Or.inr rfl)⟩⟩
      · exact Or.inr ⟨_,jC₂,h.trans eC₂,Or.inr ⟨hy,Or.inr (Or.inr rfl)⟩⟩
      · exact Or.inr ⟨6,jB₁,h.trans eB₁,Or.inr ⟨hy,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩⟩
      · exact Or.inr ⟨6,jB₂,h.trans eB₂,Or.inr ⟨hy,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩⟩
      · exact Or.inr ⟨5,jA₁,h.trans eA₁,Or.inr ⟨hy,Or.inl rfl⟩⟩
      · exact Or.inr ⟨5,jA₂,h.trans eA₂,Or.inr ⟨hy,Or.inl rfl⟩⟩
      · exact Or.inl h
    · have hjC : jC₁ ≠ jC₂ := fun e => neC (by rw [eC₁,eC₂,e])
      have hjB : jB₁ ≠ jB₂ := fun e => neB (by rw [eB₁,eB₂,e])
      have hjA : jA₁ ≠ jA₂ := fun e => neA (by rw [eA₁,eA₂,e])
      have Ks : ([8 + 2 * (tag1Interval M hostIn fringe d b).length + 1,6,5] : List ℕ).Nodup := List.nodup_cons.mpr
        ⟨by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,by decide⟩
      have h := nodup_blocks b (chainYs (stem o)) oldNd oldY
        [(8 + 2 * (tag1Interval M hostIn fringe d b).length + 1,jC₁,jC₂),(6,jB₁,jB₂),(5,jA₁,jA₂)] Ks (by
        intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hjC
        · exact hjB
        · exact hjA)
      rw [eC₁,eC₂,eB₁,eB₂,eA₁,eA₂]
      exact h
  · -- a dart away from the bigon keeps its stem
    have hS : tag1Stem M hostIn legs root stem fringe d b o = stem o := by
      simp only [tag1Stem,h₁,h₂,hx,hy,↓reduceIte]
    rw [hS]
    exact ⟨fun y h => Or.inl h,oldNd⟩

/-- **The merges keep the ribbons named at the steps of the move** other than the fresh host ribbons `S₀,₃` and `S₀,₄`
of the two-leg COPY nodes and the ribbons named `1` at a step. -/
theorem tag1Merge_named (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (t j : ℕ) (h₁ : j ≠ 1) (h₀ : t = 0 → j ≠ 3 ∧ j ≠ 4) :
    tag1Merge M hostIn legs root stem fringe d b (sweepName b t j) = sweepName b t j := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbx := hb _ (W.names_of_black T bxB).2
  have img := sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (fun k' hk' h => by
      have h' : sweepName b 0 4 = sweepName b k' 1 := h
      have := (sweepName_injective b h').1; omega)
    (fun k' hk' h => by
      have h' : hostName (M.name (M.rotBefore (M.pair (M.face d)))) = sweepName b k' 1 := h
      have := sweepName_ge b k' 1; omega)
    (fun h => by
      have h' : sweepName b 0 4 = hostName (M.name (M.rotBefore (M.pair (M.face d)))) := h
      have := sweepName_ge b 0 4; omega)
  refine tag1Merge_fix M hostIn legs root stem fringe d b _ (fun h => ?_) fun h => ?_
  · obtain ⟨e₁,e₂⟩ := sweepName_injective b h
    exact (h₀ e₁).1 e₂
  · have h' : sweepName b t j = sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (tag1SideY M legs root stem d b).bin := h
    rcases img with e | ⟨k',-,-,e⟩
    · rw [e] at h'
      have h'' : sweepName b t j = sweepName b 0 4 := h'
      obtain ⟨e₁,e₂⟩ := sweepName_injective b h''
      exact (h₀ e₁).2 e₂
    · rw [e] at h'
      exact h₁ (sweepName_injective b h').2

/-- **The old ribbons of the leaves slid by the black bigon move** (Section 14): they are distinct, and each is
an
old ribbon of a leaf of `e`, the wire `S₆,₀` of the strip of `U`, a renamed old ribbon of a leaf of `d` named at the
step
`0` from the slot `5`, or named at a step of the sweep, not `1` there. -/
theorem tag1_slidOlds (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ((tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b).flatMap
        leafOld).Nodup ∧
      ∀ y ∈ (tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b).flatMap
        leafOld, y ∈ (fringe (M.face d)).flatMap leafOld ∨ ∃ t j, y = sweepName b t j ∧
          ((t = 6 ∧ j = 0) ∨ (t = 0 ∧ 5 ≤ j) ∨ (8 ≤ t ∧ t < 8 + 2 * (tag1Interval M hostIn fringe d b).length ∧ j ≠
              1)) := by
  obtain ⟨-,X,St₀⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨nd,olds⟩ := T.sweep_slidOlds (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St₀
  refine ⟨nd,fun y hy => ?_⟩
  rcases olds y hy with h | ⟨k',j,hk,hk',hj,e⟩
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr ⟨6,0,h,Or.inl ⟨rfl,rfl⟩⟩
    · rcases tag1Interval_olds M hostIn fringe d b y h with h | ⟨j,hj,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨0,j,e,Or.inr (Or.inl ⟨rfl,hj⟩)⟩
  · exact Or.inr ⟨k',j,e,Or.inr (Or.inr ⟨hk,hk',hj⟩)⟩

/-- **The separation of the ribbons after the black bigon move** (Section 14): the `Y` ribbons of the stems are
apart from the old ribbons of the fringe leaves, distinct along a stem and apart between stems at distinct vertices; the
old ribbons of the fringe leaves are distinct. -/
theorem tag1_separate (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, ∀ f ∈ fringeBigon M hostIn legs root stem fringe d b j,
      ∀ y ∈ (stemBigon M hostIn legs root stem fringe d b i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]) ∧
    (∀ i ∈ M'.blackDarts, ((stemBigon M hostIn legs root stem fringe d b i).flatMap fun l => [l.1,l.2.1]).Nodup) ∧
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M'.vertex i ≠ M'.vertex j →
      ∀ y ∈ (stemBigon M hostIn legs root stem fringe d b i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ (stemBigon M hostIn legs root stem fringe d b j).flatMap fun l => [l.1,l.2.1]) ∧
    (M'.blackDarts.flatMap fun i => (fringeBigon M hostIn legs root stem fringe d b i).flatMap fun f =>
      f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup := by
  have col := W.coloured
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have survK : ∀ k ∈ M'.blackDarts, srcBigon M d k ∈ M.blackDarts ∧ srcBigon M d k ≠ d ∧
      srcBigon M d k ≠ M.face d := fun k hk => (blackBigon_survivor col bb step hk).2
  have ndS : (M'.blackDarts.map (srcBigon M d)).Nodup := by
    show (M'.blackDarts.map fun k => (dartCrosswalk M.count (M.bigonErased d)).getD k 0).Nodup
    rw [blackBigon_survivors col bb step]; exact M.blackDarts_nodup.filter _
  have inj : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, srcBigon M d i = srcBigon M d j → i = j :=
    fun i hi j hj h => List.inj_on_of_nodup_map ndS hi hj h
  have ndC : (dartCrosswalk M.count (M.bigonErased d)).Nodup := dartCrosswalk_nodup _ _
  have vert : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M.vertex (srcBigon M d i) = M.vertex (srcBigon M d j) →
      M'.vertex i = M'.vertex j := by
    intro i hi j hj v
    have il := (blackBigon_survivor col bb step hi).1
    have jl := (blackBigon_survivor col bb step hj).1
    have := (blackBigon_cut_vertex col col' W.shored bb step (step.getD_mem i il) (step.getD_mem j jl)).mpr v
    rwa [step.idxOf_getD ndC i il,step.idxOf_getD ndC j jl] at this
  -- the `Y` ribbons of a stem after the move
  have ysAll := fun k (hk : k ∈ M'.blackDarts) =>
    T.tag1Stem_ys M m hostIn legs physical old root stem fringe W d bb b hb hrx hry ndAX ndBX ndAY ndBY
      (srcBigon M d k) (survK k hk).1 (survK k hk).2.1 (survK k hk).2.2
  have oldY : ∀ k ∈ M'.blackDarts, ∀ y ∈ chainYs (stem (srcBigon M d k)), y < b := fun k hk y hy =>
    hb y (W.stemNames (survK k hk).1 y (List.mem_append_right _ hy))
  -- the old ribbons of the leaves of the darts other than `d` and `e`: below the base, fixed by the renamings
  obtain ⟨-,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have oldLow : ∀ o ∈ M.blackDarts, ∀ x ∈ (fringe o).flatMap leafOld, x < b := fun o oB x hx => by
    obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
    exact hb x (W.fringe_names oB x (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g x hx⟩))
  have fixOld : ∀ o ∈ M.blackDarts, ∀ g ∈ fringe o, ∀ x ∈ leafOld g,
      (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b) x = x := by
    intro o oB g hg x hx
    have lt := oldLow o oB x (List.mem_flatMap.mpr ⟨g,hg,hx⟩)
    have notHost : x ≠ hostName (M.name (M.rotBefore (M.pair (M.face d)))) := fun e =>
      sepG x (List.mem_flatMap.mpr ⟨(1,_),mem_shapeSlots M 1 _ (by omega) bxB,by
        show x ∈ hostName (M.name (M.rotBefore (M.pair (M.face d)))) ::
          (fringe (M.rotBefore (M.pair (M.face d)))).map FringeLeaf.hostOut
        rw [e]; exact List.mem_cons_self⟩)
        (List.mem_flatMap.mpr ⟨o,oB,List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hx⟩)⟩)
    have tr : sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) x =
        x :=
      sweepTrackName_fix _ b _ 8 _ _ _ x (fun k' _ h => by have := sweepName_ge b k' 1; omega)
        (fun h => by
          have h' : x = sweepName b 0 4 := h
          have := sweepName_ge b 0 4; omega)
        notHost
    show tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b x) = x
    rw [show tag1Track M hostIn legs root stem fringe d b x = x from tr]
    exact T.tag1Merge_low M m hostIn legs physical old root stem fringe W d bb b hb x lt
  -- the old ribbons of the slid leaves, fixed by the merges
  obtain ⟨slidNd,slidOld⟩ := T.tag1_slidOlds M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have fixSlid : ∀ g ∈ tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b,
      ∀ x ∈ leafOld g, tag1Merge M hostIn legs root stem fringe d b x = x := by
    intro g hg x hx
    rcases slidOld x (List.mem_flatMap.mpr ⟨g,hg,hx⟩) with h | ⟨t,j,rfl,h⟩
    · exact T.tag1Merge_low M m hostIn legs physical old root stem fringe W d bb b hb x (oldLow _ eB x h)
    · refine T.tag1Merge_named M m hostIn legs physical old root stem fringe W d bb b hb t j ?_ ?_
      · rcases h with ⟨-,h⟩ | ⟨-,h⟩ | ⟨-,-,h⟩ <;> omega
      · intro hK
        rcases h with ⟨h,-⟩ | ⟨-,h⟩ | ⟨h,-,-⟩ <;> exact ⟨by omega,by omega⟩
  -- the slid leaves are apart from the leaves of the darts other than `e`
  have slidApart : ∀ y ∈ (tag1SlidU M hostIn legs root stem fringe d b ++
      tag1SlidV M hostIn legs root stem fringe d b).flatMap leafOld, ∀ o ∈ M.blackDarts, o ≠ M.face d →
      y ∉ (fringe o).flatMap leafOld := by
    intro y hy o oB oe hy'
    rcases slidOld y hy with h | ⟨t,j,e,-⟩
    · exact flatMap_nodup_apart _ _ W.leafOlds _ eB _ oB (Ne.symm oe) y h hy'
    · have := oldLow o oB y hy'
      have := sweepName_ge b t j
      omega
  -- the old ribbons of the leaves of a dart after the move
  have split : ∀ k ∈ M'.blackDarts, (fringeBigon M hostIn legs root stem fringe d b k).flatMap leafOld =
      (if srcBigon M d k = M.rotBefore (M.pair (M.face d)) then
        (tag1SlidV M hostIn legs root stem fringe d b).flatMap leafOld else []) ++
      (fringe (srcBigon M d k)).flatMap leafOld ++
      (if srcBigon M d k = M.pair (M.rot (M.face d)) then
        (tag1SlidU M hostIn legs root stem fringe d b).flatMap leafOld else []) := by
    intro k hk
    have oB := (survK k hk).1
    have hV : (if srcBigon M d k = M.rotBefore (M.pair (M.face d)) then
          (tag1SlidV M hostIn legs root stem fringe d b).map
            (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b)) else []).flatMap leafOld =
        if srcBigon M d k = M.rotBefore (M.pair (M.face d)) then
          (tag1SlidV M hostIn legs root stem fringe d b).flatMap leafOld else [] := by
      split_ifs
      · exact renameAll_olds_fix _ _ fun g hg x hx => fixSlid g (List.mem_append_right _ hg) x hx
      · rfl
    have hU : (if srcBigon M d k = M.pair (M.rot (M.face d)) then
          (tag1SlidU M hostIn legs root stem fringe d b).map
            (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b)) else []).flatMap leafOld =
        if srcBigon M d k = M.pair (M.rot (M.face d)) then
          (tag1SlidU M hostIn legs root stem fringe d b).flatMap leafOld else [] := by
      split_ifs
      · exact renameAll_olds_fix _ _ fun g hg x hx => fixSlid g (List.mem_append_left _ hg) x hx
      · rfl
    have hF := renameAll_olds_fix _ (fringe (srcBigon M d k)) fun g hg x hx => fixOld _ oB g hg x hx
    show (tag1Fringe M hostIn legs root stem fringe d b (srcBigon M d k)).flatMap leafOld = _
    unfold tag1Fringe
    rw [List.flatMap_append,List.flatMap_append,hV,hF,hU]
  have leafCase : ∀ k ∈ M'.blackDarts, ∀ y ∈ (fringeBigon M hostIn legs root stem fringe d b k).flatMap leafOld,
      y ∈ (fringe (srcBigon M d k)).flatMap leafOld ∨
        y ∈ (tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b).flatMap
          leafOld := by
    intro k hk y hy
    rw [split k hk] at hy
    rw [List.flatMap_append]
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h | h
      · split_ifs at h
        · exact Or.inr (List.mem_append_right _ h)
        · exact absurd h List.not_mem_nil
      · exact Or.inl h
    · split_ifs at h
      · exact Or.inr (List.mem_append_left _ h)
      · exact absurd h List.not_mem_nil
  refine ⟨?_,fun i hi => (ysAll i hi).2,?_,?_⟩
  · -- the `Y` ribbons of the stems are apart from the old ribbons of the leaves
    intro i hi j hj f hf y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ leafOld f at hy'
    have oBi := (survK i hi).1
    have oBj := (survK j hj).1
    rcases leafCase j hj y (List.mem_flatMap.mpr ⟨f,hf,hy'⟩) with hl | hl <;>
      rcases (ysAll i hi).1 y hy with ho | ⟨t,jj,e,hK⟩
    · obtain ⟨g,hg,hyg⟩ := List.mem_flatMap.mp hl
      exact W.stemOld _ oBi _ oBj g hg y ho hyg
    · have := oldLow _ oBj y hl
      have := sweepName_ge b t jj
      omega
    · rcases slidOld y hl with h | ⟨t',j',e',-⟩
      · obtain ⟨g,hg,hyg⟩ := List.mem_flatMap.mp h
        exact W.stemOld _ oBi _ eB g hg y ho hyg
      · have := oldY i hi y ho
        have := sweepName_ge b t' j'
        omega
    · rcases slidOld y hl with h | ⟨t',j',e',h'⟩
      · have := oldLow _ eB y h
        have := sweepName_ge b t jj
        omega
      · obtain ⟨eK,ej⟩ := sweepName_injective b (e.symm.trans e')
        rcases hK with ⟨-,hK⟩ | ⟨-,hK⟩ <;> omega
  · -- stems at distinct vertices share no `Y` ribbon
    intro i hi j hj vne y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ chainYs _ at hy'
    have oBi := (survK i hi).1
    have oBj := (survK j hj).1
    have vsrc : M.vertex (srcBigon M d i) ≠ M.vertex (srcBigon M d j) := fun v => vne (vert i hi j hj v)
    rcases (ysAll i hi).1 y hy with ho | ⟨t,jj,e,hK⟩ <;> rcases (ysAll j hj).1 y hy' with ho' | ⟨t',jj',e',hK'⟩
    · exact W.stemsApart _ oBi _ oBj vsrc y ho ho'
    · have := oldY i hi y ho
      have := sweepName_ge b t' jj'
      omega
    · have := oldY j hj y ho'
      have := sweepName_ge b t jj
      omega
    · obtain ⟨eK,-⟩ := sweepName_injective b (e.symm.trans e')
      rcases hK with ⟨vi,hK⟩ | ⟨vi,hK⟩ <;> rcases hK' with ⟨vj,hK'⟩ | ⟨vj,hK'⟩
      · exact vsrc (vi.trans vj.symm)
      · omega
      · omega
      · exact vsrc (vi.trans vj.symm)
  · -- the old ribbons of the leaves are distinct
    change (M'.blackDarts.flatMap fun i => (fringeBigon M hostIn legs root stem fringe d b i).flatMap leafOld).Nodup
    have L : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have slidNd' := slidNd
    rw [List.flatMap_append] at slidNd'
    obtain ⟨ndU,ndV,apartUV⟩ := List.nodup_append.mp slidNd'
    have inU : ∀ y ∈ (tag1SlidU M hostIn legs root stem fringe d b).flatMap leafOld,
        y ∈ (tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b).flatMap
          leafOld := fun y h => by rw [List.flatMap_append]; exact List.mem_append_left _ h
    have inV : ∀ y ∈ (tag1SlidV M hostIn legs root stem fringe d b).flatMap leafOld,
        y ∈ (tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b).flatMap
          leafOld := fun y h => by rw [List.flatMap_append]; exact List.mem_append_right _ h
    have blockCase : ∀ k ∈ M'.blackDarts, ∀ x ∈ (fringeBigon M hostIn legs root stem fringe d b k).flatMap leafOld,
        (x ∈ (tag1SlidV M hostIn legs root stem fringe d b).flatMap leafOld ∧
          srcBigon M d k = M.rotBefore (M.pair (M.face d))) ∨ x ∈ (fringe (srcBigon M d k)).flatMap leafOld ∨
        (x ∈ (tag1SlidU M hostIn legs root stem fringe d b).flatMap leafOld ∧
          srcBigon M d k = M.pair (M.rot (M.face d))) := by
      intro k hk x hx
      rw [split k hk] at hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · split_ifs at h with c
          · exact Or.inl ⟨h,c⟩
          · exact absurd h List.not_mem_nil
        · exact Or.inr (Or.inl h)
      · split_ifs at h with c
        · exact Or.inr (Or.inr ⟨h,c⟩)
        · exact absurd h List.not_mem_nil
    refine flatMap_nodup_of _ _ M'.blackDarts_nodup (fun k hk => ?_) (fun i hi j hj ne x hx hx' => ?_)
    · obtain ⟨oB,-,oe⟩ := survK k hk
      rw [split k hk]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_,(List.nodup_flatMap.mp L).1 _ oB,?_⟩,?_,?_⟩
      · split_ifs
        · exact ndV
        · exact List.nodup_nil
      · intro a ha c hc e
        rw [← e] at hc
        split_ifs at ha
        · exact slidApart a (inV a ha) _ oB oe hc
        · exact absurd ha List.not_mem_nil
      · split_ifs
        · exact ndU
        · exact List.nodup_nil
      · intro a ha c hc e
        rw [← e] at hc
        split_ifs at hc
        · rcases List.mem_append.mp ha with ha | ha
          · split_ifs at ha
            · exact apartUV a hc a ha rfl
            · exact absurd ha List.not_mem_nil
          · exact slidApart a (inU a hc) _ oB oe ha
        · exact absurd hc List.not_mem_nil
    · obtain ⟨oBi,-,oei⟩ := survK i hi
      obtain ⟨oBj,-,oej⟩ := survK j hj
      have sne : srcBigon M d i ≠ srcBigon M d j := fun e => ne (inj i hi j hj e)
      rcases blockCase i hi x hx with ⟨hv,ci⟩ | hf | ⟨hu,ci⟩ <;>
        rcases blockCase j hj x hx' with ⟨hv',cj⟩ | hf' | ⟨hu',cj⟩
      · exact sne (ci.trans cj.symm)
      · exact slidApart x (inV x hv) _ oBj oej hf'
      · exact apartUV x hu' x hv rfl
      · exact slidApart x (inV x hv') _ oBi oei hf
      · exact flatMap_nodup_apart _ _ L _ oBi _ oBj sne x hf hf'
      · exact slidApart x (inU x hu') _ oBi oei hf
      · exact apartUV x hu x hv' rfl
      · exact slidApart x (inU x hu) _ oBj oej hf'
      · exact sne (ci.trans cj.symm)

end ReplayTable

end SymPlGH.Record.Direct
