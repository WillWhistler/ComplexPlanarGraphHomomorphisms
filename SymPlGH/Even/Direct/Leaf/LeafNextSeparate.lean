module

public import SymPlGH.Even.Direct.Leaf.LeafNextSlidOlds
public import SymPlGH.Even.Direct.Bigon.BigonNextSeparate

/-!
# The separation of the ribbons after the black leaf petal

See Section 14. The `Y` ribbons of a stem after the black leaf petal
are its old `Y` ribbons and, at the hub, the two `Y` ribbons of each strip that the three clearings there moved onto it,
named at the steps of the clearings; they are distinct (`tag2Stem_ys`). The second clearing at the hub moves its first
strip onto the corner of `e`, so the strips it moves onto the other legs do not read its incoming bundle wire `S₆,₀`.
The old ribbons of the leaves slid to `ay` are old ribbons of the leaves of `e`, the wire `S₆,₀`, renamed old ribbons of
the leaves of `d` named at the step `0` from the slot `5`, and ribbons named at the steps of the sweep other than `1`
there (`tag2_slidOlds`); the merge of the host identity of `ay` fixes them (`tag2_slidFix`). Old names lie below the
base and the created ones at or above it, in distinct slots; hence the four separation clauses of the written data
(`tag2_separate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The renaming along the sweep of the black leaf petal sends `U.bin` to itself or to the fresh host ribbon `1` of a
step of the sweep, before its last step. -/
theorem sweepTrackName2_bin_image (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide)
    (V : GraftSide), (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) →
    sweepTrackName2 s base n k fs U V U.bin = U.bin ∨
      ∃ k', k ≤ k' ∧ k' < k + 2 * n ∧ sweepTrackName2 s base n k fs U V U.bin = sweepName base k' 1
  | 0, _, _, _, _, _ => Or.inl rfl
  | _ + 1, _, [], _, _, _ => Or.inl rfl
  | n + 1, k, f :: rest, U, V, hU => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName2,hf,↓reduceIte,Equiv.swap_apply_right]
        refine Or.inr ⟨k,le_rfl,by omega,?_⟩
        exact sweepTrackName2_fix s base n (k+1) rest _ V _
          (fun k' h e => by have := (sweepName_injective base e).1; omega) (fun e => hU k le_rfl e.symm)
      · simp only [sweepTrackName2,hf,↓reduceIte]
        rcases sweepTrackName2_bin_image s base n (k+2) _ U _ (fun k' h => hU k' (by omega)) with h | ⟨k',hk,hk',h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',by omega,by omega,h⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The `Y` ribbons of a stem after the black leaf petal** (Section 14): its old `Y` ribbons and, at the
hub, the ribbons of the steps of the three clearings there, those of the second clearing other than its incoming
bundle wire; they are distinct. -/
theorem tag2Stem_ys (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) :
    (∀ y ∈ chainYs (tag2Stem M hostIn legs root stem fringe d b o),
      y ∈ chainYs (stem o) ∨ ∃ t j, y = sweepName b t j ∧ M.vertex o = M.vertex (M.face d) ∧
        (t = 5 ∨ (t = 6 ∧ j ≠ 0) ∨ t = tag2StepY M hostIn fringe d b)) ∧
      (chainYs (tag2Stem M hostIn legs root stem fringe d b o)).Nodup := by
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
    rw [W.tag2_hry bl hub] at p
    exact p
  have oldY : ∀ y ∈ chainYs (stem o), y < b := fun y hy =>
    hb y (W.stemNames oB y (List.mem_append_right _ hy))
  have oldNd : (chainYs (stem o)).Nodup := W.stemYs o oB
  -- the strips of the closing clearing at the hub
  obtain ⟨outsCY,ndCY⟩ := clearChain_outs b (tag2StepY M hostIn fringe d b)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0
  have linkCY : ∀ r ∈ (tag2ChainCY M hostIn legs root stem fringe d b).map (·.1),
      ∃ l, (clearLinks (sweepName b (tag2StepY M hostIn fringe d b) 0)
        (tag2ChainCY M hostIn legs root stem fringe d b)).lookup r = some l ∧
        (∃ j, l.1 = sweepName b (tag2StepY M hostIn fringe d b) j) ∧
        (∃ j, l.2.1 = sweepName b (tag2StepY M hostIn fringe d b) j) ∧ l.1 ≠ l.2.1 := by
    intro r hr
    obtain ⟨l,hl,-,⟨j₁,-,e₁⟩,⟨j₂,-,e₂⟩,ne⟩ := clearLink_ys b (tag2StepY M hostIn fringe d b) 0
      (tag2ChainCY M hostIn legs root stem fringe d b)
      (by unfold tag2ChainCY; rw [revChain_out]; exact outsCY) (by unfold tag2ChainCY; rw [revChain_out]; exact ndCY)
      r hr
    exact ⟨l,hl,⟨j₁,e₁⟩,⟨j₂,e₂⟩,ne⟩
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · -- the bare corner `ay`: the first strip of the closing clearing at the hub
    subst h₂
    have rFst : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∈
        (tag2ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag2ChainCY
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr List.mem_cons_self
    obtain ⟨l,hl,⟨j₁,e₁⟩,⟨j₂,e₂⟩,ne⟩ := linkCY _ rFst
    have hS : tag2Stem M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) = [l] := by
      simp only [tag2Stem,↓reduceIte]
      rw [hl]; rfl
    rw [hS]
    have hys : chainYs [l] = [l.1,l.2.1] := rfl
    rw [hys]
    refine ⟨fun y hy => Or.inr ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_,j₁,e₁,vay,Or.inr (Or.inr rfl)⟩
      · exact ⟨_,j₂,e₂,vay,Or.inr (Or.inr rfl)⟩
    · exact List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h),List.nodup_singleton _⟩
  by_cases hy : M.vertex o = M.vertex (M.face d)
  · -- a dart at the hub: the strips of the three clearings there, then its old stem
    have ro : root o ∈ tag1OthersY M legs root d := by
      have p := roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
        (tag1OthersY M legs root d) (W.copyLegs _ vy) py₂ eB ayB rfl vay eay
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
        (tag2ChainCY M hostIn legs root stem fringe d b).map (·.1) := by
      unfold tag2ChainCY
      rw [revChain_fst,clearChain_fst]
      exact List.mem_reverse.mpr (List.mem_cons_of_mem _ r₂mem)
    obtain ⟨lC,hlC,⟨jC₁,eC₁⟩,⟨jC₂,eC₂⟩,neC⟩ := linkCY _ cyFst
    have hS : tag2Stem M hostIn legs root stem fringe d b o = lC :: lB :: lA :: stem o := by
      simp only [tag2Stem,h₂,hy,↓reduceIte]
      rw [hlA,hlB',hlC]; rfl
    rw [hS]
    have hys : chainYs (lC :: lB :: lA :: stem o) = lC.1 :: lC.2.1 :: lB.1 :: lB.2.1 :: lA.1 :: lA.2.1 ::
        chainYs (stem o) := rfl
    rw [hys]
    have Kge : 8 ≤ tag2StepY M hostIn fringe d b := by unfold tag2StepY; split_ifs <;> omega
    refine ⟨fun y hy' => ?_,?_⟩
    · simp only [List.mem_cons] at hy'
      rcases hy' with h | h | h | h | h | h | h
      · exact Or.inr ⟨_,jC₁,h.trans eC₁,hy,Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨_,jC₂,h.trans eC₂,hy,Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨6,jB₁,h.trans eB₁,hy,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩
      · exact Or.inr ⟨6,jB₂,h.trans eB₂,hy,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩
      · exact Or.inr ⟨5,jA₁,h.trans eA₁,hy,Or.inl rfl⟩
      · exact Or.inr ⟨5,jA₂,h.trans eA₂,hy,Or.inl rfl⟩
      · exact Or.inl h
    · have hjC : jC₁ ≠ jC₂ := fun e => neC (by rw [eC₁,eC₂,e])
      have hjB : jB₁ ≠ jB₂ := fun e => neB (by rw [eB₁,eB₂,e])
      have hjA : jA₁ ≠ jA₂ := fun e => neA (by rw [eA₁,eA₂,e])
      have Ks : ([tag2StepY M hostIn fringe d b,6,5] : List ℕ).Nodup := List.nodup_cons.mpr
        ⟨by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,by decide⟩
      have h := nodup_blocks b (chainYs (stem o)) oldNd oldY
        [(tag2StepY M hostIn fringe d b,jC₁,jC₂),(6,jB₁,jB₂),(5,jA₁,jA₂)] Ks (by
        intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hjC
        · exact hjB
        · exact hjA)
      rw [eC₁,eC₂,eB₁,eB₂,eA₁,eA₂]
      exact h
  · -- a dart away from the hub keeps its stem
    have hS : tag2Stem M hostIn legs root stem fringe d b o = stem o := by
      simp only [tag2Stem,h₂,hy,↓reduceIte]
    rw [hS]
    exact ⟨fun y h => Or.inl h,oldNd⟩

/-- **The old ribbons of the leaves slid to `ay` by the black leaf petal** (Section 14): they are distinct, and
each is an old ribbon of a leaf of `e`, the wire `S₆,₀` of the strip of the hub, a renamed old ribbon of a leaf of `d`
named at the step `0` from the slot `5`, or named at a step of the sweep, not `1` there. -/
theorem tag2_slidOlds (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ((tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld).Nodup ∧
      ∀ y ∈ (tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld,
        y ∈ (fringe (M.face d)).flatMap leafOld ∨ ∃ t j, y = sweepName b t j ∧
          ((t = 6 ∧ j = 0) ∨ (t = 0 ∧ 5 ≤ j) ∨
            (8 ≤ t ∧ t < 8 + 2 * (tag1Interval M hostIn fringe d b).length ∧ j ≠ 1)) := by
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St₀⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨nd,olds⟩ := T.sweep2_slidOlds (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St₀
  refine ⟨nd,fun y hy => ?_⟩
  rcases olds y hy with h | ⟨k',j,hk,hk',hj,e⟩
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr ⟨6,0,h,Or.inl ⟨rfl,rfl⟩⟩
    · rcases tag1Interval_olds M hostIn fringe d b y h with h | ⟨j,hj,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨0,j,e,Or.inr (Or.inl ⟨rfl,hj⟩)⟩
  · exact Or.inr ⟨k',j,e,Or.inr (Or.inr ⟨hk,hk',hj⟩)⟩

/-- **The merge of the host identity of `ay` fixes the old ribbons of the slid leaves** (Lemma 14.9). -/
theorem tag2_slidFix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ g ∈ tag2SlidU M hostIn legs root stem fringe d b, ∀ x ∈ leafOld g,
      tag2Merge M hostIn legs root stem fringe d b x = x := by
  intro g hg x hx
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-,slidOld⟩ := T.tag2_slidOlds M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  have img := sweepTrackName2_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (fun k' hk' h => by
      have h' : sweepName b 0 4 = sweepName b k' 1 := h
      have := (sweepName_injective b h').1; omega)
  refine tag2Merge_fix M hostIn legs root stem fringe d b x fun h => ?_
  have h' : x = sweepTrackName2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (tag1SideY M legs root stem d b).bin := h
  rcases slidOld x (List.mem_flatMap.mpr ⟨g,hg,hx⟩) with hl | ⟨t,j,rfl,hK⟩
  · obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hl
    have lt : x < b := hb x (W.fringe_names eB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hxf⟩))
    rcases img with e | ⟨k',-,-,e⟩ <;> rw [e] at h'
    · have h'' : x = sweepName b 0 4 := h'
      have := sweepName_ge b 0 4; omega
    · have := sweepName_ge b k' 1; omega
  · rcases img with e | ⟨k',hk',-,e⟩ <;> rw [e] at h'
    · have h'' : sweepName b t j = sweepName b 0 4 := h'
      obtain ⟨e₁,e₂⟩ := sweepName_injective b h''
      rcases hK with ⟨h₁,-⟩ | ⟨-,h₂⟩ | ⟨h₁,-,-⟩ <;> omega
    · obtain ⟨e₁,e₂⟩ := sweepName_injective b h'
      rcases hK with ⟨h₁,-⟩ | ⟨h₁,-⟩ | ⟨-,-,h₃⟩ <;> omega

/-- **The separation of the ribbons after the black leaf petal** (Section 14): the `Y` ribbons of the stems
are apart from the old ribbons of the fringe leaves, distinct along a stem and apart between stems at distinct
vertices; the old ribbons of the fringe leaves are distinct. -/
theorem tag2_separate (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, ∀ f ∈ fringePetal M hostIn legs root stem fringe d b j,
      ∀ y ∈ (stemPetal M hostIn legs root stem fringe d b i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]) ∧
    (∀ i ∈ M'.blackDarts, ((stemPetal M hostIn legs root stem fringe d b i).flatMap fun l => [l.1,l.2.1]).Nodup) ∧
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M'.vertex i ≠ M'.vertex j →
      ∀ y ∈ (stemPetal M hostIn legs root stem fringe d b i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ (stemPetal M hostIn legs root stem fringe d b j).flatMap fun l => [l.1,l.2.1]) ∧
    (M'.blackDarts.flatMap fun i => (fringePetal M hostIn legs root stem fringe d b i).flatMap fun f =>
      f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have survK : ∀ k ∈ M'.blackDarts, srcA M d k ∈ M.blackDarts ∧ srcA M d k ≠ d ∧
      srcA M d k ≠ M.face d := fun k hk => (tag2_survivor col sh bl step hk).2
  have ndS : (M'.blackDarts.map (srcA M d)).Nodup := by
    show (M'.blackDarts.map fun k => (dartCrosswalk M.count (M.vertexErased d)).getD k 0).Nodup
    rw [blackLeaf_survivors col sh bl step]; exact M.blackDarts_nodup.filter _
  have inj : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, srcA M d i = srcA M d j → i = j :=
    fun i hi j hj h => List.inj_on_of_nodup_map ndS hi hj h
  have ndC : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have vert : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M.vertex (srcA M d i) = M.vertex (srcA M d j) →
      M'.vertex i = M'.vertex j := by
    intro i hi j hj v
    have il := (tag2_survivor col sh bl step hi).1
    have jl := (tag2_survivor col sh bl step hj).1
    have := (blackLeaf_cut_vertex col col' sh bl step (step.getD_mem i il) (step.getD_mem j jl)).mpr v
    rwa [step.idxOf_getD ndC i il,step.idxOf_getD ndC j jl] at this
  -- the `Y` ribbons of a stem after the move
  have ysAll := fun k (hk : k ∈ M'.blackDarts) =>
    T.tag2Stem_ys M m hostIn legs physical old root stem fringe W d bl hub b hb (srcA M d k) (survK k hk).1
      (survK k hk).2.1 (survK k hk).2.2
  have oldY : ∀ k ∈ M'.blackDarts, ∀ y ∈ chainYs (stem (srcA M d k)), y < b := fun k hk y hy =>
    hb y (W.stemNames (survK k hk).1 y (List.mem_append_right _ hy))
  have oldLow : ∀ o ∈ M.blackDarts, ∀ x ∈ (fringe o).flatMap leafOld, x < b := fun o oB x hx => by
    obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
    exact hb x (W.fringe_names oB x (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g x hx⟩))
  have Kle : 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ tag2StepY M hostIn fringe d b := by
    unfold tag2StepY; split_ifs <;> omega
  -- the old ribbons of the slid leaves, fixed by the merge
  obtain ⟨slidNd,slidOld⟩ := T.tag2_slidOlds M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  have fixSlid := T.tag2_slidFix M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  -- the slid leaves are apart from the leaves of the darts other than `e`
  have slidApart : ∀ y ∈ (tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld, ∀ o ∈ M.blackDarts,
      o ≠ M.face d → y ∉ (fringe o).flatMap leafOld := by
    intro y hy o oB oe hy'
    rcases slidOld y hy with h | ⟨t,j,e,-⟩
    · exact flatMap_nodup_apart _ _ W.leafOlds _ eB _ oB (Ne.symm oe) y h hy'
    · have := oldLow o oB y hy'
      have := sweepName_ge b t j
      omega
  -- the old ribbons of the leaves of a dart after the move
  have split : ∀ k ∈ M'.blackDarts, (fringePetal M hostIn legs root stem fringe d b k).flatMap leafOld =
      (fringe (srcA M d k)).flatMap leafOld ++
      (if srcA M d k = M.pair (M.rot (M.face d)) then
        (tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld else []) := by
    intro k hk
    have hU : (if srcA M d k = M.pair (M.rot (M.face d)) then
          (tag2SlidU M hostIn legs root stem fringe d b).map
            (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b)) else []).flatMap leafOld =
        if srcA M d k = M.pair (M.rot (M.face d)) then
          (tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld else [] := by
      split_ifs
      · exact renameAll_olds_fix _ _ fun g hg x hx => fixSlid g hg x hx
      · rfl
    show (tag2Fringe M hostIn legs root stem fringe d b (srcA M d k)).flatMap leafOld = _
    unfold tag2Fringe
    rw [List.flatMap_append,hU]
  have leafCase : ∀ k ∈ M'.blackDarts, ∀ y ∈ (fringePetal M hostIn legs root stem fringe d b k).flatMap leafOld,
      y ∈ (fringe (srcA M d k)).flatMap leafOld ∨
        y ∈ (tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld := by
    intro k hk y hy
    rw [split k hk] at hy
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl h
    · split_ifs at h
      · exact Or.inr h
      · exact absurd h List.not_mem_nil
  refine ⟨?_,fun i hi => (ysAll i hi).2,?_,?_⟩
  · -- the `Y` ribbons of the stems are apart from the old ribbons of the leaves
    intro i hi j hj f hf y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ leafOld f at hy'
    have oBi := (survK i hi).1
    have oBj := (survK j hj).1
    rcases leafCase j hj y (List.mem_flatMap.mpr ⟨f,hf,hy'⟩) with hl | hl <;>
      rcases (ysAll i hi).1 y hy with ho | ⟨t,jj,e,-,hK⟩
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
        rcases hK with hK | ⟨hK,hj⟩ | hK <;> rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩ <;> omega
  · -- stems at distinct vertices share no `Y` ribbon
    intro i hi j hj vne y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ chainYs _ at hy'
    have oBi := (survK i hi).1
    have oBj := (survK j hj).1
    have vsrc : M.vertex (srcA M d i) ≠ M.vertex (srcA M d j) := fun v => vne (vert i hi j hj v)
    rcases (ysAll i hi).1 y hy with ho | ⟨t,jj,e,vi,-⟩ <;> rcases (ysAll j hj).1 y hy' with ho' | ⟨t',jj',e',vj,-⟩
    · exact W.stemsApart _ oBi _ oBj vsrc y ho ho'
    · have := oldY i hi y ho
      have := sweepName_ge b t' jj'
      omega
    · have := oldY j hj y ho'
      have := sweepName_ge b t jj
      omega
    · exact vsrc (vi.trans vj.symm)
  · -- the old ribbons of the leaves are distinct
    change (M'.blackDarts.flatMap fun i => (fringePetal M hostIn legs root stem fringe d b i).flatMap leafOld).Nodup
    have L : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have blockCase : ∀ k ∈ M'.blackDarts, ∀ x ∈ (fringePetal M hostIn legs root stem fringe d b k).flatMap leafOld,
        x ∈ (fringe (srcA M d k)).flatMap leafOld ∨
        (x ∈ (tag2SlidU M hostIn legs root stem fringe d b).flatMap leafOld ∧
          srcA M d k = M.pair (M.rot (M.face d))) := by
      intro k hk x hx
      rw [split k hk] at hx
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl h
      · split_ifs at h with c
        · exact Or.inr ⟨h,c⟩
        · exact absurd h List.not_mem_nil
    refine flatMap_nodup_of _ _ M'.blackDarts_nodup (fun k hk => ?_) (fun i hi j hj ne x hx hx' => ?_)
    · obtain ⟨oB,-,oe⟩ := survK k hk
      rw [split k hk]
      refine List.nodup_append.mpr ⟨(List.nodup_flatMap.mp L).1 _ oB,?_,?_⟩
      · split_ifs
        · exact slidNd
        · exact List.nodup_nil
      · intro a ha c hc e
        rw [← e] at hc
        split_ifs at hc
        · exact slidApart a hc _ oB oe ha
        · exact absurd hc List.not_mem_nil
    · obtain ⟨oBi,-,oei⟩ := survK i hi
      obtain ⟨oBj,-,oej⟩ := survK j hj
      have sne : srcA M d i ≠ srcA M d j := fun e => ne (inj i hi j hj e)
      rcases blockCase i hi x hx with hf | ⟨hu,ci⟩ <;> rcases blockCase j hj x hx' with hf' | ⟨hu',cj⟩
      · exact flatMap_nodup_apart _ _ L _ oBi _ oBj sne x hf hf'
      · exact slidApart x hu' _ oBi oei hf
      · exact slidApart x hu _ oBj oej hf'
      · exact sne (ci.trans cj.symm)

end ReplayTable

end SymPlGH.Record.Direct
