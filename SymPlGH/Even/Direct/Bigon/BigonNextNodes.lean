module

public import SymPlGH.Even.Direct.Bigon.BigonNextLayout
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCNodes
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextB
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
public import SymPlGH.Even.Direct.ShapeCounts

/-!
# The corners and COPY nodes after the black bigon move

See Lemma 14.9. The renaming of the black bigon move fixes every name below the
base other than the host ribbon written by the bare corner `bx` (`tag1Rename_fix`); the bare corner `ay` reads the
fresh host ribbon of step 0 exactly when a leaf was slid to it (`sweepTrackName_bin`). So the corners of the darts after
the cut are the two bare corners and the renamed corners of the rest (`tag1_corners`), and the COPY nodes are the two
COPY nodes on the new legs of the closing and those of the other vertices (`tag1_copies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **No leaf is slid to `U` exactly when the renaming of the sweep fixes the host ribbon read by its bare corner.** -/
theorem sweepTrackName_bin (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide),
    (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) → (∀ k', k ≤ k' → V.bout ≠ sweepName base k' 1) → U.bin ≠ V.bout →
    (sweepTrackName s base n k fs U V U.bin = U.bin ↔ sweepSlidU s base n k fs U V = [])
  | 0, _, _, _, _, _, _, _ => by simp [sweepTrackName,sweepSlidU]
  | _ + 1, _, [], _, _, _, _, _ => by simp [sweepTrackName,sweepSlidU]
  | n + 1, k, f :: rest, U, V, hU, hVb, hUV => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName,sweepSlidU,hf,↓reduceIte,Equiv.swap_apply_right]
        rw [sweepTrackName_fix s base n (k+1) rest { U with y₁ := sweepName base k 0 } V (sweepName base k 1)
          (fun k' h e => by have := (sweepName_injective base e).1; omega) (fun e => hU k le_rfl e.symm)
          (fun e => hVb k le_rfl e.symm)]
        simp only [List.cons_ne_nil,iff_false]
        exact fun e => hU k le_rfl e.symm
      · simp only [sweepTrackName,sweepSlidU,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hU (k+1) (by omega)) hUV]
        exact sweepTrackName_bin s base n (k+2) _ U _ (fun k' h => hU k' (by omega)) (fun k' h => hVb k' (by omega))
          hUV

/-- The renaming of the sweep sends the host ribbon read by the bare corner of `U` to itself or to the fresh name of a
slide. -/
theorem sweepTrackName_bin_image (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide),
    (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) → (∀ k', k ≤ k' → V.bout ≠ sweepName base k' 1) → U.bin ≠ V.bout →
    sweepTrackName s base n k fs U V U.bin = U.bin ∨
      ∃ k', k ≤ k' ∧ k' < k + 2 * n ∧ sweepTrackName s base n k fs U V U.bin = sweepName base k' 1
  | 0, _, _, _, _, _, _, _ => Or.inl rfl
  | _ + 1, _, [], _, _, _, _, _ => Or.inl rfl
  | n + 1, k, f :: rest, U, V, hU, hVb, hUV => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName,hf,↓reduceIte,Equiv.swap_apply_right]
        exact Or.inr ⟨k,le_rfl,by omega,sweepTrackName_fix s base n (k+1) rest _ V (sweepName base k 1)
          (fun k' h e => by have := (sweepName_injective base e).1; omega) (fun e => hU k le_rfl e.symm)
          (fun e => hVb k le_rfl e.symm)⟩
      · simp only [sweepTrackName,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hU (k+1) (by omega)) hUV]
        rcases sweepTrackName_bin_image s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0 } (fun k' h => hU k' (by omega))
          (fun k' h => hVb k' (by omega)) hUV with h | ⟨k',hk',hk'',h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',by omega,by omega,h⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The renaming of the black bigon move fixes the names below the base** other than the host ribbon written by the
bare corner `bx`. -/
theorem tag1Rename_fix (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b x : ℕ) (hx : x < b)
    (h₁ : x ≠ hostName (M.name (M.rotBefore (M.pair (M.face d))))) :
    tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b x) = x := by
  have below : ∀ k j, x ≠ sweepName b k j := fun k j e => by have := sweepName_ge b k j; omega
  have fx : tag1Track M hostIn legs root stem fringe d b x = x :=
    sweepTrackName_fix _ b _ 8 _ _ _ x (fun k' _ => below k' 1) (below 0 4) h₁
  have xay' : x ≠ tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := fun e => below 0 4
    (sweepTrackName_injective _ b _ 8 _ _ _ (fx.trans e))
  unfold tag1Merge
  simp only [Function.comp_apply]
  rw [fx,mergeRename_single_ne _ _ x (below 0 3),mergeRename_single_ne _ _ x xay']

/-- The renaming of the merges fixes the names other than the two merged ones. -/
theorem tag1Merge_fix (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b x : ℕ) (h₃ : x ≠ sweepName b 0 3)
    (h₄ : x ≠ tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4)) :
    tag1Merge M hostIn legs root stem fringe d b x = x := by
  unfold tag1Merge
  simp only [Function.comp_apply]
  rw [mergeRename_single_ne _ _ x h₃,mergeRename_single_ne _ _ x h₄]

/-- The merges name the fresh host ribbon of `bx` by the renamed host ribbon before its two-leg COPY node. -/
theorem tag1Merge_S03 (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (h : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))) ≠
      tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4)) :
    tag1Merge M hostIn legs root stem fringe d b (sweepName b 0 3) =
      tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))) := by
  unfold tag1Merge
  simp only [Function.comp_apply]
  rw [mergeRename_head]
  exact mergeRename_single_ne _ _ _ h

/-- The merges name the renamed fresh host ribbon of `ay` by the renamed host ribbon before its two-leg COPY node. -/
theorem tag1Merge_S04 (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    tag1Merge M hostIn legs root stem fringe d b (sweepName b 0 4) =
      if tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) = sweepName b 0 4 then
        tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d))))
      else sweepName b 0 4 := by
  unfold tag1Merge
  simp only [Function.comp_apply]
  rw [mergeRename_single_ne (tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))))
    (sweepName b 0 3) (sweepName b 0 4) (fun e => by have := (sweepName_injective b e).2; omega)]
  split_ifs with h
  · rw [h,mergeRename_head]
  · exact mergeRename_single_ne _ _ _ (Ne.symm h)

/-- **The host ribbons read by the two bare corners after the black bigon move**: `bx` reads the host ribbon before its
two-leg COPY node renamed by the sweep, `ay` the fresh ribbon of step 0 when a leaf was slid to it and otherwise the
host ribbon before its two-leg COPY node renamed by the sweep. -/
theorem tag1_bareHostIn (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    tag1Merge M hostIn legs root stem fringe d b (sweepName b 0 3) =
        tag1HostIn M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))) ∧
      tag1Merge M hostIn legs root stem fringe d b (sweepName b 0 4) =
        tag1HostIn M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) := by
  obtain ⟨nd4,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have bxay : M.rotBefore (M.pair (M.face d)) ≠ M.rot (M.rot (M.face d)) := by
    intro h; simp [h] at nd4
  have in_names : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst ∧ hostName (M.name i) ∈ m.2.1.map Prod.fst :=
    fun i hi => by
      have c : M.cornerOf T.L hostIn i ∈ m.2.2 := W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi)))))
      exact ⟨W.wf.ports _ c (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode]),
        W.wf.ports _ c (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])⟩
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e => by
    have := sweepName_ge b k j; omega
  have hbxb := hb _ (in_names _ bxB).2
  have hinbx := hb _ (in_names _ bxB).1
  have hinay := hb _ (in_names _ ayB).1
  have τinj : Function.Injective (tag1Track M hostIn legs root stem fringe d b) :=
    sweepTrackName_injective _ b _ 8 _ _ _
  have f3 : tag1Track M hostIn legs root stem fringe d b (sweepName b 0 3) = sweepName b 0 3 :=
    sweepTrackName_fix _ b _ 8 _ _ _ _ (fun k' hk e' => by have := (sweepName_injective b e').1; omega)
      (fun e' => by have := (sweepName_injective b e').2; omega) (fun e' => below _ hbxb 0 3 e'.symm)
  have hx3 : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))) ≠
      sweepName b 0 3 := fun e => below _ hinbx 0 3 (τinj (e.trans f3.symm))
  have hx4 : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))) ≠
      tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := fun e => below _ hinbx 0 4 (τinj e)
  have hy3 : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠ sweepName b 0 3 :=
    fun e => below _ hinay 0 3 (τinj (e.trans f3.symm))
  have hy4 : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠
      tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := fun e => below _ hinay 0 4 (τinj e)
  have bin : tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) = sweepName b 0 4 ↔
      tag1SlidU M hostIn legs root stem fringe d b = [] :=
    sweepTrackName_bin (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (fun k' hk e => by have := (sweepName_injective b e).1; omega) (fun k' hk e => below _ hbxb k' 1 e)
      (fun e => below _ hbxb 0 4 e.symm)
  refine ⟨?_,?_⟩
  · -- `bx`: the merge of its two-leg COPY node names its fresh ribbon by the renamed host ribbon before it
    rw [tag1Merge_S03 M hostIn legs root stem fringe d b hx4]
    unfold tag1HostIn
    rw [ite_eq_right_iff.mpr fun h => absurd h.1 bxay]
    exact (tag1Merge_fix M hostIn legs root stem fringe d b _ hx3 hx4).symm
  · -- `ay`: the merge names `τ S04` by the renamed host ribbon before its two-leg COPY node
    rw [tag1Merge_S04 M hostIn legs root stem fringe d b]
    unfold tag1HostIn
    by_cases hU : tag1SlidU M hostIn legs root stem fringe d b = []
    · rw [ite_eq_left_iff.mpr fun h => absurd (bin.mpr hU) h,ite_eq_right_iff.mpr fun h => absurd hU h.2]
      exact (tag1Merge_fix M hostIn legs root stem fringe d b _ hy3 hy4).symm
    · rw [ite_eq_right_iff.mpr fun h => absurd (bin.mp h) hU,ite_eq_left_iff.mpr fun h => absurd ⟨rfl,hU⟩ h]

/-- The host ribbons written by the corners of two black darts of a written state differ. -/
theorem written_hostName_ne {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i j : ℕ} (hi : i ∈ M.blackDarts)
    (hj : j ∈ M.blackDarts) (ne : i ≠ j) : hostName (M.name i) ≠ hostName (M.name j) := by
  obtain ⟨ndG,-⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  intro e
  have m₁ : hostName (M.name i) ∈ shapePiece M root stem fringe (1,i) := List.mem_cons_self
  have m₂ : hostName (M.name i) ∈ shapePiece M root stem fringe (1,j) := by
    rw [e]; exact List.mem_cons_self
  exact slot_apart (shapePiece M root stem fringe) (shapeSlots M) ndG (mem_shapeSlots M 1 i (by omega) hi)
    (mem_shapeSlots M 1 j (by omega) hj) (by simp [ne]) m₁ m₂

/-- The root of a black dart of a written state is not the host ribbon written by the corner of a black dart. -/
theorem written_root_ne_hostName {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i j : ℕ} (hi : i ∈ M.blackDarts)
    (hj : j ∈ M.blackDarts) : root i ≠ hostName (M.name j) := by
  obtain ⟨ndG,-⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  intro e
  have m₁ : root i ∈ shapePiece M root stem fringe (0,i) := by
    show root i ∈ linkLegs (root i) (stem i)
    cases stem i <;> exact List.mem_cons_self
  have m₂ : root i ∈ shapePiece M root stem fringe (1,j) := by
    rw [e]; exact List.mem_cons_self
  exact slot_apart (shapePiece M root stem fringe) (shapeSlots M) ndG (mem_shapeSlots M 0 i (by omega) hi)
    (mem_shapeSlots M 1 j (by omega) hj) (by simp) m₁ m₂

/-- The new legs of a clearing chain are names of its step. -/
theorem clearChain_new_mem (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ), ∀ x ∈ (clearChain base K os i).map (·.2.1),
    ∃ j, x = sweepName base K j
  | [], _, x, hx => by simp [clearChain] at hx
  | o :: os, i, x, hx => by
      simp only [clearChain,List.map_cons,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨i+1,rfl⟩
      · exact clearChain_new_mem base K os (i+2) x hx

/-- **The COPY nodes after the black bigon move** (Lemma 14.9): the COPY nodes on the new legs of the two clearings that
close the face at `x` and `y`, and the COPY nodes of the other vertices, renamed by the sweep, all renamed by the
merges. -/
theorem tag1_copies (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (M'.copies T.L (legsBigon M hostIn legs root stem fringe d b)).Perm
      ((copyNode T.L ((clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map
            (·.2.1)) ::
        copyNode T.L ((clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
          ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1)) ::
        ((M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])).map
          (fun v => copyNode T.L (legs v))).map (renameNode (tag1Track M hostIn legs root stem fringe d b))).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b))) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,inB,-,-,vde,-,-,-,-,vxR,vyR⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e' => by
    have := sweepName_ge b k j; omega
  have hbxb := hb _ (W.names_of_black T bxB).2
  have τinj : Function.Injective (tag1Track M hostIn legs root stem fringe d b) :=
    sweepTrackName_injective _ b _ 8 _ _ _
  -- the renamed fresh host ribbon of `ay` is a name of an earlier step
  have img := sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (fun k' hk e => by have := (sweepName_injective b e).1; omega) (fun k' hk e => below _ hbxb k' 1 e)
    (fun e => below _ hbxb 0 4 e.symm)
  -- the merges fix the names of the closing steps
  have μK : ∀ K j, 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K →
      tag1Merge M hostIn legs root stem fringe d b (sweepName b K j) = sweepName b K j := by
    intro K j hK
    refine tag1Merge_fix M hostIn legs root stem fringe d b _ (fun e => ?_) (fun e => ?_)
    · have := (sweepName_injective b e).1; omega
    · rcases img with h | ⟨k',-,hk',h⟩
      · have := (sweepName_injective b (e.trans h)).1; omega
      · have := (sweepName_injective b (e.trans h)).1; omega
  have μnew : ∀ K (os : List ℕ), 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K →
      renameNode (tag1Merge M hostIn legs root stem fringe d b) (copyNode T.L ((clearChain b K os 0).map (·.2.1))) =
        copyNode T.L ((clearChain b K os 0).map (·.2.1)) := by
    intro K os hK
    rw [renameNode_copyNode]
    congr 1
    conv_rhs => rw [← List.map_id ((clearChain b K os 0).map (·.2.1))]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨j,rfl⟩ := clearChain_new_mem b K os 0 x hx
    exact μK K j hK
  -- the vertices after the cut, read through the darts before the cut
  have reps := (blackBigon_cut_reps col col' sh bb step).map (fun c => copyNode T.L
    (if c = M.vertex d then (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map (·.2.1)
      else if c = M.vertex (M.face d) then (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1)
      else legs c))
  rw [List.map_map] at reps
  have hV : M.vertexReps.Perm (M.vertex d :: M.vertex (M.face d) ::
      M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])) :=
    perm_split M.vertexReps [M.vertex d,M.vertex (M.face d)] M.vertexReps_nodup
      (List.nodup_cons.mpr ⟨by simpa using vde,List.nodup_singleton _⟩) (by
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · exact vxR
        · exact vyR)
  refine (List.Perm.of_eq ?_).trans (reps.trans ((hV.map _).trans (List.Perm.of_eq ?_)))
  · unfold LiveMap.copies
    exact List.map_congr_left fun v _ => rfl
  · simp only [List.map_cons,List.map_map,↓reduceIte,Ne.symm vde]
    rw [μnew _ _ le_rfl,μnew _ _ (by omega)]
    refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (List.map_congr_left fun v hv => ?_))
    obtain ⟨hvR,hvn⟩ := List.mem_filter.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hvn
    simp only [Function.comp_apply,hvn.1,hvn.2,↓reduceIte,renameNode_copyNode,List.map_map]
    congr 1
    conv_lhs => rw [← List.map_id (legs v)]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((W.copyLegs v hvR).subset hx)
    have iB := (List.mem_filter.mp hi).1
    exact (tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ (W.copy_leg_names hvR _ hx))
      (written_root_ne_hostName T W iB bxB)).symm

/-- **The corners after the black bigon move** (Lemma 14.9): the corners of the darts of the live map after the cut are
the two bare corners and the corners of the darts away from the move, renamed by the sweep, all renamed by the merges.
-/
theorem tag1_corners (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (M'.corners T.L (hostInBigon M hostIn legs root stem fringe d b)).Perm
      ((cornerNode (T.L.corner (M.shore (M.face d))) (tag1SideY M legs root stem d b).r
          (tag1SideY M legs root stem d b).bin (tag1SideY M legs root stem d b).bout ::
        cornerNode (T.L.corner (!M.shore (M.face d))) (tag1SideX M legs root stem fringe d b).r
          (tag1SideX M legs root stem fringe d b).bin (tag1SideX M legs root stem fringe d b).bout ::
        ((M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
          M.rot (M.rot (M.face d))])).map (M.cornerOf T.L hostIn)).map
          (renameNode (tag1Track M hostIn legs root stem fringe d b))).map
        (renameNode (tag1Merge M hostIn legs root stem fringe d b))) := by
  have col := W.coloured
  obtain ⟨nd4,inB,-,-,-,-,se',sbx,say,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨hI3,hI4⟩ := T.tag1_bareHostIn M m hostIn legs physical old root stem fringe W d bb b hb
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨⟨-,dbx,day⟩,⟨ebx,eay⟩,bxay⟩ := nd
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e' => by
    have := sweepName_ge b k j; omega
  have hbxb := hb _ (W.names_of_black T bxB).2
  have τinj : Function.Injective (tag1Track M hostIn legs root stem fringe d b) :=
    sweepTrackName_injective _ b _ 8 _ _ _
  -- the merges fix the names below the base other than the host ribbon written by `bx`, and that one too
  have μfix : ∀ x, x < b → x ≠ hostName (M.name (M.rotBefore (M.pair (M.face d)))) →
      tag1Merge M hostIn legs root stem fringe d b x = x := by
    intro x hx h₁
    refine tag1Merge_fix M hostIn legs root stem fringe d b x (below x hx 0 3) fun e' => ?_
    have f : tag1Track M hostIn legs root stem fringe d b x = x :=
      sweepTrackName_fix _ b _ 8 _ _ _ x (fun k' _ => below x hx k' 1) (below x hx 0 4) h₁
    exact below x hx 0 4 (τinj (f.trans e'))
  have μfixB : tag1Merge M hostIn legs root stem fringe d b (hostName (M.name (M.rotBefore (M.pair (M.face d))))) =
      hostName (M.name (M.rotBefore (M.pair (M.face d)))) := by
    refine tag1Merge_fix M hostIn legs root stem fringe d b _ (below _ hbxb 0 3) fun e' => ?_
    rcases sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (fun k' hk e => by have := (sweepName_injective b e).1; omega) (fun k' hk e => below _ hbxb k' 1 e)
      (fun e => below _ hbxb 0 4 e.symm) with h | ⟨k',-,-,h⟩
    · exact below _ hbxb 0 4 (e'.trans h)
    · exact below _ hbxb k' 1 (e'.trans h)
  -- the corners after the cut, read through the darts before the cut
  have e₁ : M'.corners T.L (hostInBigon M hostIn legs root stem fringe d b) =
      (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).map (fun o => cornerNode (T.L.corner (M.shore o))
        (legName (M.name o)) (tag1HostIn M hostIn legs root stem fringe d b o) (hostName (M.name o))) := by
    unfold LiveMap.corners
    rw [← blackBigon_survivors col bb step,List.map_map]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨klt,-⟩ := blackBigon_survivor col bb step hk
    simp only [Function.comp_apply]
    rw [LiveMap.cornerLabel_eq,step.shore k klt,step.name k klt]
    rfl
  have hS : (M.blackDarts.filter fun i => decide (i ∉ [d,M.face d])).Perm
      (M.rot (M.rot (M.face d)) :: M.rotBefore (M.pair (M.face d)) ::
        M.blackDarts.filter fun i => decide (i ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),
          M.rot (M.rot (M.face d))])) := by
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
  rw [e₁]
  refine (hS.map _).trans (List.Perm.of_eq ?_)
  simp only [List.map_cons,List.map_map]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ ?_)
  · -- the bare corner `ay`
    rw [renameNode_cornerNode,say,← hI4]
    simp only [tag1SideY]
    rw [W.ends _ ayB,μfix _ (hb _ (W.names_of_black T ayB).1) (by unfold legName hostName; omega),
      μfix _ (hb _ (W.names_of_black T ayB).2) (written_hostName_ne T W ayB bxB (Ne.symm bxay))]
  · -- the bare corner `bx`
    rw [renameNode_cornerNode,← hI3]
    simp only [tag1SideX]
    have sx : (!M.shore (M.face d)) = M.shore (M.rotBefore (M.pair (M.face d))) := by
      rw [se',sbx]; simp
    rw [W.ends _ bxB,μfix _ (hb _ (W.names_of_black T bxB).1) (by unfold legName hostName; omega),μfixB,sx]
  · -- the corners away from the move
    refine List.map_congr_left fun o ho => ?_
    obtain ⟨oB,hon⟩ := List.mem_filter.mp ho
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hon
    obtain ⟨-,-,obx,oay⟩ := hon
    simp only [Function.comp_apply,LiveMap.cornerOf,LiveMap.cornerLabel_eq,renameNode_cornerNode]
    have hI : tag1HostIn M hostIn legs root stem fringe d b o =
        tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b (hostIn o)) := by
      unfold tag1HostIn; exact ite_eq_right_iff.mpr fun h => absurd h.1 oay
    rw [hI,tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ (W.names_of_black T oB).1)
        (by unfold legName hostName; omega),
      tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ (W.names_of_black T oB).2)
        (written_hostName_ne T W oB bxB obx)]

end ReplayTable

end SymPlGH.Record.Direct
