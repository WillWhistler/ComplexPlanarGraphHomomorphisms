module

public import SymPlGH.Even.Direct.Bigon.BigonNextWritten

/-!
# The host paths after the black bigon move

See Lemma 14.9. The leaves slid to `U` form a host path from the renamed host ribbon
read by the bare corner of `U` to that ribbon (`sweepSlidU_path`); the leaves slid to `V` one from the host ribbon
written
by the bare corner of `V` to its renamed form (`sweepSlidV_path`). So after the black bigon move every corner writes a
host
path to the corner of its face successor (`tag1_paths`): the leaves slid to `V` follow the bare corner `bx`, those slid
to `U` end the host path into the bare corner `ay`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A host path renamed by any renaming is a host path. -/
theorem hostPath_renameAll (ρ : ℕ → ℕ) : ∀ (fs : List FringeLeaf) (a c : ℕ), HostPath a fs c →
    HostPath (ρ a) (fs.map (FringeLeaf.renameAll ρ)) (ρ c)
  | [], a, c, h => by simp only [HostPath,List.map_nil] at h ⊢; rw [h]
  | f :: fs, _, c, ⟨hin,path⟩ => ⟨by simp only [FringeLeaf.renameAll]; rw [hin],hostPath_renameAll ρ fs _ c path⟩

/-- **The leaves slid to `U` form a host path** from the renamed host ribbon read by its bare corner to that ribbon. -/
theorem sweepSlidU_path (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide),
    (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) → U.bin ≠ V.bout →
    HostPath (sweepTrackName s base n k fs U V U.bin) (sweepSlidU s base n k fs U V) U.bin
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, hU, hUV => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName,sweepSlidU,hf,↓reduceIte,Equiv.swap_apply_right]
        refine ⟨rfl,?_⟩
        exact sweepSlidU_path s base n (k+1) rest _ V (fun k' h => hU k' (by omega)) hUV
      · simp only [sweepTrackName,sweepSlidU,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hU (k+1) (by omega)) hUV]
        exact sweepSlidU_path s base n (k+2) _ U _ (fun k' h => hU k' (by omega)) hUV

/-- **The leaves slid to `V` form a host path** from the host ribbon written by its bare corner to its renamed form. -/
theorem sweepSlidV_path (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (vIn : ℕ),
    (∀ k', k ≤ k' → V.bout ≠ sweepName base k' 1) → V.bout ≠ U.bin →
    HostPath V.bout (sweepSlidV s base n k fs U V vIn) (sweepTrackName s base n k fs U V V.bout)
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, vIn, hV, hVU => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName,sweepSlidV,hf,↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (hV k le_rfl) hVU]
        exact sweepSlidV_path s base n (k+1) rest _ V vIn (fun k' h => hV k' (by omega)) hVU
      · simp only [sweepTrackName,sweepSlidV,hf,↓reduceIte,Equiv.swap_apply_right]
        refine hostPath_append _ _ _ _ _ (sweepSlidV_path s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0 }
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          (fun k' h => hV k' (by omega)) hVU) ⟨rfl,rfl⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The host paths after the black bigon move** (Lemma 14.9): every corner of the live map after the cut writes a host
path through its fringe leaves to the host ribbon read by the corner of its face successor. -/
theorem tag1_paths (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, HostPath (hostName (M'.name k)) (fringeBigon M hostIn legs root stem fringe d b k)
      (hostInBigon M hostIn legs root stem fringe d b (M'.face k)) := by
  have col := W.coloured
  obtain ⟨nd4,inB,-,-,-,fe,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨elt,-,-,-,-,pdw,pew,-⟩ := bb.facts col
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨pyB,-,-,fpy⟩ := T.tag1_py M m hostIn legs physical old root stem fringe W d bb
  obtain ⟨hI3,hI4⟩ := T.tag1_bareHostIn M m hostIn legs physical old root stem fringe W d bb b hb
  have ndS : (dartCrosswalk M.count (M.bigonErased d)).Nodup := dartCrosswalk_nodup _ _
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e' => by
    have := sweepName_ge b k j; omega
  have hbxb := hb _ (W.names_of_black T bxB).2
  have hinay : hostIn (M.rot (M.rot (M.face d))) < b := by
    have c : M.cornerOf T.L hostIn (M.rot (M.rot (M.face d))) ∈ m.2.2 := W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem ayB)))))
    exact hb _ (W.wf.ports _ c (hostIn (M.rot (M.rot (M.face d))),false) (by simp [LiveMap.cornerOf,cornerNode]))
  have τinj : Function.Injective (tag1Track M hostIn legs root stem fringe d b) :=
    sweepTrackName_injective _ b _ 8 _ _ _
  have f3 : tag1Track M hostIn legs root stem fringe d b (sweepName b 0 3) = sweepName b 0 3 :=
    sweepTrackName_fix _ b _ 8 _ _ _ _ (fun k' hk e' => by have := (sweepName_injective b e').1; omega)
      (fun e' => by have := (sweepName_injective b e').2; omega) (fun e' => below _ hbxb 0 3 e'.symm)
  -- the face successor is injective on the darts
  have faceInj : ∀ i j, i < M.count → j < M.count → M.face i = M.face j → i = j := fun i j hi hj e => by
    have h := col.rotInj _ (col.pairLt i hi) _ (col.pairLt j hj) e
    calc i = M.pair (M.pair i) := (col.pairPair i hi).symm
      _ = M.pair (M.pair j) := by rw [h]
      _ = j := col.pairPair j hj
  intro k hk
  obtain ⟨klt,oB,od,oe⟩ := blackBigon_survivor col bb step hk
  have oS := step.getD_mem k klt
  have olt := ((M.mem_blackDarts _).mp oB).1
  have ob := ((M.mem_blackDarts _).mp oB).2
  rw [step.name k klt]
  -- the face successor after the cut
  have fo : M'.face k = (dartCrosswalk M.count (M.bigonErased d)).idxOf
      (M.face ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) := by
    have := blackBigon_cut_face col bb step oS ob
    rwa [step.idxOf_getD ndS k klt] at this
  have foB : M.face ((dartCrosswalk M.count (M.bigonErased d)).getD k 0) ∈ M.blackDarts :=
    (M.mem_blackDarts _).mpr ⟨col.face_lt _ olt,by rw [col.blackFace _ olt,ob]⟩
  have foS : M.face ((dartCrosswalk M.count (M.bigonErased d)).getD k 0) ∈ dartCrosswalk M.count (M.bigonErased d) := by
    refine mem_dartCrosswalk.mpr ⟨col.face_lt _ olt,fun h => ?_⟩
    rcases (M.mem_bigonErased d _).mp h with h | h | h | h
    · exact oe (faceInj _ _ olt elt (h.trans fe.symm))
    · exact od (faceInj _ _ olt bb.lt h)
    · have := (M.mem_blackDarts _).mp foB; rw [h,pdw] at this; exact absurd this.2 (by simp)
    · have := (M.mem_blackDarts _).mp foB; rw [h,pew] at this; exact absurd this.2 (by simp)
  rw [fo]
  show HostPath (hostName (M.name ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)))
    (tag1Fringe M hostIn legs root stem fringe d b ((dartCrosswalk M.count (M.bigonErased d)).getD k 0))
    (tag1HostIn M hostIn legs root stem fringe d b ((dartCrosswalk M.count (M.bigonErased d)).getD
      ((dartCrosswalk M.count (M.bigonErased d)).idxOf
        (M.face ((dartCrosswalk M.count (M.bigonErased d)).getD k 0))) 0))
  rw [getD_idxOf foS]
  set o := (dartCrosswalk M.count (M.bigonErased d)).getD k 0 with ho
  -- the renamed fringe leaves of `o` form a host path
  have ren := hostPath_renameAll (tag1Merge M hostIn legs root stem fringe d b ∘
      tag1Track M hostIn legs root stem fringe d b)
    _ _ _ (W.paths o oB)
  -- the end of the path: the host ribbon read by the face successor of `o`
  have endEq : M.face o ≠ M.rot (M.rot (M.face d)) → tag1HostIn M hostIn legs root stem fringe d b (M.face o) =
      (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)
          (hostIn (M.face o)) :=
    fun h => by unfold tag1HostIn; exact ite_eq_right_iff.mpr fun h' => absurd h'.1 h
  -- the leaves slid to `U`, renamed by the merges, continue the path into `ay`
  have pathU : HostPath ((tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)
      (hostIn (M.rot (M.rot (M.face d)))))
      ((tag1SlidU M hostIn legs root stem fringe d b).map
          (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b)))
      (tag1HostIn M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d)))) := by
    have p := hostPath_renameAll (tag1Merge M hostIn legs root stem fringe d b) _ _ _
      (sweepSlidU_path (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (fun k' hk e => by have := (sweepName_injective b e).1; omega) (fun e => below _ hbxb 0 4 e.symm))
    rw [← hI4]
    have hy4 : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠
        tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := fun e => below _ hinay 0 4 (τinj e)
    have hy3 : tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠ sweepName b 0 3 :=
      fun e => below _ hinay 0 3 (τinj (e.trans f3.symm))
    have h43 : tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) ≠ sweepName b 0 3 := fun e => by
      have := (sweepName_injective b (τinj (e.trans f3.symm))).2; omega
    have st : tag1Merge M hostIn legs root stem fringe d b
        (tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4)) =
        tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) := by
      unfold tag1Merge
      simp only [Function.comp_apply]
      rw [mergeRename_single_ne _ _ _ h43,mergeRename_head]
    have sy : (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)
        (hostIn (M.rot (M.rot (M.face d)))) =
        tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) :=
      tag1Merge_fix M hostIn legs root stem fringe d b _ hy3 hy4
    rw [sy,← st]
    exact p
  -- the leaves slid to `V`, renamed by the merges, follow `bx`
  have pathV : HostPath (hostName (M.name (M.rotBefore (M.pair (M.face d)))))
      ((tag1SlidV M hostIn legs root stem fringe d b).map
          (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b)))
      ((tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)
        (hostName (M.name (M.rotBefore (M.pair (M.face d)))))) := by
    have p := hostPath_renameAll (tag1Merge M hostIn legs root stem fringe d b) _ _ _
      (sweepSlidV_path (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))
        (fun k' hk e => below _ hbxb k' 1 e) (fun e => below _ hbxb 0 4 e))
    have μB : tag1Merge M hostIn legs root stem fringe d b (hostName (M.name (M.rotBefore (M.pair (M.face d))))) =
        hostName (M.name (M.rotBefore (M.pair (M.face d)))) := by
      refine tag1Merge_fix M hostIn legs root stem fringe d b _ (below _ hbxb 0 3) fun e' => ?_
      rcases sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (fun k' hk e => by have := (sweepName_injective b e).1; omega) (fun k' hk e => below _ hbxb k' 1 e)
        (fun e => below _ hbxb 0 4 e.symm) with h | ⟨k',-,-,h⟩
      · exact below _ hbxb 0 4 (e'.trans h)
      · exact below _ hbxb k' 1 (e'.trans h)
    have e₁ := p
    rw [show (tag1SideX M legs root stem fringe d b).bout =
        hostName (M.name (M.rotBefore (M.pair (M.face d)))) from rfl,
      μB] at e₁
    exact e₁
  -- the four cases of `o`
  have hN : ∀ i ∈ M.blackDarts, i ≠ M.rotBefore (M.pair (M.face d)) →
      (tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)
          (hostName (M.name i)) =
        hostName (M.name i) := fun i hi ne =>
    tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ (W.names_of_black T hi).2)
        (written_hostName_ne T W hi bxB ne)
  unfold tag1Fringe
  by_cases hbx : o = M.rotBefore (M.pair (M.face d))
  · have pv : HostPath (hostName (M.name o))
        ((tag1SlidV M hostIn legs root stem fringe d b).map
            (FringeLeaf.renameAll (tag1Merge M hostIn legs root stem fringe d b)))
        ((tag1Merge M hostIn legs root stem fringe d b ∘ tag1Track M hostIn legs root stem fringe d b)
          (hostName (M.name o))) := by
      rw [hbx]; exact pathV
    rw [ite_eq_left_iff.mpr fun h => absurd hbx h]
    by_cases hpy : o = M.pair (M.rot (M.face d))
    · -- `o` is both `bx` and the dart before `ay`
      rw [ite_eq_left_iff.mpr fun h => absurd hpy h]
      have fa : M.face o = M.rot (M.rot (M.face d)) := by rw [hpy,fpy]
      rw [fa] at ren ⊢
      exact hostPath_append _ _ _ _ _ (hostPath_append _ _ _ _ _ pv ren) pathU
    · rw [ite_eq_right_iff.mpr fun h => absurd h hpy]
      have fa : M.face o ≠ M.rot (M.rot (M.face d)) := fun h => hpy (faceInj _ _ olt
        (((M.mem_blackDarts _).mp pyB).1) (h.trans fpy.symm))
      rw [endEq fa,List.append_nil]
      exact hostPath_append _ _ _ _ _ pv ren
  · rw [ite_eq_right_iff.mpr fun h => absurd h hbx,List.nil_append]
    by_cases hpy : o = M.pair (M.rot (M.face d))
    · rw [ite_eq_left_iff.mpr fun h => absurd hpy h]
      have fa : M.face o = M.rot (M.rot (M.face d)) := by rw [hpy,fpy]
      rw [hN o oB hbx] at ren
      rw [fa] at ren ⊢
      exact hostPath_append _ _ _ _ _ ren pathU
    · rw [ite_eq_right_iff.mpr fun h => absurd h hpy,List.append_nil]
      have fa : M.face o ≠ M.rot (M.rot (M.face d)) := fun h => hpy (faceInj _ _ olt
        (((M.mem_blackDarts _).mp pyB).1) (h.trans fpy.symm))
      rw [endEq fa,← hN o oB hbx]
      exact ren

end ReplayTable

end SymPlGH.Record.Direct
