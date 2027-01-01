module

public import SymPlGH.Even.Direct.White.WhitePetalNextNodes
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextASeparate

/-!
# The stems, host paths and COPY legs after the move of a white leaf petal

See Lemma 14.11. After the move the stems end at the corner legs (`ends4`): the
corner `P_j` reads its leg directly, the moved strip of the clearing ends at the old root. The host path of every dart
after the cut runs through its fringe leaves to the host ribbon read by the next corner; the dart before `pair d` runs
through the shifted passed leaves and the leaves `ext` to the ribbon `xb` read by `P_j` (`paths4`). The COPY legs are
the roots of the corners at each vertex after the cut (`copy_legs4`): at the hub, the leg of `P_j` and the new legs of
the clearing at the roots of the other darts.

* `ReplayTable.tag4Connect_hyps`, `ReplayTable.ends4`, `ReplayTable.paths4`, `ReplayTable.copy_legs4`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The data of the loop passage of tag 4 on a written state** (Lemma 14.11): after the contraction of the stem of
the leaf, the hypotheses of the loop passage with the names of the sweep. -/
theorem tag4Connect_hyps (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) :
    T.PetalConnectHyps (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
      (root (M.face (M.rot d))) ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
      (stem (M.face (M.rot d))) (hostName (M.name (M.face (M.rot d)))) (tag4Rename M fringe d base)
      (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) (tag4Chain M legs root d base)
      (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length
      ((T.petalRest M hostIn legs root stem fringe old d).map
        (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))) := by
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d
    w hub (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  exact HF.connect.2.2

/-- **The stems after the move of a white petal end at the corner legs.** -/
theorem ends4 (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ) (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts,
      linkEnd (root4 M legs root stem d base k) (stem4 M legs root stem d base k) = legName (M'.name k) := by
  intro k hk
  obtain ⟨klt,oB,-,-⟩ := whitePetal_survivor W.coloured W.shored w step hk
  rw [step.name k klt]
  by_cases h₀ : srcA M d k = M.face (M.rot d)
  · rw [root4_b _ _ _ _ _ _ _ h₀,stem4_b _ _ _ _ _ _ _ h₀,← h₀]; rfl
  by_cases cx : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []
  · rw [root4_hub _ _ _ _ _ _ _ h₀ cx,stem4_hub _ _ _ _ _ _ _ h₀ cx,linkEnd_clearPrefix]
    exact W.ends _ oB
  · rw [root4_else _ _ _ _ _ _ _ h₀ cx,stem4_else _ _ _ _ _ _ _ h₀ cx]
    exact W.ends _ oB

/-- A black dart other than `pair d` and `rot d` survives the cut of a white petal. -/
theorem whitePetal_inCrosswalk {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) {o : ℕ} (oB : o ∈ M.blackDarts) (oa : o ≠ M.pair d) (odv : o ≠ M.rot d) :
    o ∈ dartCrosswalk M.count (M.vertexErased d) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,bp,-,-,-,-,-⟩ := w.facts col sh
  obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
  refine mem_dartCrosswalk.mpr ⟨olt,fun e => ?_⟩
  rw [mem_vertexErased] at e
  rcases e with e | e | e | e
  · rw [e,w.white] at ob; cases ob
  · exact odv e
  · exact oa e
  · rw [e,bp] at ob; cases ob

/-- **The host paths after the move of a white petal**: every dart after the cut runs through its fringe leaves to the
host ribbon read by the next corner; the dart before `pair d` runs through the shifted passed leaves and the leaves
`ext`, from the host ribbon read by the fused corner to `xb`. -/
theorem paths4 (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (ext : List FringeLeaf) (xb : ℕ)
    (extPath : HostPath (tag4LoopIn M hostIn stem fringe d) ext xb) :
    ∀ k ∈ M'.blackDarts,
      HostPath (hostName (M'.name k)) (fringe4 M hostIn stem fringe d base ext k)
        (hostIn4 M hostIn d xb (M'.face k)) := by
  intro k hk
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,-,-,-,-,fa,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  obtain ⟨klt,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have oS : srcA M d k ∈ dartCrosswalk M.count (M.vertexErased d) := step.getD_mem k klt
  have olt : srcA M d k < M.count := ((M.mem_blackDarts _).mp oB).1
  have face' := whitePetal_cut_face col sh w step oS ((M.mem_blackDarts _).mp oB).2
  have kidx : (dartCrosswalk M.count (M.vertexErased d)).idxOf (srcA M d k) = k := step.idxOf_getD nd k klt
  rw [kidx] at face'
  rw [face',step.name k klt]
  have p₀ := W.paths _ oB
  by_cases hf : M.face (srcA M d k) = M.pair d
  · rw [ite_eq_left_iff.mpr fun h' => absurd hf h']
    have src_t : srcA M d ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face (M.rot d))) = M.face (M.rot d) :=
      getD_idxOf (whitePetal_hub_survives col sh w hub)
    rw [hostIn4_b _ _ _ _ _ src_t]
    have fr : fringe4 M hostIn stem fringe d base ext k =
        fringe (srcA M d k) ++ (shifted4 M hostIn stem fringe d base ++ ext) := by
      unfold fringe4; rw [ite_eq_left_iff.mpr fun h' => absurd hf h']
    rw [fr]
    rw [hf] at p₀
    refine hostPath_append _ _ _ _ _ p₀ ?_
    have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
    unfold tag4LoopIn passIn at extPath
    unfold shifted4
    by_cases hfs : tag4Leaves M hostIn stem fringe d = []
    · simp only [hfs,↓reduceIte,List.nil_append] at extPath ⊢
      exact extPath
    · simp only [hfs,↓reduceIte] at extPath ⊢
      refine hostPath_append _ _ _ _ _ ?_ extPath
      exact hostPath_shift _ _ _ _ _ (by simpa using hfs) (hostPath_renameLeaf _ _ _ _ C.path)
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' hf]
    have fS : M.face (srcA M d k) ∈ dartCrosswalk M.count (M.vertexErased d) := by
      have fb : M.black (M.face (srcA M d k)) = true := by
        rw [col.blackFace _ olt]; exact ((M.mem_blackDarts _).mp oB).2
      refine whitePetal_inCrosswalk col sh w ((M.mem_blackDarts _).mpr ⟨col.face_lt _ olt,fb⟩) hf fun e => ?_
      exact oa (col.faceInj _ _ olt alt (e.trans fa.symm))
    have src_t : srcA M d ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face (srcA M d k))) =
        M.face (srcA M d k) := getD_idxOf fS
    have fb : M.face (srcA M d k) ≠ M.face (M.rot d) := fun e => odv (col.faceInj _ _ olt dvlt e)
    rw [hostIn4_else _ _ _ _ _ (by rw [src_t]; exact fb),src_t]
    have fr : fringe4 M hostIn stem fringe d base ext k = fringe (srcA M d k) := by
      unfold fringe4; rw [ite_eq_right_iff.mpr fun h' => absurd h' hf,List.append_nil]
    rw [fr]
    exact p₀

/-- The root of a dart after the move, read on its dart before the cut. -/
def rootAt4 (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d base o : ℕ) : ℕ :=
  if o = M.face (M.rot d) then legName (M.name (M.face (M.rot d)))
  else if M.vertex o = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
    clearLeg (revChain (tag4Chain M legs root d base)) (root o)
  else root o

/-- **The COPY legs after the move of a white petal** are the roots of the corners at each vertex after the cut: at the
hub, the leg of `P_j` and the legs of the other darts, through the clearing of the stem of `P_j` when it carried
strips. -/
theorem copy_legs4 (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ M'.vertexReps, (legs4 M legs root stem d base v).Perm
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (root4 M legs root stem d base)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  obtain ⟨-,-,sB,-,-,-,-,-⟩ := petal_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes
    W.phys W.ends W.copyLegs W.paths sh W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have ndOb : (Ob₁ ++ [root (M.pair d)]).Nodup := by rw [← order]; exact (List.nodup_append.mp sB).1
  have survMem : ∀ y ∈ M.blackDarts, y ≠ M.pair d → y ≠ M.rot d → y ∈ M'.blackDarts.map (srcA M d) := by
    intro y yB ya ydv
    rw [whitePetal_survivors_src col sh w step]
    exact List.mem_filter.mpr ⟨yB,by simp [ya,ydv]⟩
  set a := M.pair d with ha
  set dv := M.rot d with hdv
  set b := M.face dv with hb
  have bB : b ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have bdv : b ≠ dv := fun h => va (by rw [← vb,h,vdv])
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [a,dv]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dv,a,b]) with hBo
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ a ∧ o ≠ dv := by intro o; simp [hBk]
  have memBo : ∀ o, o ∈ Bo ↔ o ∈ M.blackDarts ∧ o ≠ dv ∧ o ≠ a ∧ o ≠ b := by intro o; simp [hBo]
  have kInfo : ∀ k ∈ M'.blackDarts, k < M'.count ∧ S.getD k 0 ∈ Bk := fun k hk =>
    have h := whitePetal_survivor col sh w step hk
    ⟨h.1,(memBk _).mpr h.2⟩
  have BkS : ∀ o ∈ Bk, o ∈ S := fun o ho =>
    whitePetal_inCrosswalk col sh w ((memBk o).mp ho).1 ((memBk o).mp ho).2.1 ((memBk o).mp ho).2.2
  intro v hv
  obtain ⟨vlt,vrep⟩ : v < M'.count ∧ M'.vertex v = v := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv
  have oS : S.getD v 0 ∈ S := step.getD_mem v vlt
  -- the darts at `v` after the cut, read back
  have back : ∀ y, y ∈ (M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0) ↔
      y ∈ Bk ∧ M.vertex y = M.vertex (S.getD v 0) := by
    intro y
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨hk,vk⟩,rfl⟩
      refine ⟨(kInfo k hk).2,(whitePetal_cut_vertex col col' w step (BkS _ (kInfo k hk).2) oS).mp ?_⟩
      rw [step.idxOf_getD nd k (kInfo k hk).1,step.idxOf_getD nd v vlt,vk,vrep]
    · rintro ⟨hy,cy⟩
      have yS := BkS y hy
      refine ⟨S.idxOf y,⟨?_,?_⟩,getD_idxOf yS⟩
      · obtain ⟨yB,ya,ydv⟩ := (memBk y).mp hy
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (survMem y yB ya ydv)
        change S.idxOf (S.getD k 0) ∈ M'.blackDarts
        rw [step.idxOf_getD nd k (kInfo k hk).1]; exact hk
      · have := (whitePetal_cut_vertex col col' w step yS oS).mpr cy
        rw [step.idxOf_getD nd v vlt,vrep] at this
        exact this
  have ndBack : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy e => ?_) (M'.blackDarts_nodup.filter _)
    have xl := (kInfo x (List.mem_filter.mp hx).1).1
    have yl := (kInfo y (List.mem_filter.mp hy).1).1
    rw [← step.idxOf_getD nd x xl,← step.idxOf_getD nd y yl,e]
  have target : (M'.blackDarts.filter fun k => M'.vertex k = v).map (root4 M legs root stem d base) =
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).map
        (rootAt4 M legs root stem d base) := by
    rw [List.map_map]; rfl
  rw [target]
  by_cases hm : M.vertex (S.getD v 0) = M.vertex a
  · -- the hub
    have lA : legs4 M legs root stem d base v = legName (M.name b) :: tag4OtherLegs M legs root stem d base := by
      unfold legs4 srcA; exact ite_eq_left_iff.mpr fun h => absurd hm h
    rw [lA]
    set BH := Bo.filter fun o => decide (M.vertex o = M.vertex a) with hBH
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm (b :: BH) := by
      refine (List.perm_ext_iff_of_nodup ndBack ?_).mpr fun y => ?_
      · refine List.nodup_cons.mpr ⟨fun h => ((memBo b).mp (List.mem_filter.mp h).1).2.2.2 rfl,
          (M.blackDarts_nodup.filter _).filter _⟩
      · rw [back,hm]
        simp only [List.mem_cons,hBH,List.mem_filter,decide_eq_true_eq,memBk,memBo]
        constructor
        · rintro ⟨⟨yB,ya,ydv⟩,vy⟩
          by_cases yb : y = b
          · exact Or.inl yb
          · exact Or.inr ⟨⟨yB,ydv,ya,yb⟩,vy⟩
        · rintro (rfl | ⟨⟨yB,ydv,ya,-⟩,vy⟩)
          · exact ⟨⟨bB,hub,bdv⟩,vb⟩
          · exact ⟨⟨yB,ya,ydv⟩,vy⟩
    refine List.Perm.trans ?_ (key.map _).symm
    rw [List.map_cons]
    have r₀ : rootAt4 M legs root stem d base b = legName (M.name b) := by
      unfold rootAt4; exact ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [r₀]
    refine List.Perm.cons _ ?_
    have rX : ∀ o ∈ BH, rootAt4 M legs root stem d base o =
        if stem b = [] then root o else clearLeg (revChain (tag4Chain M legs root d base)) (root o) := by
      intro o ho
      obtain ⟨oBo,vo⟩ := List.mem_filter.mp ho
      have vo' : M.vertex o = M.vertex a := by simpa using vo
      have ob : o ≠ b := ((memBo o).mp oBo).2.2.2
      unfold rootAt4
      rw [ite_eq_right_iff.mpr fun h => absurd h ob]
      by_cases hL : stem b = []
      · have n₁ : ¬(M.vertex o = M.vertex a ∧ stem b ≠ []) := fun h => h.2 hL
        rw [ite_eq_right_iff.mpr fun h => absurd h n₁,ite_eq_left_iff.mpr fun h => absurd hL h]
      · rw [ite_eq_left_iff.mpr fun h => absurd ⟨vo',hL⟩ h,ite_eq_right_iff.mpr fun h => absurd h hL]
    rw [List.map_congr_left rX]
    have roots := T.hubRoots_perm M m hostIn legs physical old root stem fringe W d w hub Ob₁ order
    have orderRaw : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
        Ob₁ ++ [root (M.pair d)] := order
    unfold tag4OtherLegs clearOthers
    by_cases hL : stem b = []
    · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
      simp only [hL,↓reduceIte]
      rw [orderRaw,List.dropLast_concat]
      exact roots.symm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hL]
      simp only [hL,↓reduceIte]
      have fst : (tag4Chain M legs root d base).map (·.1) = Ob₁ ++ [root (M.pair d)] := by
        rw [tag4Chain,clearChain_fst,orderRaw]
      rw [revChain_legs _ (by rw [fst]; exact ndOb),fst,List.map_append,List.map_singleton,List.dropLast_concat]
      refine (roots.map (clearLeg (revChain (tag4Chain M legs root d base)))).symm.trans (List.Perm.of_eq ?_)
      rw [List.map_map]; rfl
  · -- a vertex away from the hub
    have lA : legs4 M legs root stem d base v = legs (M.vertex (S.getD v 0)) := by
      unfold legs4 srcA; exact ite_eq_right_iff.mpr fun h => absurd h hm
    rw [lA]
    have oLt : S.getD v 0 < M.count := (mem_dartCrosswalk.mp oS).1
    refine (W.copyLegs _ (col.vertex_mem_reps _ oLt)).trans ?_
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
        (M.blackDarts.filter fun i => M.vertex i = M.vertex (S.getD v 0)) := by
      refine (List.perm_ext_iff_of_nodup ndBack (M.blackDarts_nodup.filter _)).mpr fun y => ?_
      rw [back]
      simp only [List.mem_filter,decide_eq_true_eq,memBk]
      constructor
      · rintro ⟨⟨yB,-,-⟩,cy⟩; exact ⟨yB,cy⟩
      · rintro ⟨yB,vy⟩
        refine ⟨⟨yB,fun e => hm (by rw [← vy,e]),fun e => ?_⟩,vy⟩
        -- the leaf has no surviving dart
        have oNot : M.vertex (S.getD v 0) ≠ M.vertex d := by
          intro h
          obtain ⟨olt',oe⟩ := mem_dartCrosswalk.mp oS
          rcases w.atLeaf col olt' h with h' | h'
          · exact oe ((mem_vertexErased M d _).mpr (Or.inl h'))
          · exact oe ((mem_vertexErased M d _).mpr (Or.inr (Or.inl h')))
        exact oNot (by rw [← vy,e,vdv])
    refine List.Perm.trans ?_ (key.map _).symm
    refine List.Perm.of_eq (List.map_congr_left fun o ho => ?_)
    obtain ⟨-,vo⟩ := List.mem_filter.mp ho
    have vo' : M.vertex o = M.vertex (S.getD v 0) := by simpa using vo
    have ob : o ≠ b := fun e => hm (by rw [← vo',e,vb])
    have oh : ¬(M.vertex o = M.vertex a ∧ stem b ≠ []) := fun h => hm (by rw [← vo',h.1])
    unfold rootAt4
    rw [ite_eq_right_iff.mpr fun h => absurd h ob,ite_eq_right_iff.mpr fun h => absurd h oh]

end ReplayTable

end SymPlGH.Record.Direct
