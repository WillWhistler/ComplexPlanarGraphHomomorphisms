module

public import SymPlGH.Even.Direct.White.WhitePetalNextData
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextALayout
public import SymPlGH.Even.Direct.Cut.CutFaces

/-!
# The node layout after the move of a white leaf petal

See Lemma 14.11. The contraction of the stem of the leaf `v` renames only the
ribbons of that stem: the ribbons of every fringe leaf, of every other stem and the names of every other black dart are
kept (`keptZ_of_written`: the leaf `v` has one black dart), so the material away from the move is not renamed
(`tag4Rest_fix`). Read through the darts after the cut, the corners after the move are the corners away from the move
and the corner `P_j` reading `xb` (`corners4_perm`); the COPY nodes are those away from the move and the hub COPY node
without the loop (`copies4_perm`); the physical material is the fringe leaves of `P_j`, the shifted passed leaves with
the leaves `ext`, the stems and fringe leaves away from the move, and the strips moved by the clearing of the stem of
`P_j` (`physical4_perm`).

* `LiveMap.WhitePetalAt.degreeTwoBlack`, `whitePetal_survivor`.
* `ReplayTable.tag4Rest_fix`, `ReplayTable.corners4_perm`, `ReplayTable.copies4_perm`, `ReplayTable.physical4_perm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The black dart at the leaf of a white petal is `rot d`. -/
theorem LiveMap.WhitePetalAt.degreeTwoBlack {M : LiveMap} {d : ℕ} (w : M.WhitePetalAt d) :
    M.degreeTwoBlack d = M.rot d := by
  simp [LiveMap.degreeTwoBlack,w.white]

/-- The black darts after the cut of a white petal, read back, are the black darts other than `pair d` and `rot d`. -/
theorem whitePetal_survivors_src {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.blackDarts.map (srcA M d) = M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d]) :=
  whitePetal_survivors col sh w step

/-- A black dart after the cut of a white petal reads back to a black dart other than `pair d` and `rot d`. -/
theorem whitePetal_survivor {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {k : ℕ} (hk : k ∈ M'.blackDarts) :
    k < M'.count ∧ srcA M d k ∈ M.blackDarts ∧ srcA M d k ≠ M.pair d ∧ srcA M d k ≠ M.rot d := by
  refine ⟨((M'.mem_blackDarts k).mp hk).1,?_⟩
  have : srcA M d k ∈ M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d]) := by
    rw [← whitePetal_survivors_src col sh w step]; exact List.mem_map_of_mem hk
  simpa using this

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The material away from the move of a white petal is not renamed by the contraction of the stem of the leaf**:
the fringe leaves of `P_j`, and the corners, COPY nodes, stems and fringe leaves away from the petal. -/
theorem tag4Rest_fix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d) :
    (T.petalRestPhys M hostIn legs root stem fringe d).map
        (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))) =
      T.petalRestPhys M hostIn legs root stem fringe d := by
  have col := W.coloured
  obtain ⟨-,dvlt,blt,-,dvb,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col W.shored
  have e := w.degreeTwoBlack
  have dzB : M.degreeTwoBlack d ∈ M.blackDarts := by rw [e]; exact (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
  have rr : M.rot (M.rot (M.degreeTwoBlack d)) = M.degreeTwoBlack d := by rw [e,w.rotRot]
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have bz : M.face (M.rot d) ≠ M.degreeTwoBlack d := by
    rw [e]; intro h; exact va (by rw [← vb,h,vdv])
  refine map_renameNode_eq_self _ _ fun x hx => ?_
  suffices h : KeptZ M hostIn root stem d x by
    have := h.rename; rwa [e] at this
  simp only [petalRestPhys,portList_append,List.mem_append] at hx
  rcases hx with h | ((h | h) | h)
  · exact T.fringe_fixZ M m hostIn legs physical old root stem fringe W d dzB rr _ bB bz x h
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    obtain ⟨oB,hon⟩ := List.mem_filter.mp ho
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hon
    have oz : o ≠ M.degreeTwoBlack d := by rw [e]; exact hon.1
    simp only [LiveMap.cornerOf,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (K₀.2.2 o oB oz).1
    · exact T.hostIn_keptZ M m hostIn legs physical old root stem fringe W d dzB rr o oB (by rw [e]; exact hon.2.2)
    · exact (K₀.2.2 o oB oz).2
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    obtain ⟨cR,hcn⟩ := List.mem_filter.mp hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hcn
    simp only [copyNode,List.map_map,List.mem_map,Function.comp_def] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((W.copyLegs c cR).subset hl)
    obtain ⟨jB,jv⟩ := List.mem_filter.mp hj
    have jv' : M.vertex j = c := by simpa using jv
    have jz : j ≠ M.degreeTwoBlack d := fun h => hcn.1 (by rw [← jv',h,e])
    exact K₀.2.1 j jB jz _ (List.mem_append_left _ (head_mem_linkLegs _ _))
  · rw [portList_flatMap] at h
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨iB,hin⟩ := List.mem_filter.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hin
    have iz : i ≠ M.degreeTwoBlack d := by rw [e]; exact hin.1
    rw [portList_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact T.stem_fixZ M m hostIn legs physical old root stem fringe W d dzB rr _ i iB iz x hx
    · exact T.fringe_fixZ M m hostIn legs physical old root stem fringe W d dzB rr i iB iz x hx

/-- **The corners after the move of a white petal**: the corners of the survivors away from the move, and the corner
`P_j` reading the host ribbon `xb`. -/
theorem corners4_perm (M M' : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (hostIn : ℕ → ℕ) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (xb : ℕ) :
    (M'.corners T.L (hostIn4 M hostIn d xb)).Perm
      ((M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).map (M.cornerOf T.L hostIn) ++
        [cornerNode (T.L.corner (M.shore (M.face (M.rot d)))) (legName (M.name (M.face (M.rot d)))) xb
          (hostName (M.name (M.face (M.rot d))))]) := by
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  set b := M.face (M.rot d) with hb
  set F : ℕ → MacroVertex := fun o =>
    cornerNode (M.cornerLabel T.L o) (legName (M.name o)) (if o = b then xb else hostIn o) (hostName (M.name o)) with hF
  have e₁ : M'.corners T.L (hostIn4 M hostIn d xb) = (M'.blackDarts.map (srcA M d)).map F := by
    unfold LiveMap.corners
    rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have klt := ((M'.mem_blackDarts k).mp hk).1
    simp only [Function.comp_apply,hF,LiveMap.cornerLabel,hostIn4]
    rw [step.shore k klt,step.name k klt]
    rfl
  rw [e₁,whitePetal_survivors_src col sh w step]
  have bIn : b ∈ M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d]) := by
    refine List.mem_filter.mpr ⟨(M.mem_blackDarts _).mpr ⟨blt,bb⟩,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
    exact ⟨hub,fun h => va (by rw [← vb,h,vdv])⟩
  have sp := perm_split (M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d])) [b]
    (M.blackDarts_nodup.filter _) (List.nodup_singleton _) (fun i hi => by rw [List.mem_singleton.mp hi]; exact bIn)
  have ef : ((M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d])).filter fun x => decide (x ∉ [b])) =
      M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,b]) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases h₁ : i = M.rot d <;> by_cases h₂ : i = M.pair d <;> by_cases h₃ : i = b <;> simp [h₁,h₂,h₃]
  rw [ef] at sp
  refine (sp.map F).trans ?_
  rw [List.map_append,List.map_singleton]
  have Fb : F b = cornerNode (T.L.corner (M.shore b)) (legName (M.name b)) xb (hostName (M.name b)) := by
    simp only [hF,↓reduceIte,LiveMap.cornerLabel_eq]
  have Fo : ∀ o ∈ M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,b]), F o = M.cornerOf T.L hostIn o := by
    intro o ho
    have ob : o ≠ b := by
      have := (List.mem_filter.mp ho).2
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at this
      exact this.2.2
    simp only [hF,ob,↓reduceIte,LiveMap.cornerOf]
  rw [Fb,List.map_congr_left Fo]
  exact List.perm_append_comm

/-- **The COPY nodes after the move of a white petal**: those of the vertices away from the petal, and the hub COPY node
reading the leg of `P_j` and the other legs. -/
theorem copies4_perm (M M' : LiveMap) (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d base : ℕ) (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.copies T.L (legs4 M legs root stem d base)).Perm
      ((M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.rot d),M.vertex (M.pair d)])).map
          (fun v => copyNode T.L (legs v)) ++
        [copyNode T.L (legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base)]) := by
  obtain ⟨alt,-,-,-,-,-,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  set G : ℕ → List ℕ := fun c => if c = M.vertex (M.pair d) then
    legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base else legs c with hG
  have e₁ : M'.copies T.L (legs4 M legs root stem d base) =
      (M'.vertexReps.map fun v => M.vertex (srcA M d v)).map (fun c => copyNode T.L (G c)) := by
    unfold LiveMap.copies; rw [List.map_map]; rfl
  have reps := whitePetal_cut_reps col col' sh w step
    ⟨M.face (M.rot d),whitePetal_hub_survives col sh w hub,vb⟩
  rw [e₁]
  refine (reps.map _).trans ?_
  have hubIn : M.vertex (M.pair d) ∈ M.vertexReps.filter fun c => decide (c ≠ M.vertex d) :=
    List.mem_filter.mpr ⟨col.vertex_mem_reps _ alt,by simpa using va⟩
  have sp := perm_split (M.vertexReps.filter fun c => decide (c ≠ M.vertex d)) [M.vertex (M.pair d)]
    (M.vertexReps_nodup.filter _) (List.nodup_singleton _) (fun c hc => by rw [List.mem_singleton.mp hc]; exact hubIn)
  have ef : ((M.vertexReps.filter fun c => decide (c ≠ M.vertex d)).filter
      fun x => decide (x ∉ [M.vertex (M.pair d)])) =
      M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.rot d),M.vertex (M.pair d)]) := by
    rw [List.filter_filter,vdv]
    refine List.filter_congr fun c _ => ?_
    by_cases h₁ : c = M.vertex d <;> by_cases h₂ : c = M.vertex (M.pair d) <;> simp [h₁,h₂]
  rw [ef] at sp
  refine (sp.map _).trans ?_
  rw [List.map_append,List.map_singleton]
  have Gh : G (M.vertex (M.pair d)) = legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base := by
    simp only [hG,↓reduceIte]
  have Go : ∀ c ∈ M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.rot d),M.vertex (M.pair d)]),
      copyNode T.L (G c) = copyNode T.L (legs c) := by
    intro c hc
    have ch : c ≠ M.vertex (M.pair d) := by
      have := (List.mem_filter.mp hc).2
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at this
      exact this.2
    simp only [hG,ch,↓reduceIte]
  rw [Gh,List.map_congr_left Go]
  exact List.perm_append_comm

/-- The strip moved onto a dart at the hub by the clearing of the stem of `P_j`. -/
def newStrip4 (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d base o : ℕ) :
    List MacroVertex :=
  if M.vertex o = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
    linkNodes (T.strip (M.shore (M.pair d))) (clearLeg (revChain (tag4Chain M legs root d base)) (root o))
      ((clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup (root o)).toList
  else []

/-- The shifted passed leaves and the leaves `ext` at the dart before `pair d`. -/
def shiftNodes4 (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d base : ℕ) (ext : List FringeLeaf) (o : ℕ) : List MacroVertex :=
  if M.face o = M.pair d then (shifted4 M hostIn stem fringe d base ++ ext).flatMap (FringeLeaf.nodes T) else []

/-- The physical material of a dart after the cut, read on its dart before the cut. -/
theorem physical4_dart (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ) (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (ext : List FringeLeaf) (k : ℕ) (hk : k ∈ M'.blackDarts) :
    linkNodes (T.strip (M'.shore k)) (root4 M legs root stem d base k) (stem4 M legs root stem d base k) ++
        (fringe4 M hostIn stem fringe d base ext k).flatMap (FringeLeaf.nodes T) =
      if srcA M d k = M.face (M.rot d) then
        (fringe (srcA M d k)).flatMap (FringeLeaf.nodes T) ++ T.shiftNodes4 M hostIn stem fringe d base ext (srcA M d k)
      else T.newStrip4 M legs root stem d base (srcA M d k) ++
        (linkNodes (T.strip (M.shore (srcA M d k))) (root (srcA M d k)) (stem (srcA M d k)) ++
          (fringe (srcA M d k)).flatMap (FringeLeaf.nodes T)) ++
        T.shiftNodes4 M hostIn stem fringe d base ext (srcA M d k) := by
  have col := W.coloured
  obtain ⟨alt,-⟩ := w.facts col W.shored
  obtain ⟨klt,oB,-,-⟩ := whitePetal_survivor col W.shored w step hk
  have fr : (fringe4 M hostIn stem fringe d base ext k).flatMap (FringeLeaf.nodes T) =
      (fringe (srcA M d k)).flatMap (FringeLeaf.nodes T) ++
        T.shiftNodes4 M hostIn stem fringe d base ext (srcA M d k) := by
    unfold fringe4 shiftNodes4
    rw [List.flatMap_append]
    split_ifs <;> simp
  have sh : M'.shore k = M.shore (srcA M d k) := step.shore k klt
  rw [fr,sh]
  by_cases h₀ : srcA M d k = M.face (M.rot d)
  · rw [ite_eq_left_iff.mpr fun h => absurd h₀ h,root4_b _ _ _ _ _ _ _ h₀,stem4_b _ _ _ _ _ _ _ h₀]
    simp [linkNodes]
  rw [ite_eq_right_iff.mpr fun h => absurd h h₀]
  by_cases cx : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []
  · have sho : M.shore (srcA M d k) = M.shore (M.pair d) :=
      shore_of_vertex col W.shored ((M.mem_blackDarts _).mp oB).1 alt cx.1
    rw [root4_hub _ _ _ _ _ _ _ h₀ cx,stem4_hub _ _ _ _ _ _ _ h₀ cx,linkNodes_clearPrefix]
    unfold newStrip4
    rw [ite_eq_left_iff.mpr fun h => absurd cx h,sho]
    simp only [List.append_assoc]
  · rw [root4_else _ _ _ _ _ _ _ h₀ cx,stem4_else _ _ _ _ _ _ _ h₀ cx]
    unfold newStrip4
    rw [ite_eq_right_iff.mpr fun h => absurd h cx]
    simp only [List.append_assoc,List.nil_append]

/-- The roots of the darts at the hub other than `pair d` and `b = face (rot d)` are the other legs of the hub COPY
node read from the root of `b`, before the root of `pair d`. -/
theorem hubRoots_perm (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)]) :
    (((M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).filter
      fun o => decide (M.vertex o = M.vertex (M.pair d))).map root).Perm Ob₁ := by
  have col := W.coloured
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col W.shored
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  set Bo' := M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.face (M.rot d)]) with hBo'
  have r := T.roots_at_vertex M m hostIn legs physical old root stem fringe W (M.face (M.rot d)) bB Bo' (fun o => by
      simp only [hBo',List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨oB,-,ob⟩,v⟩; exact ⟨oB,v,ob⟩
      · rintro ⟨oB,v,ob⟩
        refine ⟨⟨oB,fun h => va ?_,ob⟩,v⟩
        rw [← vb,← v,h,vdv]) (M.blackDarts_nodup.filter _)
  rw [order] at r
  -- the darts at the hub other than `b`: `pair d` and the others
  have split : (Bo'.filter fun o => decide (M.vertex o = M.vertex (M.face (M.rot d)))).Perm
      (M.pair d :: ((M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).filter
        fun o => decide (M.vertex o = M.vertex (M.pair d)))) := by
    refine (List.perm_ext_iff_of_nodup ((M.blackDarts_nodup.filter _).filter _)
      (List.nodup_cons.mpr ⟨?_,(M.blackDarts_nodup.filter _).filter _⟩)).mpr fun o => ?_
    · simp
    · simp only [hBo',List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq,vb]
      constructor
      · rintro ⟨⟨oB,odv,ob⟩,v⟩
        by_cases oa : o = M.pair d
        · exact Or.inl oa
        · exact Or.inr ⟨⟨oB,odv,oa,ob⟩,v⟩
      · rintro (rfl | ⟨⟨oB,odv,-,ob⟩,v⟩)
        · refine ⟨⟨aB,fun h => va (by rw [h,vdv]),hub.symm⟩,rfl⟩
        · exact ⟨⟨oB,odv,ob⟩,v⟩
  have r' := (split.map root).symm.trans r
  rw [List.map_cons] at r'
  exact (List.perm_cons _).mp (r'.trans (List.perm_append_singleton _ _))

/-- The strips moved by the clearing of the stem of `P_j`, summed over the darts at the hub, form the moved chain
without its first strip (the strip on the leg of `P_i`, which belongs to the loop). -/
theorem newStrips4_perm (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)]) :
    ((M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).flatMap
        fun o => T.newStrip4 M legs root stem d base o).Perm
      (if stem (M.face (M.rot d)) = [] then [] else
        stripChain (T.strip (M.shore (M.pair d)))
          (((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0))
          (revChain (tag4Chain M legs root d base)).tail) := by
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)]) with hBo
  unfold newStrip4
  by_cases hL : stem (M.face (M.rot d)) = []
  · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
    exact List.Perm.of_eq (List.flatMap_eq_nil_iff.mpr fun o _ => ite_eq_right_iff.mpr fun h => absurd hL h.2)
  rw [ite_eq_right_iff.mpr fun h => absurd h hL]
  set tb := tag4Chain M legs root d base with htb
  set rx := root (M.pair d) with hrx
  set w₁ := (tb.map (·.2.2)).headD (sweepName base 2 0) with hw₁
  have tbO : tb.map (·.1) = Ob₁ ++ [rx] := by rw [htb,tag4Chain,clearChain_fst,order]
  have hrev := revChain_eq_cons tb rx Ob₁ tbO 0 (sweepName base 2 0)
  set rest := (revChain tb).tail with hrest
  set la := (tb.map (·.2.1)).getLastD 0 with hla
  -- the legs of the hub other than those of `pair d` and `b` are distinct and differ from the root of `pair d`
  obtain ⟨-,-,sB,-,-,-,-,-⟩ := petal_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes
    W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  have ndOb : (Ob₁ ++ [rx]).Nodup := by rw [← order]; exact (List.nodup_append.mp sB).1
  have rxOb : rx ∉ Ob₁ := fun h => (List.nodup_append.mp ndOb).2.2 rx h rx List.mem_cons_self rfl
  have restFst : rest.map (·.1) = Ob₁.reverse := by
    rw [hrest,List.map_tail,revChain_fst,tbO]
    simp
  have roots := T.hubRoots_perm M m hostIn legs physical old root stem fringe W d w hub Ob₁ order
  have cond : (Bo.flatMap fun o => if M.vertex o = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
      linkNodes (T.strip (M.shore (M.pair d))) (clearLeg (revChain tb) (root o))
        ((clearLinks (sweepName base 2 0) (revChain tb)).lookup (root o)).toList else []) =
      Bo.flatMap fun o => if M.vertex o = M.vertex (M.pair d) then
      linkNodes (T.strip (M.shore (M.pair d))) (clearLeg (revChain tb) (root o))
        ((clearLinks (sweepName base 2 0) (revChain tb)).lookup (root o)).toList else [] :=
    List.flatMap_congr fun o _ => by simp [hL]
  rw [cond,flatMap_ite_eq_filter,← List.flatMap_map root (fun r => linkNodes (T.strip (M.shore (M.pair d)))
    (clearLeg (revChain tb) r) ((clearLinks (sweepName base 2 0) (revChain tb)).lookup r).toList)]
  -- off the root of `pair d` the moved chain reads as its tail
  have off : ∀ r ∈ (Bo.filter fun o => decide (M.vertex o = M.vertex (M.pair d))).map root,
      linkNodes (T.strip (M.shore (M.pair d))) (clearLeg (revChain tb) r)
          ((clearLinks (sweepName base 2 0) (revChain tb)).lookup r).toList =
        linkNodes (T.strip (M.shore (M.pair d))) (clearLeg rest r) ((clearLinks w₁ rest).lookup r).toList := by
    intro r hr
    have rne : rx ≠ r := fun h => rxOb (by rw [h]; exact roots.subset hr)
    rw [hrev,clearLeg_cons_of_ne _ _ _ _ _ rne]
    have : clearLinks (sweepName base 2 0) ((rx,la,w₁) :: rest) =
        (rx,(sweepName base 2 0,w₁,rx,false)) :: clearLinks w₁ rest := rfl
    rw [this,List.lookup_cons]
    have : (r == rx) = false := by simpa using Ne.symm rne
    rw [this]
  rw [List.flatMap_congr off]
  exact newStrips_sum _ _ _ (by rw [restFst]; exact List.nodup_reverse.mpr (List.nodup_append.mp ndOb).1) _
    (roots.trans (by rw [restFst]; exact (List.reverse_perm _).symm))

/-- **The physical material after the move of a white petal**: the fringe leaves of `P_j`, the shifted passed leaves
with
the leaves `ext`, the stems and fringe leaves away from the move, and the strips moved by the clearing of the stem of
`P_j` onto the other hub legs. -/
theorem physical4_perm (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d base : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (ext : List FringeLeaf) :
    (T.physical4 M M' hostIn legs root stem fringe d base ext).Perm
      ((fringe (M.face (M.rot d))).flatMap (FringeLeaf.nodes T) ++
        (shifted4 M hostIn stem fringe d base ++ ext).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).flatMap (fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
        (if stem (M.face (M.rot d)) = [] then [] else
          stripChain (T.strip (M.shore (M.pair d)))
            (((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0))
            (revChain (tag4Chain M legs root d base)).tail)) := by
  have col := W.coloured
  have sh := W.shored
  have nx := T.newStrips4_perm M m hostIn legs physical old root stem fringe W d base w hub Ob₁ order
  have e₁ : T.physical4 M M' hostIn legs root stem fringe d base ext =
      (M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d])).flatMap fun o => if o = M.face (M.rot d) then
        (fringe o).flatMap (FringeLeaf.nodes T) ++ T.shiftNodes4 M hostIn stem fringe d base ext o
      else T.newStrip4 M legs root stem d base o ++
        (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ++
          T.shiftNodes4 M hostIn stem fringe d base ext o := by
    unfold physical4
    rw [List.flatMap_congr fun k hk =>
      T.physical4_dart M M' m hostIn legs physical old root stem fringe W d base w step ext k hk,
      ← whitePetal_survivors_src col sh w step,List.flatMap_map]
  rw [e₁]
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  obtain ⟨p,plt,fp,pbk,pa,pdv,pb⟩ := w.facePred col sh hub
  set a := M.pair d with ha
  set dv := M.rot d with hdv
  set b := M.face dv with hb
  have bB : b ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have pB : p ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨plt,pbk⟩
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [a,dv]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dv,a,b]) with hBo
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ a ∧ o ≠ dv := by intro o; simp [hBk]
  have memBo : ∀ o, o ∈ Bo ↔ o ∈ M.blackDarts ∧ o ≠ dv ∧ o ≠ a ∧ o ≠ b := by intro o; simp [hBo]
  set G : ℕ → List MacroVertex := fun o => if o = b then
      (fringe o).flatMap (FringeLeaf.nodes T) ++ T.shiftNodes4 M hostIn stem fringe d base ext o
    else T.newStrip4 M legs root stem d base o ++
      (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ++
        T.shiftNodes4 M hostIn stem fringe d base ext o with hG
  have bdv : b ≠ dv := fun h => va (by rw [← vb,h,vdv])
  have BkPerm : Bk.Perm (b :: Bo) := by
    have sp := perm_split Bk [b] (M.blackDarts_nodup.filter _) (List.nodup_singleton _) (by
      intro i hi; rw [List.mem_singleton.mp hi]; exact (memBk b).mpr ⟨bB,hub,bdv⟩)
    have e : (Bk.filter fun x => decide (x ∉ [b])) = Bo := by
      rw [hBk,hBo,List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases h₁ : i = dv <;> by_cases h₂ : i = a <;> by_cases h₃ : i = b <;> simp [h₁,h₂,h₃]
    rw [e] at sp
    exact sp
  have fb : M.face b ≠ a := fun h => pb (col.faceInj p b plt blt (fp.trans h.symm))
  have shB : T.shiftNodes4 M hostIn stem fringe d base ext b = [] := by
    unfold shiftNodes4; rw [ite_eq_right_iff.mpr fun h => absurd h fb]
  have gB : G b = (fringe b).flatMap (FringeLeaf.nodes T) := by
    simp only [hG,↓reduceIte,shB,List.append_nil]
  have gBo : ∀ o ∈ Bo, G o = T.newStrip4 M legs root stem d base o ++
      (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ++
        T.shiftNodes4 M hostIn stem fringe d base ext o := fun o ho => by
    have : o ≠ b := ((memBo o).mp ho).2.2.2
    simp only [hG,this,↓reduceIte]
  have sn : (Bo.flatMap fun o => T.shiftNodes4 M hostIn stem fringe d base ext o) =
      (shifted4 M hostIn stem fringe d base ++ ext).flatMap (FringeLeaf.nodes T) := by
    unfold shiftNodes4
    exact flatMap_ite_single _ _ p Bo ((memBo p).mpr ⟨pB,pdv,pa,pb⟩) (M.blackDarts_nodup.filter _)
      (fun o ho e => col.faceInj o p ((M.mem_blackDarts o).mp ((memBo o).mp ho).1).1 plt (e.trans fp.symm)) fp
  have s₁ := BkPerm.flatMap_right G
  rw [List.flatMap_cons,gB,List.flatMap_congr gBo] at s₁
  refine s₁.trans ?_
  have a₁ := List.flatMap_append_perm Bo (fun o => T.newStrip4 M legs root stem d base o ++
    (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)))
    (fun o => T.shiftNodes4 M hostIn stem fringe d base ext o)
  have a₂ := List.flatMap_append_perm Bo (fun o => T.newStrip4 M legs root stem d base o)
    (fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T))
  rw [sn] at a₁
  rw [List.perm_iff_count]; intro v
  have c₁ := a₁.count_eq v
  have c₂ := a₂.count_eq v
  have c₅ := nx.count_eq v
  simp only [List.count_append] at c₁ c₂ c₅ ⊢
  omega

/-- The shifted passed leaves are those written by the pass. -/
theorem shifted4_nodes (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d base : ℕ) :
    (shifted4 M hostIn stem fringe d base).flatMap (FringeLeaf.nodes T) =
      if tag4Leaves M hostIn stem fringe d = [] then [] else
        (shiftPath (hostIn (M.pair d)) (hostName (M.name (M.pair d)))
          ((tag4Leaves M hostIn stem fringe d).map (renameLeaf (tag4Rename M fringe d base)))).flatMap
          (FringeLeaf.nodes T) := by
  unfold shifted4; split_ifs <;> rfl

end ReplayTable

end SymPlGH.Record.Direct
