module

public import SymPlGH.Even.Direct.StemPlanar
public import SymPlGH.Even.Direct.RegionPlanar
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBNodes
public import SymPlGH.Even.Direct.PlaneNesting

/-!
# The degree-two moves of cases B and C keep the drawing plane

Lemmas 14.8 and 14.23. The moves of cases B and C contract two stems of
a written state (`degreeTwoLeaf_isPlanar`); case C then renames ribbons injectively, which does not change the map
(`Macro.rename_isPlanar`). So the drawings written by `tag0WriteB` and `tag0WriteC` are plane when the state is
(`tag0WriteB_isPlanar`, `tag0WriteC_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of case B keeps the drawing plane** (Section 14). -/
theorem tag0WriteB_isPlanar (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) (planar : m.toMap.IsPlanar) :
    (T.tag0WriteB M hostIn root stem d m).toMap.IsPlanar := by
  obtain ⟨sZ,-,-,-,-,-,-,sCx,-,fixedX,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,-,-⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  unfold tag0WriteB
  dsimp only at sZ sCx fixedX shZ one ⊢
  have col := W.coloured
  obtain ⟨dzlt,dzb,rr,-,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have verts := z.vertices col
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  have vNd := verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at vNd
  have darts : [dz,dx,dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨fun e => vNd.1.1 (by rw [e]),fun e => vNd.1.2 (by rw [e])⟩,fun e => vNd.2 (by rw [e])⟩
  have inV : ∀ v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'], v ∈ M.vertexReps := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact col.vertex_mem_reps _ dzlt
    · exact col.vertex_mem_reps _ dxlt
    · exact col.vertex_mem_reps _ dx'lt
  have inB : ∀ i ∈ [dz,dx,dx'], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have wm : ∀ e, macroWord m₀ e = macroWord m e := fun e => macroWord_extendEmpty m W.wf e
  have wfun : macroWord m₀ = macroWord m := funext wm
  have planar₀ : m₀.toMap.IsPlanar := planar
  have layout := degreeTwo_nodes T M m₀.2.2 hostIn legs physical old root stem fringe W.nodes W.phys dz dx dx'
    (M.vertex dz) (M.vertex dx) (M.vertex dx') darts inB verts inV
  dsimp only at layout
  have eZ := stemRegion_of T M hostIn legs root stem dz (W.ends dz dzB)
    (legs_degreeTwo M legs root col W.copyLegs dz dzB rr)
  have eX := stemRegion_of T M hostIn legs root stem dx (W.ends dx dxB) (legs_single M legs root col W.copyLegs dx dxB one)
  have hn' : m₀.2.2.Perm (T.stemRegion (M.shore dz) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
      (T.stemRegion (M.shore dx) (root dx) (hostIn dx) (hostName (M.name dx)) (stem dx) ++
        (((fringe dx).flatMap (FringeLeaf.nodes T) ++ (fringe dz).flatMap (FringeLeaf.nodes T)) ++
          ((copyNode T.L (legs (M.vertex dx')) :: linkNodes (T.strip (M.shore dx')) (root dx') (stem dx')) ++
            ([M.cornerOf T.L hostIn dx'] ++ ((fringe dx').flatMap (FringeLeaf.nodes T) ++
              ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
              (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
                (fun v => copyNode T.L (legs v)) ++
              (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
                linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
                old))))))) := by
    rw [← eZ,← eX]
    refine layout.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  exact degreeTwoLeaf_isPlanar T m₀ wf₀ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz))
    (root dx) (stem dx) (hostIn dx) (hostName (M.name dx)) _ (by rw [← shZ]; exact hn') sZ
    (by rw [wfun,← shZ]; exact W.chains dz dzB) (by rw [wm]; exact hostIn' dz dzB) (by rw [wm]; exact W.hostWord dz dzB)
    sCx fixedX planar₀

/-- **The move of case C keeps the drawing plane** (Section 14). -/
theorem tag0WriteC_isPlanar (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) (planar : m.toMap.IsPlanar) :
    (T.tag0WriteC M hostIn root stem d m).toMap.IsPlanar := by
  obtain ⟨sZ,-,-,-,-,-,-,-,sCx',-,fixedZ'⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',-⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  have wfC := (T.tag0WriteC_value M m hostIn legs physical old root stem fringe W d z one).2
  unfold tag0WriteC at wfC ⊢
  dsimp only at sZ sCx' fixedZ' shZ shX' one wfC ⊢
  have col := W.coloured
  obtain ⟨dzlt,dzb,rr,-,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have verts := z.vertices col
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  have vNd := verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at vNd
  have darts : [dz,dx,dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨fun e => vNd.1.1 (by rw [e]),fun e => vNd.1.2 (by rw [e])⟩,fun e => vNd.2 (by rw [e])⟩
  have inV : ∀ v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'], v ∈ M.vertexReps := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact col.vertex_mem_reps _ dzlt
    · exact col.vertex_mem_reps _ dxlt
    · exact col.vertex_mem_reps _ dx'lt
  have inB : ∀ i ∈ [dz,dx,dx'], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have wm : ∀ e, macroWord m₀ e = macroWord m e := fun e => macroWord_extendEmpty m W.wf e
  have wfun : macroWord m₀ = macroWord m := funext wm
  have planar₀ : m₀.toMap.IsPlanar := planar
  have layout := degreeTwo_nodes T M m₀.2.2 hostIn legs physical old root stem fringe W.nodes W.phys dz dx dx'
    (M.vertex dz) (M.vertex dx) (M.vertex dx') darts inB verts inV
  dsimp only at layout
  have eZ := stemRegion_of T M hostIn legs root stem dz (W.ends dz dzB)
    (legs_degreeTwo M legs root col W.copyLegs dz dzB rr)
  have sx'z : M.shore dx' = !M.shore dz := by rw [shX',shZ,Bool.not_not]
  have eX' := stemRegion_of T M hostIn legs root stem dx' (W.ends dx' dx'B)
    (legs_single M legs root col W.copyLegs dx' dx'B one)
  have hn' : m₀.2.2.Perm (T.stemRegion (M.shore dx') (root dx') (hostIn dx') (hostName (M.name dx')) (stem dx') ++
      (T.stemRegion (M.shore dz) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
        ((M.cornerOf T.L hostIn dx :: ((fringe dx).flatMap (FringeLeaf.nodes T) ++
            (fringe dz).flatMap (FringeLeaf.nodes T))) ++
          ((copyNode T.L (legs (M.vertex dx)) :: linkNodes (T.strip (M.shore dx)) (root dx) (stem dx)) ++
            ((fringe dx').flatMap (FringeLeaf.nodes T) ++
              ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
              (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
                (fun v => copyNode T.L (legs v)) ++
              (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
                linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
                old)))))) := by
    rw [← eZ,← eX']
    refine layout.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have pl := degreeTwoLeaf_isPlanar T m₀ wf₀ (M.shore dz) (root dx') (stem dx') (hostIn dx')
    (hostName (M.name dx')) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) _ (by rw [← sx'z]; exact hn') sCx'
    (by rw [wfun,← sx'z]; exact W.chains dx' dx'B) (by rw [wm]; exact hostIn' dx' dx'B)
    (by rw [wm]; exact W.hostWord dx' dx'B) sZ fixedZ' planar₀
  have spec := T.degreeTwoLeaf_spec m₀ wf₀ (M.shore dz) (root dx') (stem dx') (hostIn dx') (hostName (M.name dx'))
    (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) _ (by rw [← sx'z]; exact hn') sCx'
    (by rw [wfun,← sx'z]; exact W.chains dx' dx'B) (by rw [wm]; exact hostIn' dx' dx'B)
    (by rw [wm]; exact W.hostWord dx' dx'B)
    sZ (by rw [wfun]; exact W.chains dz dzB) (by rw [wm]; exact hostIn' dz dzB) (by rw [wm]; exact W.hostWord dz dzB)
    fixedZ'
  exact Macro.rename_isPlanar _ spec.2.1 _ (Equiv.injective _) pl

end SymPlGH.Record.Direct
