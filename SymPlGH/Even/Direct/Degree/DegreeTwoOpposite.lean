module

public import SymPlGH.Even.Direct.Degree.DegreeTwoPlanar
public import SymPlGH.Even.Direct.StemOpposite

/-!
# The two ends of the old ribbons after the degree-two move of case B

Lemmas 14.8 and 14.23: after the two contractions of case B every
ribbon of old letters still has a port with each flag (`tag0WriteB_opposite`, from `degreeTwoLeaf_opposite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The two ends of the old ribbons after the move of case B** (Section 14). -/
theorem tag0WriteB_opposite (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (opp : ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd) :
    ∀ e ∈ (T.tag0WriteB M hostIn root stem d m).2.1.map Prod.fst,
      (∀ x ∈ macroWord (T.tag0WriteB M hostIn root stem d m) e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ (T.tag0WriteB M hostIn root stem d m).2.2.flatMap Prod.snd ∧
      (e,true) ∈ (T.tag0WriteB M hostIn root stem d m).2.2.flatMap Prod.snd := by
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
  have opp₀ : ∀ e ∈ m₀.2.1.map Prod.fst, (∀ x ∈ macroWord m₀ e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ m₀.2.2.flatMap Prod.snd ∧ (e,true) ∈ m₀.2.2.flatMap Prod.snd := fun e he ho =>
    opp e he (by rw [← wm e]; exact ho)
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
  exact degreeTwoLeaf_opposite T m₀ wf₀ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz))
    (root dx) (stem dx) (hostIn dx) (hostName (M.name dx)) _ (by rw [← shZ]; exact hn') sZ
    (by rw [wfun,← shZ]; exact W.chains dz dzB) (by rw [wm]; exact hostIn' dz dzB) (by rw [wm]; exact W.hostWord dz dzB)
    sCx (by rw [wfun]; exact W.chains dx dxB) (by rw [wm]; exact hostIn' dx dxB) fixedX opp₀

end SymPlGH.Record.Direct
