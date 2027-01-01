module

public import SymPlGH.Even.Direct.White.WhiteBigonChordNodes
public import SymPlGH.Even.Direct.White.WhiteBigonChordIdx
public import SymPlGH.Even.Direct.White.WhiteBigonCopyRot

/-!
# The written data after the move on a white bigon read as one chord

See Section 14. After the move the drawing writes the live map after
the cut of the bigon (`tag3WriteChord_written`): the surviving black darts keep their stems and fringe leaves, the darts
of the segment with one more strip on the stem and on every fringe leaf; the surviving `P` reads the host ribbon of the
deleted `P`, the surviving `Q` the one of the deleted `Q`; the COPY nodes of the two vertices of the bigon lose the
roots of the deleted corners; every leg is renamed by the move. The new strips carry the word `W` of the deleted `Q`
stem on their `Y` ribbons; the inner ribbon `w` of that stem, read by the strip of the surviving `P`, is a `Y` ribbon of
no other stem (`chordW_alone`), and the new `Y` ribbons of different corners differ by their indices.

* `chordStem_end`, `chordFringe_path`: the stems end at the leg names and the fringe leaves form the same host paths.
* `bigon_copyLegs`: the COPY legs after the cut of a white bigon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- **The fringe leaves of a dart after the move form the same host path.** -/
theorem chordFringe_path (fringe : ℕ → List FringeLeaf) (D : List ℕ) (base w o : ℕ) (a z : ℕ)
    (h : HostPath a (fringe o) z) : HostPath a (chordFringe fringe D base w o) z := by
  unfold chordFringe
  split_ifs
  · have : ∀ (a : ℕ) (fs : List (FringeLeaf × ℕ)) (j : ℕ), HostPath a (fs.map Prod.fst) z →
        HostPath a (fs.map fun p => chordLeaf base w (j + 1 + p.2) p.1) z := by
      intro a fs j
      induction fs generalizing a with
      | nil => intro h; exact h
      | cons p fs ih =>
          intro h
          obtain ⟨hin,hp⟩ := h
          exact ⟨hin,ih p.1.hostOut hp⟩
    have hz : ((fringe o).zipIdx.map Prod.fst) = fringe o := by simp
    exact this a _ _ (by rw [hz]; exact h)
  · exact h

/-- **The stem of a dart after the move ends at its leg name** (Theorem 14.10): outside the segment the renaming fixes
the end of the stem; on the segment the new strip writes the leg name. -/
theorem chordStem_end (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (σ : ℕ → ℕ)
    (D : List ℕ) (base w o r : ℕ) (hend : linkEnd r (stem o) = legName (M.name o))
    (fixOut : o ∉ D → σ (legName (M.name o)) = legName (M.name o)) :
    linkEnd (σ r) (chordStem M stem fringe σ D base w o) = legName (M.name o) := by
  unfold chordStem
  by_cases ho : o ∈ D
  · simp only [ho,↓reduceIte,chordStemLink]
    exact linkEnd_append_single _ _ _ _ _ _
  · simp only [ho,↓reduceIte,List.append_nil]
    rw [linkEnd_renameLink,hend,fixOut ho]

/-- The renamed ribbons of the old stem of a dart are ribbons of its stem after the move. -/
theorem chordStem_ribbons (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (σ : ℕ → ℕ)
    (D : List ℕ) (base w o r : ℕ) : ∀ e ∈ linkLegs r (stem o) ++ chainYs (stem o),
      σ e ∈ linkLegs (σ r) (chordStem M stem fringe σ D base w o) ++ chainYs (chordStem M stem fringe σ D base w o) := by
  intro e he
  have ren : linkLegs (σ r) ((stem o).map (renameLink σ)) ++ chainYs ((stem o).map (renameLink σ)) =
      (linkLegs r (stem o) ++ chainYs (stem o)).map σ := by
    rw [List.map_append,← linkLegs_renameAll σ r (stem o),← chainYs_renameAll σ (stem o)]
    rfl
  have mem : σ e ∈ linkLegs (σ r) ((stem o).map (renameLink σ)) ++ chainYs ((stem o).map (renameLink σ)) := by
    rw [ren]; exact List.mem_map_of_mem he
  unfold chordStem
  by_cases ho : o ∈ D
  · simp only [ho,↓reduceIte,chordStemLink]
    rcases List.mem_append.mp mem with h | h
    · refine List.mem_append_left _ ?_
      rw [linkLegs_append_single]
      exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      simp only [chainYs,List.flatMap_append] at h ⊢
      exact List.mem_append_left _ h
  · simp only [ho,↓reduceIte,List.append_nil]
    exact mem

/-- The `Y` ribbons of the stem of a dart after the move: its old ones, and on the segment the two of the new strip. -/
theorem chordStem_ys (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (σ : ℕ → ℕ)
    (D : List ℕ) (base w o : ℕ) (hY : ∀ y ∈ chainYs (stem o), σ y = y) :
    chainYs (chordStem M stem fringe σ D base w o) = chainYs (stem o) ++
      (if o ∈ D then [chordYIn base w (chordIdx fringe 0 D o),chordFresh base (chordIdx fringe 0 D o) 2] else []) := by
  have ren : chainYs ((stem o).map (renameLink σ)) = chainYs (stem o) := by
    rw [show (stem o).map (renameLink σ) = (stem o).map fun l => (σ l.1,σ l.2.1,σ l.2.2.1,l.2.2.2) from rfl,
      chainYs_renameAll]
    conv_rhs => rw [← List.map_id (chainYs (stem o))]
    exact List.map_congr_left hY
  unfold chordStem
  by_cases ho : o ∈ D
  · simp only [ho,↓reduceIte,chordStemLink]
    simp only [chainYs,List.flatMap_append] at ren ⊢
    rw [ren]
    simp
  · simp only [ho,↓reduceIte,List.append_nil]
    exact ren

/-- The old ribbons of a fringe leaf of the segment after the move: its old ones and the two of the new strip. -/
theorem chordLeaf_old (base w j : ℕ) (f : FringeLeaf) :
    ReplayTable.leafOld (chordLeaf base w j f) = ReplayTable.leafOld f ++ [chordYIn base w j,chordFresh base j 2] := by
  simp [ReplayTable.leafOld,chordLeaf,List.flatMap_append]

/-- The fringe leaves of a dart after the move: the old ones off the segment, the `k`-th one with its new strip on
it. -/
theorem chordFringe_mem (fringe : ℕ → List FringeLeaf) (D : List ℕ) (base w o : ℕ) (f : FringeLeaf)
    (hf : f ∈ chordFringe fringe D base w o) :
    (o ∉ D ∧ f ∈ fringe o) ∨
      (o ∈ D ∧ ∃ k f₀, (fringe o)[k]? = some f₀ ∧ f = chordLeaf base w (chordIdx fringe 0 D o + 1 + k) f₀) := by
  unfold chordFringe at hf
  by_cases ho : o ∈ D
  · simp only [ho,↓reduceIte] at hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact Or.inr ⟨ho,p.2,p.1,List.mem_zipIdx_iff_getElem?.mp hp,rfl⟩
  · simp only [ho,↓reduceIte] at hf
    exact Or.inl ⟨ho,hf⟩

/-- The `Y` ribbon read by the new strip of the `j`-th corner: `w` for the first corner, the junction ribbon of the
corner before it otherwise. -/
theorem chordYIn_cases (base w j : ℕ) :
    (j = 0 ∧ chordYIn base w j = w) ∨ (0 < j ∧ chordYIn base w j = chordFresh base (j - 1) 3) := by
  by_cases hj : j = 0
  · exact Or.inl ⟨hj,by simp [chordYIn,hj]⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero hj,by simp [chordYIn,hj]⟩

/-- A chain with one more strip at its end keeps its words when the new strip does. -/
theorem ChainWords.snoc {word : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x r : ℕ}
    {L : List StripLink} (h : ChainWords word oldLetters letterPath x r L) (y₁ y₂ next : ℕ) (fr : Bool)
    (leg : word next = [(x,false)]) (same : word y₂ = word y₁) (old : ∀ a ∈ word y₁, a.1 ∈ oldLetters)
    (based : PathChain letterPath 1 (word y₁)) :
    ChainWords word oldLetters letterPath x r (L ++ [(y₁,y₂,next,fr)]) := by
  refine ⟨fun e he => ?_,fun l hl => ?_⟩
  · rw [linkLegs_append_single] at he
    rcases List.mem_append.mp he with he | he
    · exact h.1 e he
    · rw [List.mem_singleton.mp he]; exact leg
  · rcases List.mem_append.mp hl with hl | hl
    · exact h.2 l hl
    · rw [List.mem_singleton.mp hl]; exact ⟨same,old,based⟩

/-- A chain keeps its words when its ribbons keep theirs. -/
theorem chainWords_of_same {word word' : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x r : ℕ}
    {links : List StripLink} (h : ∀ e ∈ linkLegs r links ++ chainYs links, word' e = word e)
    (cw : ChainWords word oldLetters letterPath x r links) : ChainWords word' oldLetters letterPath x r links := by
  have := ChainWords.renameAll (word' := word') id (fun e he => h e he) cw
  simpa using this

/-- **The COPY legs after the cut of a white bigon** (Theorem 14.10): the COPY node of every vertex
after the cut has the
roots of its surviving black darts. -/
theorem bigon_copyLegs {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root)) :
    ∀ v' ∈ M'.vertexReps, (legsW M legs root d v').Perm
      ((M'.blackDarts.filter fun k => M'.vertex k = v').map
        fun k => root ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) := by
  set S := dartCrosswalk M.count (M.bigonErased d) with hS
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  intro v' hv'
  simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hv'
  obtain ⟨vlt,vrep⟩ := hv'
  have vS : S.getD v' 0 ∈ S := step.getD_mem v' vlt
  set V := M.vertex (S.getD v' 0) with hV
  have filt : (M'.blackDarts.filter fun k => M'.vertex k = v') =
      M'.blackDarts.filter fun k => decide (M.vertex (S.getD k 0) = V) := by
    refine List.filter_congr fun k hk => ?_
    have klt := ((M'.mem_blackDarts k).mp hk).1
    have kS : S.getD k 0 ∈ S := step.getD_mem k klt
    have iff := bigon_cut_vertex col col' sh b step kS vS
    rw [step.idxOf_getD nd k klt,step.idxOf_getD nd v' vlt,vrep] at iff
    simp only [iff,hV]
  have lhs : ((M'.blackDarts.filter fun k => decide (M.vertex (S.getD k 0) = V)).map fun k => root (S.getD k 0)) =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).filter
        fun o => decide (M.vertex o = V)).map root := by
    rw [← bigon_survivors col b step,List.filter_map,List.map_map]; rfl
  rw [filt,lhs]
  have Vrep : V ∈ M.vertexReps := col.vertex_mem_reps _ (mem_dartCrosswalk.mp vS).1
  have hb := hLegs V Vrep
  obtain ⟨⟨pB,qB,-,-⟩,-,-,⟨-,-,vPQ⟩⟩ := b.byShore col sh
  unfold legsW legsAt
  rw [← hV]
  by_cases hx : V = M.vertex (M.bigonP d)
  · simp only [hx,↓reduceIte] at hb ⊢
    have e : ((M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).filter
          fun o => decide (M.vertex o = M.vertex (M.bigonP d))) =
        (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.bigonP d))).filter
          fun i => decide (i ≠ M.bigonP d) := by
      simp only [List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases h1 : M.vertex i = M.vertex (M.bigonP d)
      · by_cases h2 : i = M.bigonP d
        · simp [h1,h2]
        · have h3 : i ≠ M.bigonQ d := fun e => vPQ (by rw [← h1,e])
          simp [h1,h2,h3]
      · simp [h1]
    rw [e]
    exact (hb.erase _).trans (map_filter_ne_perm _ (M.blackDarts_nodup.filter _) _
      (List.mem_filter.mpr ⟨pB,by simp⟩) root).symm
  · by_cases hy : V = M.vertex (M.bigonQ d)
    · simp only [hx,hy,Ne.symm vPQ,↓reduceIte] at hb ⊢
      have e : ((M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).filter
            fun o => decide (M.vertex o = M.vertex (M.bigonQ d))) =
          (M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.bigonQ d))).filter
            fun i => decide (i ≠ M.bigonQ d) := by
        simp only [List.filter_filter]
        refine List.filter_congr fun i _ => ?_
        by_cases h1 : M.vertex i = M.vertex (M.bigonQ d)
        · by_cases h2 : i = M.bigonQ d
          · simp [h1,h2]
          · have h3 : i ≠ M.bigonP d := fun e => hx (by rw [hy,← h1,e])
            simp [h1,h2,h3]
        · simp [h1]
      rw [e]
      exact (hb.erase _).trans (map_filter_ne_perm _ (M.blackDarts_nodup.filter _) _
        (List.mem_filter.mpr ⟨qB,by simp⟩) root).symm
    · simp only [hx,hy,↓reduceIte]
      have e : ((M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).filter
            fun o => decide (M.vertex o = V)) = M.blackDarts.filter fun i => decide (M.vertex i = V) := by
        simp only [List.filter_filter]
        refine List.filter_congr fun i _ => ?_
        by_cases h1 : M.vertex i = V
        · have h2 : i ≠ M.bigonP d := fun e => hx (by rw [← h1,e])
          have h3 : i ≠ M.bigonQ d := fun e => hy (by rw [← h1,e])
          simp [h1,h2,h3]
        · simp [h1]
      rw [e]
      exact hb

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The inner ribbon of the deleted `Q` stem is a `Y` ribbon of no other stem**: its two ends are the strip of the
deleted `Q` and the interior. -/
theorem chordW_alone {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    ∀ o ∈ M.blackDarts, o ≠ M.bigonQ d → w ∉ chainYs (stem o) := by
  intro o oB ne hw
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  have B2 : [M.bigonQ d,o].Nodup := by simp [Ne.symm ne]
  have BB : ∀ i ∈ [M.bigonQ d,o], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact qB
    · exact oB
  have split := written_nodes_split T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys
    [M.bigonQ d,o] B2 BB
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at split
  have sub : ((linkNodes (T.strip (M.shore (M.bigonQ d))) (root (M.bigonQ d)) (stem (M.bigonQ d)) ++
      (fringe (M.bigonQ d)).flatMap (FringeLeaf.nodes T)) ++
      (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ++
      Oold).Subperm m.2.2 := by
    refine List.Subperm.trans ?_ split.symm.subperm
    refine List.Subperm.append ((List.sublist_append_right _ _).subperm) ?_
    exact C.interior.trans (List.sublist_append_right _ _).subperm
  have le2 := count_le_two W.wf sub w
  have c1 : 0 < (portList (linkNodes (T.strip (M.shore (M.bigonQ d))) (root (M.bigonQ d)) (stem (M.bigonQ d)) ++
      (fringe (M.bigonQ d)).flatMap (FringeLeaf.nodes T))).count w := by
    refine List.count_pos_iff.mpr ?_
    rw [C.stemQ,C.fringeQ]
    simp [linkNodes,portList,stripNode]
  have c2 : 0 < (portList (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++
      (fringe o).flatMap (FringeLeaf.nodes T))).count w := by
    refine List.count_pos_iff.mpr ?_
    rw [portList_append]
    exact List.mem_append_left _ (chainYs_mem_portList _ _ _ w hw)
  have c3 : 0 < (portList Oold).count w := by
    have := C.ports.count_eq w
    simp only [List.count_append,List.count_cons,List.count_nil] at this
    simp at this
    omega
  rw [portList_append,portList_append,List.count_append,List.count_append] at le2
  omega

include W b in
/-- **The state after the move on a white bigon read as one chord writes the live map after the
cut** (for Lemma 14.13): its corners, COPY nodes, physical material and old nodes are those of
`tag3WriteChord_nodes`, the stems end
at the leg names, the COPY legs are the roots, the host paths pass the same fringe leaves, the chains carry their
strand letters and the word `W` on the new strips, and the names of the physical material stay apart. -/
theorem tag3WriteChord_written (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    {M' : LiveMap} (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) (hostInW M hostIn d)
      (chordLegsAfter M legs root fringe base d) (chordPhysicalAfter T M M' root stem fringe base d w)
      (chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m) (chordRootAfter M root fringe base d)
      (chordStemAfter M stem fringe base d w) (chordFringeAfter M fringe base d w) := by
  have col := W.coloured
  set S := dartCrosswalk M.count (M.bigonErased d) with hS
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore col W.shored
  obtain ⟨-,-,-,-,Dnd,-,-,-,-⟩ := chordDarts_facts col W.shored b
  obtain ⟨-,-,pairs,fix,-⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  have wf' := tag3WriteChord_wellFormed T W b base below mod C
  have nodes' := tag3WriteChord_nodes T W b base below mod C col' step
  have ribbons := tag3WriteChord_ribbons T W b base below mod C
  obtain ⟨legsL,legsF⟩ := tag3WriteChord_legs T W b base below mod C
  have ys := tag3WriteChord_ys T W b base below mod C
  obtain ⟨-,ww'⟩ := tag3WriteChord_w T W b base below mod C
  have alone := chordW_alone T W b C
  have idxLt := chordIdx_lt M fringe base d Dnd
  have apart := chordIdx_apart fringe 0 (M.chordDarts d) Dnd
  -- the word of the deleted `Q` stem
  have lQ := (W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false)
    (by rw [C.stemQ]; exact List.mem_singleton_self _)
  simp only at lQ
  obtain ⟨we₃,oldW,basedW⟩ := lQ
  set σ := chordRename M fringe base d with hσ
  set D := M.chordDarts d with hD
  set m' := T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m with hm'
  -- the ports of the nodes of the layout are ribbons of the drawing
  have inM' : ∀ v ∈ M'.corners T.L (hostInW M hostIn d) ++ M'.copies T.L (chordLegsAfter M legs root fringe base d) ++
      ([] : List (List ℕ)).map (copyNode T.L) ++ chordPhysicalAfter T M M' root stem fringe base d w ++
      chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m, ∀ p ∈ v.2, p.1 ∈ m'.2.1.map Prod.fst :=
    fun v hv p hp => wf'.ports v (nodes'.symm.subset hv) p hp
  have physIn : ∀ k ∈ M'.blackDarts, ∀ v ∈ linkNodes (T.strip (M'.shore k)) (chordRootAfter M root fringe base d k)
      (chordStemAfter M stem fringe base d w k) ++ (chordFringeAfter M fringe base d w k).flatMap (FringeLeaf.nodes T),
      ∀ p ∈ v.2, p.1 ∈ m'.2.1.map Prod.fst := fun k hk v hv p hp =>
    inM' v (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk,hv⟩))) p hp
  have cornerIn : ∀ k ∈ M'.blackDarts, hostName (M'.name k) ∈ m'.2.1.map Prod.fst := by
    intro k hk
    have mem : cornerNode (M'.cornerLabel T.L k) (legName (M'.name k)) (hostInW M hostIn d k) (hostName (M'.name k)) ∈
        M'.corners T.L (hostInW M hostIn d) ++ M'.copies T.L (chordLegsAfter M legs root fringe base d) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ chordPhysicalAfter T M M' root stem fringe base d w ++
        chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun i => cornerNode (M'.cornerLabel T.L i) (legName (M'.name i))
          (hostInW M hostIn d i) (hostName (M'.name i))) hk))))
    exact inM' _ mem (hostName (M'.name k),false) (by simp [cornerNode])
  have copyIn : ∀ v' ∈ M'.vertexReps, ∀ e ∈ chordLegsAfter M legs root fringe base d v', e ∈ m'.2.1.map Prod.fst := by
    intro v' hv' e he
    have mem : copyNode T.L (chordLegsAfter M legs root fringe base d v') ∈
        M'.corners T.L (hostInW M hostIn d) ++ M'.copies T.L (chordLegsAfter M legs root fringe base d) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ chordPhysicalAfter T M M' root stem fringe base d w ++
        chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun v => copyNode T.L (chordLegsAfter M legs root fringe base d v)) hv'))))
    exact inM' _ mem (e,false) (by simp [copyNode,he])
  -- the words of the ribbons below the base, and of the renamed ribbons
  have low : ∀ e ∈ m'.2.1.map Prod.fst, e < base → macroWord m' e = macroWord m e := fun e he lt => by
    rcases ribbons e he with ⟨-,-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩
    · exact h
    · omega
    · omega
  have wordσ : ∀ e ∈ m.2.1.map Prod.fst, (σ e < base → σ e ∈ m'.2.1.map Prod.fst) →
      macroWord m' (σ e) = macroWord m e := by
    intro e he hin
    by_cases lt : σ e < base
    · have fx : σ e = e := chordRename_below T W b base mod e (below e he) lt
      rw [low _ (hin lt) lt,fx]
    · have legOf : ∃ o ∈ D, e = legName (M.name o) := by
        by_contra h
        have hfix : σ e = e := fix e (fun o ho e' => h ⟨o,ho,e'⟩) (fun k e' => by
          have := chordFresh_ge base k 4
          have := below e he
          omega)
        exact lt (by rw [hfix]; exact below e he)
      obtain ⟨o,ho,rfl⟩ := legOf
      have fw : σ (legName (M.name o)) = chordFresh base (chordIdx fringe 0 D o) 4 :=
        pairs _ (chordLegPairs_idx M fringe base 0 D Dnd o ho)
      rw [fw]
      exact (legsL o ho).1
  -- the words of the new `Y` ribbons
  have yInWord : ∀ j < (chordSeg M fringe base d).length, macroWord m' (chordYIn base w j) = macroWord m e₃ := by
    intro j hj
    rcases chordNewYs_yIn M fringe base d w j hj with h | ⟨-,h⟩
    · rw [h,ww',we₃]
    · exact ys _ h
  have yoWord : ∀ j < (chordSeg M fringe base d).length, macroWord m' (chordFresh base j 2) = macroWord m e₃ :=
    fun j hj => ys _ (chordNewYs_yo M fringe base d j hj)
  -- the COPY legs after the move
  have copyLegs' : ∀ v' ∈ M'.vertexReps, (chordLegsAfter M legs root fringe base d v').Perm
      ((M'.blackDarts.filter fun k => M'.vertex k = v').map (chordRootAfter M root fringe base d)) := by
    intro v' hv'
    have h := (bigon_copyLegs col col' W.shored b step legs root W.copyLegs v' hv').map σ
    rw [List.map_map] at h
    exact h
  -- the ribbons of the physical material after the move are ribbons of the drawing
  have chainIn : ∀ k ∈ M'.blackDarts, ∀ e ∈ linkLegs (chordRootAfter M root fringe base d k)
      (chordStemAfter M stem fringe base d w k) ++ chainYs (chordStemAfter M stem fringe base d w k),
      e ∈ m'.2.1.map Prod.fst := by
    intro k hk e he
    by_cases hL : chordStemAfter M stem fringe base d w k = []
    · rw [hL] at he
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at he
      subst he
      have vrep := col'.vertex_mem_reps k ((M'.mem_blackDarts k).mp hk).1
      exact copyIn _ vrep _ ((copyLegs' _ vrep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hk,by simp⟩)))
    · have hp : e ∈ portList (linkNodes (T.strip (M'.shore k)) (chordRootAfter M root fringe base d k)
          (chordStemAfter M stem fringe base d w k)) := by
        rcases List.mem_append.mp he with h | h
        · exact ReplayTable.linkLegs_mem_portList _ _ _ hL e h
        · exact chainYs_mem_portList _ _ _ e h
      obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hpv
      exact physIn k hk v (List.mem_append_left _ hv) p hp'
  have leafIn : ∀ k ∈ M'.blackDarts, ∀ f ∈ chordFringeAfter M fringe base d w k, ∀ e ∈ ReplayTable.leafRibbons f,
      e ∈ m'.2.1.map Prod.fst := by
    intro k hk f hf e he
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp (leafRibbons_ports T f e he)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hpv
    exact physIn k hk v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩)) p hp'
  -- the `Y` ribbons of the old stems are fixed by the renaming and below the base
  have yFix : ∀ o ∈ M.blackDarts, ∀ y ∈ chainYs (stem o), σ y = y := fun o oB y hy =>
    fixOld y (W.stemNames oB y (List.mem_append_right _ hy))
      (fun hs => sep y hs (List.mem_flatMap.mpr ⟨o,oB,List.mem_append_left _ hy⟩))
  have yLow : ∀ o ∈ M.blackDarts, ∀ y ∈ chainYs (stem o), y < base := fun o oB y hy =>
    below y (W.stemNames oB y (List.mem_append_right _ hy))
  have leafLow : ∀ o ∈ M.blackDarts, ∀ f ∈ fringe o, ∀ y ∈ ReplayTable.leafOld f, y < base := fun o oB f hf y hy =>
    below y (W.fringe_names oB y (List.mem_flatMap.mpr ⟨f,hf,ReplayTable.leafOld_mem_ribbons f y hy⟩))
  have wLow : w < base := yLow _ qB w (by rw [C.stemQ]; simp [chainYs])
  have fresh2 : ∀ j, base ≤ chordFresh base j 2 := fun j => le_trans (by omega) (chordFresh_ge base j 2)
  have fresh3 : ∀ j, base ≤ chordFresh base j 3 := fun j => le_trans (by omega) (chordFresh_ge base j 3)
  -- the new `Y` ribbons of two corners with different indices differ
  have newApart : ∀ i i', i ≠ i' → ∀ y ∈ [chordYIn base w i,chordFresh base i 2],
      y ∉ [chordYIn base w i',chordFresh base i' 2] := by
    intro i i' ne y hy hy'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy hy'
    rcases chordYIn_cases base w i with ⟨i0,ei⟩ | ⟨i0,ei⟩ <;>
      rcases chordYIn_cases base w i' with ⟨i0',ei'⟩ | ⟨i0',ei'⟩ <;> rw [ei] at hy <;> rw [ei'] at hy' <;>
      rcases hy with rfl | rfl <;> rcases hy' with h | h
    all_goals first
      | omega
      | (have := fresh2 i'; omega)
      | (have := fresh3 (i' - 1); omega)
      | (have := fresh2 i; omega)
      | (have := fresh3 (i - 1); omega)
      | (have := (chordFresh_inj (by omega) (by omega) h).1; omega)
      | (have := (chordFresh_inj (by omega) (by omega) h).2; omega)
  -- the new `Y` ribbons above the base, and `w`
  have newLow : ∀ i, ∀ y ∈ [chordYIn base w i,chordFresh base i 2], y < base → y = w := by
    intro i y hy lt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases chordYIn_cases base w i with ⟨-,ei⟩ | ⟨-,ei⟩ <;> rw [ei] at hy <;> rcases hy with rfl | rfl
    · rfl
    · have := fresh2 i; omega
    · have := fresh3 (i - 1); omega
    · have := fresh2 i; omega
  refine { wf := wf'
           coloured := col'
           shored := sh'
           nodes := nodes'
           phys := List.Perm.refl _
           ends := fun k hk => ?_
           copyLegs := copyLegs'
           copy_rot := copyRot_map (whiteBigon_copyRot col col' W.shored b step W.copy_rot
             (fun i hi j hj e => W.root_inj hi hj e)) (chordRename M fringe base d)
           paths := fun k hk => ?_
           chains := fun k hk => ?_
           leaves := fun k hk f hf => ?_
           hostWord := fun k hk => ?_
           hostOutWord := fun k hk f hf => ?_
           stemOld := fun i hi j hj f hf y hy => ?_
           stemYs := fun k hk => ?_
           stemsApart := fun i hi j hj hv y hy => ?_
           leafOlds := ?_ }
  · -- the stems end at the leg names
    obtain ⟨klt,oB,-,-⟩ := bigon_survivor col b step hk
    rw [step.name k klt]
    exact chordStem_end M stem fringe σ D base w _ _ (W.ends _ oB)
      (fun oD => fixSlot _ oB 0 (by omega) _ (legName_slot M fringe W.ends oB) (fun _ => oD))
  · -- the host paths
    obtain ⟨klt,oB,-,-⟩ := bigon_survivor col b step hk
    rw [step.name k klt,bigon_hostInW_face col col' W.shored b step hostIn klt]
    exact chordFringe_path fringe D base w _ _ _ (W.paths _ oB)
  · -- the chains of the stems
    obtain ⟨klt,oB,-,-⟩ := bigon_survivor col b step hk
    have cIn := chainIn k hk
    rw [step.shore k klt]
    change ∀ e ∈ linkLegs (σ (root (S.getD k 0))) (chordStem M stem fringe σ D base w (S.getD k 0)) ++
      chainYs (chordStem M stem fringe σ D base w (S.getD k 0)), e ∈ m'.2.1.map Prod.fst at cIn
    change ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand (M.shore (S.getD k 0)))
      (σ (root (S.getD k 0))) (chordStem M stem fringe σ D base w (S.getD k 0))
    generalize S.getD k 0 = o at oB cIn ⊢
    have ren : ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand (M.shore o)) (σ (root o))
        ((stem o).map fun l => (σ l.1,σ l.2.1,σ l.2.2.1,l.2.2.2)) :=
      ChainWords.renameAll σ (fun e he => wordσ e (W.stemNames oB e he)
        (fun _ => cIn _ (chordStem_ribbons M stem fringe σ D base w o (root o) e he))) (W.chains o oB)
    unfold chordStem
    by_cases ho : o ∈ D
    · simp only [ho,↓reduceIte,chordStemLink]
      obtain ⟨lt,-⟩ := idxLt o ho
      refine ChainWords.snoc ren _ _ _ _ ?_ ?_ ?_ ?_
      · rw [(legsL o ho).2]; exact W.legWord T oB
      · rw [yoWord _ lt,yInWord _ lt]
      · rw [yInWord _ lt,we₃]; exact oldW
      · rw [yInWord _ lt,we₃]; exact basedW
    · simp only [ho,↓reduceIte,List.append_nil]
      exact ren
  · -- the fringe leaves
    obtain ⟨-,oB,-,-⟩ := bigon_survivor col b step hk
    have lIn := leafIn k hk f hf
    change f ∈ chordFringe fringe D base w (S.getD k 0) at hf
    generalize S.getD k 0 = o at oB hf
    rcases chordFringe_mem fringe D base w o f hf with ⟨-,hf₀⟩ | ⟨ho,p,f₀,hp,rfl⟩
    · obtain ⟨dec,flags,cw,inp,pc⟩ := W.leaves o oB f hf₀
      have same : ∀ e ∈ ReplayTable.leafRibbons f, macroWord m' e = macroWord m e := fun e he =>
        low e (lIn e he) (below e (W.fringe_names oB e (List.mem_flatMap.mpr ⟨f,hf₀,he⟩)))
      refine ⟨dec,flags,chainWords_of_same (fun e he => same e (by
        simp only [ReplayTable.leafRibbons,List.mem_cons,List.mem_append]
        rcases List.mem_append.mp he with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h)))) cw,?_,?_⟩
      · rw [same _ (by simp [ReplayTable.leafRibbons])]; exact inp
      · rw [same _ (by simp [ReplayTable.leafRibbons])]; exact pc
    · have hf₀ : f₀ ∈ fringe o := List.mem_of_getElem? hp
      have plt : p < (fringe o).length := (List.getElem?_eq_some_iff.mp hp).1
      obtain ⟨dec,flags,cw,inp,pc⟩ := W.leaves o oB f₀ hf₀
      have lt := (idxLt o ho).2 p plt
      have same : ∀ e ∈ ReplayTable.leafRibbons f₀, macroWord m' e = macroWord m e := fun e he =>
        low e (lIn e (by
          simp only [ReplayTable.leafRibbons,chordLeaf,List.mem_cons,List.mem_append] at he ⊢
          rcases he with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr (Or.inl ?_))
            rw [linkLegs_append_single]; exact List.mem_append_left _ h
          · refine Or.inr (Or.inr (Or.inr ?_))
            simp only [List.flatMap_append]; exact List.mem_append_left _ h))
          (below e (W.fringe_names oB e (List.mem_flatMap.mpr ⟨f₀,hf₀,he⟩)))
      have cw₀ : ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand f₀.shore) f₀.leg f₀.links :=
        chainWords_of_same (fun e he => same e (by
          simp only [ReplayTable.leafRibbons,List.mem_cons,List.mem_append]
          rcases List.mem_append.mp he with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h)))) cw
      refine ⟨dec,fun l hl => ?_,?_,?_,?_⟩
      · rcases List.mem_append.mp hl with hl | hl
        · exact flags l hl
        · rw [List.mem_singleton.mp hl]
      · refine ChainWords.snoc cw₀ _ _ _ _ ?_ ?_ ?_ ?_
        · rw [legsF o ho p f₀ hp]
          exact cw.1 _ (ReplayTable.linkEnd_mem _ _)
        · rw [yoWord _ lt,yInWord _ lt]
        · rw [yInWord _ lt,we₃]; exact oldW
        · rw [yInWord _ lt,we₃]; exact basedW
      · show ∀ a ∈ macroWord m' f₀.input, a.1 ∈ T.oldLetters
        rw [same _ (by simp [ReplayTable.leafRibbons])]
        exact inp
      · show PathChain T.letterPath 1 (macroWord m' f₀.input)
        rw [same _ (by simp [ReplayTable.leafRibbons])]
        exact pc
  · -- the host ribbons written by the corners
    obtain ⟨klt,oB,-,-⟩ := bigon_survivor col b step hk
    have hn := cornerIn k hk
    rw [step.name k klt] at hn ⊢
    rw [low _ hn (below _ (W.names_of_black T oB).2)]
    exact W.hostWord _ oB
  · -- the host ribbons written by the fringe leaves
    obtain ⟨-,oB,-,-⟩ := bigon_survivor col b step hk
    have hn := leafIn k hk f hf f.hostOut (by simp [ReplayTable.leafRibbons])
    change f ∈ chordFringe fringe D base w (S.getD k 0) at hf
    generalize S.getD k 0 = o at oB hf
    obtain ⟨f₀,hf₀,e⟩ : ∃ f₀ ∈ fringe o, f.hostOut = f₀.hostOut := by
      rcases chordFringe_mem fringe D base w o f hf with ⟨-,hf₀⟩ | ⟨-,p,f₀,hp,rfl⟩
      · exact ⟨f,hf₀,rfl⟩
      · exact ⟨f₀,List.mem_of_getElem? hp,rfl⟩
    rw [low _ hn (by rw [e]; exact below _ (W.slot_names T oB 1 (by omega) _ (hostOut_slot M fringe hf₀))),e]
    exact W.hostOutWord _ oB f₀ hf₀
  · -- the `Y` ribbons of the stems are not old ribbons of fringe leaves
    obtain ⟨-,oiB,-,-⟩ := bigon_survivor col b step hi
    obtain ⟨-,ojB,-,-⟩ := bigon_survivor col b step hj
    change y ∈ chainYs (chordStem M stem fringe σ D base w (S.getD i 0)) at hy
    change f ∈ chordFringe fringe D base w (S.getD j 0) at hf
    change y ∉ ReplayTable.leafOld f
    generalize S.getD i 0 = oi at oiB hy
    generalize S.getD j 0 = oj at ojB hf
    rw [chordStem_ys M stem fringe σ D base w oi (yFix oi oiB)] at hy
    intro hl
    rcases chordFringe_mem fringe D base w oj f hf with ⟨-,hf₀⟩ | ⟨ho,p,f₀,hp,rfl⟩
    · -- an old fringe leaf
      have hl' := leafLow oj ojB f hf₀ y hl
      rcases List.mem_append.mp hy with hy | hy
      · exact W.stemOld oi oiB oj ojB f hf₀ y hy hl
      · split_ifs at hy with hoi
        · rw [newLow _ y hy hl'] at hl
          exact W.stemOld _ qB oj ojB f hf₀ w (by rw [C.stemQ]; simp [chainYs]) hl
        · exact absurd hy List.not_mem_nil
    · -- a fringe leaf of the segment
      have hf₀ : f₀ ∈ fringe oj := List.mem_of_getElem? hp
      have plt : p < (fringe oj).length := (List.getElem?_eq_some_iff.mp hp).1
      rw [chordLeaf_old] at hl
      rcases List.mem_append.mp hl with hl | hl
      · have hl' := leafLow oj ojB f₀ hf₀ y hl
        rcases List.mem_append.mp hy with hy | hy
        · exact W.stemOld oi oiB oj ojB f₀ hf₀ y hy hl
        · split_ifs at hy with hoi
          · rw [newLow _ y hy hl'] at hl
            exact W.stemOld _ qB oj ojB f₀ hf₀ w (by rw [C.stemQ]; simp [chainYs]) hl
          · exact absurd hy List.not_mem_nil
      · rcases List.mem_append.mp hy with hy | hy
        · have := yLow oi oiB y hy
          have := newLow _ y hl this
          rcases chordYIn_cases base w (chordIdx fringe 0 D oj + 1 + p) with ⟨h0,-⟩ | ⟨-,ei⟩
          · omega
          · simp only [List.mem_cons,List.not_mem_nil,or_false,ei] at hl
            rcases hl with rfl | rfl
            · have := fresh3 (chordIdx fringe 0 D oj + 1 + p - 1); omega
            · have := fresh2 (chordIdx fringe 0 D oj + 1 + p); omega
        · split_ifs at hy with hoi
          · -- two new `Y` ribbons of different corners
            have key : chordIdx fringe 0 D oi ≠ chordIdx fringe 0 D oj + 1 + p := by
              by_cases e : oi = oj
              · subst e; omega
              · have := apart oi hoi oj ho e 0 (by omega) (1 + p) (by omega); omega
            exact newApart _ _ key y hy hl
          · exact absurd hy List.not_mem_nil
  · -- the `Y` ribbons of one stem are distinct
    obtain ⟨-,oB,-,qne⟩ := bigon_survivor col b step hk
    change (chainYs (chordStem M stem fringe σ D base w (S.getD k 0))).Nodup
    generalize S.getD k 0 = o at oB qne ⊢
    rw [chordStem_ys M stem fringe σ D base w o (yFix o oB)]
    have nd₀ := W.stemYs o oB
    split_ifs with ho
    · refine List.nodup_append.mpr ⟨nd₀,?_,fun a ha b hb e => ?_⟩
      · refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_singleton _⟩
        rw [List.mem_singleton] at h
        rcases chordYIn_cases base w (chordIdx fringe 0 D o) with ⟨-,ei⟩ | ⟨-,ei⟩ <;> rw [ei] at h
        · have := fresh2 (chordIdx fringe 0 D o); omega
        · have := (chordFresh_inj (by omega) (by omega) h).2; omega
      · subst e
        rw [newLow _ a hb (yLow o oB a ha)] at ha
        exact alone o oB qne ha
    · simpa [chainYs] using nd₀
  · -- stems at different vertices share no `Y` ribbon
    obtain ⟨ilt,oiB,-,qni⟩ := bigon_survivor col b step hi
    obtain ⟨jlt,ojB,-,qnj⟩ := bigon_survivor col b step hj
    have hv' : M.vertex (S.getD i 0) ≠ M.vertex (S.getD j 0) := fun e => hv (by
      have iff := bigon_cut_vertex col col' W.shored b step (step.getD_mem i ilt) (step.getD_mem j jlt)
      rw [step.idxOf_getD nd i ilt,step.idxOf_getD nd j jlt] at iff
      exact iff.mpr e)
    have ne : S.getD i 0 ≠ S.getD j 0 := fun e => hv' (by rw [e])
    change y ∈ chainYs (chordStem M stem fringe σ D base w (S.getD i 0)) at hy
    change y ∉ chainYs (chordStem M stem fringe σ D base w (S.getD j 0))
    generalize S.getD i 0 = oi at oiB qni hy hv' ne
    generalize S.getD j 0 = oj at ojB qnj hv' ne ⊢
    rw [chordStem_ys M stem fringe σ D base w oi (yFix oi oiB)] at hy
    rw [chordStem_ys M stem fringe σ D base w oj (yFix oj ojB)]
    intro hy'
    rcases List.mem_append.mp hy with hy | hy <;> rcases List.mem_append.mp hy' with hy' | hy'
    · exact W.stemsApart oi oiB oj ojB hv' y hy hy'
    · split_ifs at hy' with hoj
      · rw [newLow _ y hy' (yLow oi oiB y hy)] at hy
        exact alone oi oiB qni hy
      · exact absurd hy' List.not_mem_nil
    · split_ifs at hy with hoi
      · rw [newLow _ y hy (yLow oj ojB y hy')] at hy'
        exact alone oj ojB qnj hy'
      · exact absurd hy List.not_mem_nil
    · split_ifs at hy hy' with hoi hoj
      · have key : chordIdx fringe 0 D oi ≠ chordIdx fringe 0 D oj := by
          have := apart oi hoi oj hoj ne 0 (by omega) 0 (by omega); omega
        exact newApart _ _ key y hy hy'
      · exact absurd hy' List.not_mem_nil
      · exact absurd hy List.not_mem_nil
      · exact absurd hy List.not_mem_nil
  · -- the old ribbons of all fringe leaves are distinct
    change (M'.blackDarts.flatMap fun k => (chordFringe fringe D base w (S.getD k 0)).flatMap ReplayTable.leafOld).Nodup
    rw [← List.flatMap_map (f := fun k => S.getD k 0) (g := fun o => (chordFringe fringe D base w o).flatMap ReplayTable.leafOld),
      bigon_survivors col b step]
    obtain ⟨eachND,pairND⟩ := List.nodup_flatMap.mp W.leafOlds
    -- the old ribbons of the fringe leaves of a dart after the move
    have memG : ∀ o ∈ M.blackDarts, ∀ y ∈ (chordFringe fringe D base w o).flatMap ReplayTable.leafOld,
        (∃ f ∈ fringe o, y ∈ ReplayTable.leafOld f) ∨ (o ∈ D ∧ ∃ p < (fringe o).length,
          y ∈ [chordYIn base w (chordIdx fringe 0 D o + 1 + p),chordFresh base (chordIdx fringe 0 D o + 1 + p) 2]) := by
      intro o oB y hy
      obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      rcases chordFringe_mem fringe D base w o f hf with ⟨-,hf₀⟩ | ⟨ho,p,f₀,hp,rfl⟩
      · exact Or.inl ⟨f,hf₀,hy⟩
      · rw [chordLeaf_old] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl ⟨f₀,List.mem_of_getElem? hp,hy⟩
        · exact Or.inr ⟨ho,p,(List.getElem?_eq_some_iff.mp hp).1,hy⟩
    -- the new `Y` ribbons of the fringe leaves lie above the base
    have newHigh : ∀ j, 0 < j → ∀ y ∈ [chordYIn base w j,chordFresh base j 2], base ≤ y := by
      intro j hj y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases chordYIn_cases base w j with ⟨h0,-⟩ | ⟨-,ei⟩
      · omega
      · rw [ei] at hy
        rcases hy with rfl | rfl
        · exact fresh3 _
        · exact fresh2 _
    refine List.nodup_flatMap.mpr ⟨fun o ho => ?_,?_⟩
    · -- the fringe leaves of one dart
      have oB := (List.mem_filter.mp ho).1
      obtain ⟨ndE,prE⟩ := List.nodup_flatMap.mp (eachND o oB)
      show ((chordFringe fringe D base w o).flatMap ReplayTable.leafOld).Nodup
      unfold chordFringe
      split_ifs with hoD
      · rw [List.flatMap_map]
        refine List.nodup_flatMap.mpr ⟨fun p hp => ?_,?_⟩
        · have hf₀ := List.fst_mem_of_mem_zipIdx hp
          show (ReplayTable.leafOld (chordLeaf base w (chordIdx fringe 0 D o + 1 + p.2) p.1)).Nodup
          rw [chordLeaf_old]
          refine List.nodup_append.mpr ⟨ndE _ hf₀,?_,fun a ha b' hb e => ?_⟩
          · refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_singleton _⟩
            rw [List.mem_singleton] at h
            rcases chordYIn_cases base w (chordIdx fringe 0 D o + 1 + p.2) with ⟨h0,-⟩ | ⟨-,ei⟩
            · omega
            · rw [ei] at h
              have := (chordFresh_inj (by omega) (by omega) h).2; omega
          · subst e
            have := leafLow o oB _ hf₀ a ha
            have := newHigh _ (by omega) a hb
            omega
        · have pr₁ : (fringe o).zipIdx.Pairwise fun a b => (ReplayTable.leafOld a.1).Disjoint (ReplayTable.leafOld b.1) := by
            have h := List.pairwise_map.mp (show ((fringe o).zipIdx.map Prod.fst).Pairwise
              (Function.onFun List.Disjoint ReplayTable.leafOld) by rw [List.zipIdx_map_fst]; exact prE)
            exact h
          have pr₂ : (fringe o).zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
            have : ((fringe o).zipIdx.map Prod.snd).Nodup := by
              rw [List.zipIdx_map_snd]; exact List.nodup_range'
            exact List.pairwise_map.mp this
          refine (pr₁.and pr₂).imp_of_mem fun {a b} ha hb ⟨h₁,h₂⟩ => ?_
          show (ReplayTable.leafOld (chordLeaf base w (chordIdx fringe 0 D o + 1 + a.2) a.1)).Disjoint
            (ReplayTable.leafOld (chordLeaf base w (chordIdx fringe 0 D o + 1 + b.2) b.1))
          rw [chordLeaf_old,chordLeaf_old]
          intro y hya hyb
          rcases List.mem_append.mp hya with ya | ya <;> rcases List.mem_append.mp hyb with yb | yb
          · exact h₁ ya yb
          · have := leafLow o oB _ (List.fst_mem_of_mem_zipIdx ha) y ya
            have := newHigh _ (by omega) y yb
            omega
          · have := leafLow o oB _ (List.fst_mem_of_mem_zipIdx hb) y yb
            have := newHigh _ (by omega) y ya
            omega
          · exact newApart _ _ (by omega) y ya yb
      · exact eachND o oB
    · -- the fringe leaves of different darts
      have bkSub := List.filter_sublist (p := fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])) (l := M.blackDarts)
      have prOld := pairND.sublist bkSub
      have prNe := M.blackDarts_nodup.sublist bkSub
      refine (prOld.and prNe).imp_of_mem fun {a b} ha hb ⟨h₁,h₂⟩ => ?_
      have aB := (List.mem_filter.mp ha).1
      have bB := (List.mem_filter.mp hb).1
      show ((chordFringe fringe D base w a).flatMap ReplayTable.leafOld).Disjoint ((chordFringe fringe D base w b).flatMap ReplayTable.leafOld)
      intro y hya hyb
      rcases memG a aB y hya with ⟨fa,hfa,ya⟩ | ⟨haD,pa,pla,ya⟩ <;>
        rcases memG b bB y hyb with ⟨fb,hfb,yb⟩ | ⟨hbD,pb,plb,yb⟩
      · exact h₁ (List.mem_flatMap.mpr ⟨fa,hfa,ya⟩) (List.mem_flatMap.mpr ⟨fb,hfb,yb⟩)
      · have := leafLow a aB fa hfa y ya
        have := newHigh _ (by omega) y yb
        omega
      · have := leafLow b bB fb hfb y yb
        have := newHigh _ (by omega) y ya
        omega
      · have key : chordIdx fringe 0 D a + (1 + pa) ≠ chordIdx fringe 0 D b + (1 + pb) :=
          apart a haD b hbD h₂ (1 + pa) (by omega) (1 + pb) (by omega)
        exact newApart _ _ (by omega) y ya yb

end Chord

end SymPlGH.Record.Direct
