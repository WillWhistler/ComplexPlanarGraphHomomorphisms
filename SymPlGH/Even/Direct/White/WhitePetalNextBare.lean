module

public import SymPlGH.Even.Direct.White.WhitePetalNextWritten

/-!
# The state after the move of a bare white leaf petal writes the live map after the cut

See Section 14. When the petal is bare (no fringe leaf at `P_i` or at the
corner of the leaf, bare stems at `P_i` and `P_j`), the strand of the loop crosses no ribbon: the loop passage fuses the
two hub occurrences into one corner and the hub COPY node loses the leg of `P_i` (`P_j P_x = [j = x] P_x`); the interior
of the petal is untouched. The swept front then writes the live map after the cut (`tag4WriteBare_written`): the corner
`P_j` keeps its leg on the hub COPY node and reads the host ribbon read by `P_i`, every other survivor keeps its
material, and the old nodes are the old nodes renamed by the contraction of the stem of the leaf.

* `ReplayTable.tag4WriteBare_layout`, `ReplayTable.tag4WriteBare_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The nodes after the move of a bare white petal** (Lemma 14.11): the corners of the live map after the cut (the
corner `P_j` reading the host ribbon read by `P_i`), the COPY nodes (the hub COPY node without the leg of `P_i`), the
physical material and the old nodes renamed by the contraction of the stem of the leaf. -/
theorem tag4WriteBare_layout (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (bare : fringe (M.pair d) = [] ∧ fringe (M.rot d) = [] ∧ stem (M.pair d) = [] ∧ stem (M.face (M.rot d)) = [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2.Perm
      (M'.corners T.L (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) ++
        M'.copies T.L (legs4 M legs root stem d base) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
        T.physical4 M M' hostIn legs root stem fringe d base [] ++
        old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
          (stem (M.rot d)))))) := by
  obtain ⟨fa,fdv,sa,sbare⟩ := bare
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨-,-,sB,-,-,-,-,-⟩ := petal_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes
    W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  have ndOb : (Ob₁ ++ [root (M.pair d)]).Nodup := by rw [← order]; exact (List.nodup_append.mp sB).1
  have rxOb : root (M.pair d) ∉ Ob₁ := fun h => (List.nodup_append.mp ndOb).2.2 _ h _ List.mem_cons_self rfl
  have leaves0 : tag4Leaves M hostIn stem fringe d = [] := by simp [tag4Leaves,fa,fdv]
  have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,nodesC⟩ := C.spec mates
  have hbare : PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) :=
    ⟨leaves0,sa,sbare⟩
  unfold petalLoopNodes at nodesC
  rw [ite_eq_left_iff.mpr fun h => absurd hbare h] at nodesC
  have others : ∀ Ob : List ℕ, Ob = Ob₁ ++ [root (M.pair d)] →
      Ob.take (Ob.idxOf (root (M.pair d))) ++ Ob.drop (Ob.idxOf (root (M.pair d)) + 1) = Ob₁ := by
    intro Ob hOb
    rw [hOb,List.idxOf_append_of_notMem rxOb]
    simp
  rw [others _ order] at nodesC
  have rb : root (M.face (M.rot d)) = legName (M.name (M.face (M.rot d))) := by
    have := W.ends _ bB; rw [sbare] at this; exact this
  have nodesC' : (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2.Perm
      ((T.petalRestPhys M hostIn legs root stem fringe d ++ old.map (renameNode (mergeRename (stemPairs
        (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))) ++
        [copyNode T.L (legName (M.name (M.face (M.rot d))) :: Ob₁),
          cornerNode (T.L.corner (M.shore (M.pair d))) (legName (M.name (M.face (M.rot d)))) (hostIn (M.pair d))
            (hostName (M.name (M.face (M.rot d))))]) := by
    refine nodesC.trans (List.Perm.of_eq ?_)
    rw [T.petalRest_eq,List.map_append,T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w,rb]
  refine nodesC'.trans ?_
  have cor := T.corners4_perm M M' col W.shored hostIn d w hub step (tag4LoopIn M hostIn stem fringe d)
  have cop := T.copies4_perm M M' col col' W.shored legs root stem d base w hub step
  have phy := T.physical4_perm M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order step []
  have inA : tag4LoopIn M hostIn stem fringe d = hostIn (M.pair d) := by
    unfold tag4LoopIn passIn; simp [leaves0]
  have oth : tag4OtherLegs M legs root stem d base = Ob₁ := by
    unfold tag4OtherLegs clearOthers
    rw [ite_eq_left_iff.mpr fun h => absurd sbare h,order,List.dropLast_concat]
  rw [sb,inA] at cor
  rw [oth] at cop
  rw [List.append_nil,T.shifted4_nodes,ite_eq_left_iff.mpr fun h => absurd leaves0 h,
    ite_eq_left_iff.mpr fun h => absurd sbare h] at phy
  unfold petalRestPhys
  rw [inA]
  rw [List.perm_iff_count]; intro v
  have c₂ := cor.count_eq v
  have c₃ := cop.count_eq v
  have c₄ := phy.count_eq v
  simp only [List.count_append,List.count_cons,List.count_nil,List.map_nil] at c₂ c₃ c₄ ⊢
  omega

/-- **The state after the move of a bare white petal writes the live map after the cut** (for
Lemma 14.13): the swept front is the written data of the live map after the cut, the corner `P_j`
reading the host ribbon
read by `P_i`. -/
theorem tag4WriteBare_written (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (bare : fringe (M.pair d) = [] ∧ fringe (M.rot d) = [] ∧ stem (M.pair d) = [] ∧ stem (M.face (M.rot d)) = [])
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
      (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) (legs4 M legs root stem d base)
      (T.physical4 M M' hostIn legs root stem fringe d base [])
      (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))))
      (root4 M legs root stem d base) (stem4 M legs root stem d base) (fringe4 M hostIn stem fringe d base []) := by
  obtain ⟨-,wfF,-⟩ := T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have bNames := W.names_of_black T bB
  have keep := T.tag4WriteSwept_keep R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
  have lay := T.tag4WriteBare_layout R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order bare col' step
  -- the fused corner of `P_j` is a node of the swept front
  obtain ⟨fa,fdv,sa,sbare⟩ := bare
  have leaves0 : tag4Leaves M hostIn stem fringe d = [] := by simp [tag4Leaves,fa,fdv]
  have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,nodesC⟩ := C.spec mates
  have hbare : PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) :=
    ⟨leaves0,sa,sbare⟩
  unfold petalLoopNodes at nodesC
  rw [ite_eq_left_iff.mpr fun h => absurd hbare h] at nodesC
  have cornerB : cornerNode (T.L.corner (M.shore (M.pair d))) (root (M.face (M.rot d))) (hostIn (M.pair d))
      (hostName (M.name (M.face (M.rot d)))) ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2 :=
    nodesC.symm.subset (List.mem_append_right _ (by simp))
  have rb : root (M.face (M.rot d)) = legName (M.name (M.face (M.rot d))) := by
    have := W.ends _ bB; rw [sbare] at this; exact this
  have portsB : ∀ e ∈ [legName (M.name (M.face (M.rot d))),hostName (M.name (M.face (M.rot d)))],
      e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · rw [← rb]
      simpa [Macro.ribbonNames] using wfF.ports _ cornerB (root (M.face (M.rot d)),false) (by simp [cornerNode])
    · simpa [Macro.ribbonNames] using wfF.ports _ cornerB (hostName (M.name (M.face (M.rot d))),false)
        (by simp [cornerNode])
  have hb₂ : macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
      (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)] := by
    rw [keep _ (portsB _ (by simp)) bNames.1]
    have cw := W.chains _ bB
    rw [sbare] at cw
    have := cw.1 _ (List.mem_singleton_self _)
    rw [sb,rb] at this
    exact this
  have hbo : macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
      (hostName (M.name (M.face (M.rot d)))) = [(T.L.host,false)] := by
    rw [keep _ (portsB _ (by simp)) bNames.2]
    exact W.hostWord _ bB
  obtain ⟨sO,sY,sA,sL⟩ := T.tag4_separate R Pone M M' m hostIn legs physical old root stem fringe W d w hub base hbase
    Ob₁ order col' step [] (fun f hf => absurd hf List.not_mem_nil) List.nodup_nil
  exact { wf := wfF
          coloured := col'
          shored := sh'
          nodes := lay
          phys := List.Perm.refl _
          ends := T.ends4 M M' m hostIn legs physical old root stem fringe W d base w step
          copyLegs := T.copy_legs4 M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order col' step
          copy_rot := copyRot4 W.coloured col' W.shored w hub step stem base W.copy_rot
            (fun i hi j hj e => W.root_inj hi hj e)
          paths := T.paths4 R Pone M M' m hostIn legs physical old root stem fringe W d base w hub hbase step []
            (tag4LoopIn M hostIn stem fringe d) rfl
          chains := T.chains4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
            order step _ (fun _ _ => rfl) hb₂
          leaves := T.leaves4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
            order step _ (fun _ _ => rfl) [] (fun f hf => absurd hf List.not_mem_nil)
          hostWord := T.host_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
            step _ (fun _ _ => rfl) hbo
          hostOutWord := T.host_out_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
            hbase Ob₁ order step _ (fun _ _ => rfl) [] (fun f hf => absurd hf List.not_mem_nil)
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL }

end ReplayTable

end SymPlGH.Record.Direct
