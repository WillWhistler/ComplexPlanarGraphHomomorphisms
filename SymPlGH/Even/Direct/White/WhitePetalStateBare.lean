module

public import SymPlGH.Even.Direct.White.WhitePetalStateClear
public import SymPlGH.Even.Direct.White.WhitePetalNextBare

/-!
# The swept front of a white petal, and the bare petal

Lemmas 14.11 and 14.23. The swept front of the move of a
white petal on a written state is a step on old nodes (`tag4WriteSwept_oldSteps`), keeps the ribbons of old letters
based (`tag4WriteSwept_oldBased`) with a port of each flag (`tag4WriteSwept_opposite`), and the old nodes renamed by the
contraction of the stem of the leaf keep the words at their ports (`tag4WriteSwept_portWords`). At a bare petal the
swept front is the drawing after the move (`tag4Bare_facts`): it has the value of the state, is typed, plane and
written by the data after the move, and its old nodes, the old nodes of the state renamed, are nodes the gather writes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Swept

variable (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
  (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
  (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
  (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (base : ℕ)
  (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base)

include R Pone W w hub mates hbase

/-- **The swept front of the move of a petal is a step on old nodes on a written state** (for Lemma 14.13). -/
theorem tag4WriteSwept_oldSteps :
    T.OldSteps m.1 m.1.length (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d)))) m (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,HC⟩ := HF.connect
  set m₀ := m.extendWords [.empty] with hm₀
  set b := M.face (M.rot d) with hb
  set m₁ := T.permCopy m₀ (legs (M.vertex b)) (root b :: (rotateAt (root b) (legs (M.vertex b))).tail) with hm₁
  set ρ := mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))) with hρ
  set m₂ := m₁.mergeRegion (T.stemRegion (!M.shore (M.pair d)) (root (M.rot d)) (hostIn (M.rot d))
    (hostName (M.name (M.rot d))) (stem (M.rot d))) (linkLegs (root (M.rot d)) (stem (M.rot d))) (stemPairs
    (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))) with hm₂
  have s₀ : T.OldSteps m.1 m.1.length (fun x => x) m m₀ := T.oldSteps_extendWords m.1 m.1.length m
  have s₁ : T.OldSteps m.1 m.1.length (fun x => x) m₀ m₁ := T.oldSteps_permCopy m.1 m.1.length m₀ _ _
  have s₂ : T.OldSteps m.1 m.1.length ρ m₁ m₂ :=
    T.oldSteps_mergeRegion m.1 m.1.length m₁ _ _ _ fun v hv => by
      simp only [stemRegion,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | hv | rfl
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv
      · exact T.physNode_corner _ _ _ _
  have pre₂ : ∃ more, m₂.1 = m.1 ++ more := ((s₀.trans T s₁).trans T s₂).pre T ⟨[],by simp⟩
  have pos₂ : 0 < m₂.1.length := by
    obtain ⟨more,hm⟩ := (s₁.trans T s₂).ext
    rw [hm]; simp [hm₀,Macro.extendWords]
  have s₃ := HC.oldSteps mates m.1 pre₂ pos₂
  exact ((s₀.trans T s₁).trans T s₂).trans T s₃

/-- **The swept front of the move of a petal keeps the based words of the old ribbons on a written
state** (Lemmas 14.20, 14.11 and 14.23). -/
theorem tag4WriteSwept_oldBased (based : T.OldBased m) :
    T.OldBased (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,HC⟩ := HF.connect
  have b₀ : T.OldBased (m.extendWords [.empty]) := based.extendWords (NamesOK.of_wellFormed W.wf) _
  exact HC.oldBased mates ((b₀.permCopy _ _).mergeRegion _ _ _)

/-- **The swept front of the move of a petal keeps the two ends of the old ribbons on a written
state** (for Lemma 14.13). -/
theorem tag4WriteSwept_opposite (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,wf₁,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,HC⟩ := HF.connect
  set b := M.face (M.rot d) with hb
  have rbIn : root b ∈ legs (M.vertex b) := by
    have p := W.copyLegs (M.vertex b) (col.vertex_mem_reps _ blt)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨bB,by simp⟩))
  have cIn : copyNode T.L (legs (M.vertex b)) ∈ m.2.2 :=
    W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (col.vertex_mem_reps _ blt))))))
  have o₀ := opp.extendWords (NamesOK.of_wellFormed W.wf) [.empty]
  have o₁ := T.oldOpposite_permCopy (m.extendWords [.empty]) o₀ (legs (M.vertex b))
    (root b :: (rotateAt (root b) (legs (M.vertex b))).tail) (List.singleton_sublist.mpr cIn).subperm
    fun x hx => (perm_cons_rotateAt_tail rbIn).subset hx
  have o₂ := mergeStem_opposite T _ HF.wf _ _ _ _ _ _ HF.hn HF.ndv HF.cwv HF.wav o₁
  exact HC.opposite mates o₂

/-- **The port words of the old nodes after the swept front** (Lemma 14.11): a node of the drawing whose ports read old
letters, renamed by the contraction of the stem of the leaf, has the same words at its ports in the swept drawing. -/
theorem tag4WriteSwept_portWords (u : MacroVertex) (hu : u ∈ m.2.2)
    (oldPorts : ∀ p ∈ u.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (hv : renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))) u ∈
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2) :
    (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))) u).2.flatMap
        (portWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))) =
      u.2.flatMap (portWord (macroWord m)) := by
  have col := W.coloured
  obtain ⟨-,dvlt,-,-,dvb,-,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have dvB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  have wfF :=
      (T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase).2.1
  set pairs := stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)) with hpairs
  set mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m with hmF
  have pairsSame : ∀ q ∈ pairs, macroWord m q.1 = macroWord m q.2 := by
    intro q hq
    simp only [hpairs,stemPairs,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' _ dvB).trans (W.hostWord _ dvB).symm
    · exact ((W.chains _ dvB).2 l hl).1.symm
  refine portWords_rename _ m mF u fun p hp => ?_
  have pIn := wfF.ports _ hv (mergeRename pairs p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have wx : macroWord m (mergeRename pairs p.1) = macroWord m p.1 := macroWord_mergeRename _ _ pairsSame p.1
  have xIn : mergeRename pairs p.1 ∈ m.2.1.map Prod.fst := by
    rcases mergeRename_mem pairs p.1 with h | ⟨q,hq,e2,e1⟩
    · rw [h]; exact W.wf.ports u hu p hp
    · rw [e1]
      simp only [hpairs,stemPairs,List.mem_cons,List.mem_map] at hq
      rcases hq with rfl | ⟨l,hl,rfl⟩
      · exfalso
        have hw : macroWord m p.1 = [(T.L.host,false)] := by rw [← e2]; exact W.hostWord _ dvB
        exact T.host_not_old (oldPorts p hp (T.L.host,false) (by rw [hw]; exact List.mem_singleton_self _))
      · exact W.stemNames dvB l.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
  generalize mergeRename pairs p.1 = x at pIn wx xIn ⊢
  have xF : x ∈ mF.2.1.map Prod.fst := by simpa [Macro.ribbonNames] using pIn
  rw [T.tag4WriteSwept_keep R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase x xF xIn,wx]

end Swept

/-- **The bare petal on a written state** (Lemma 14.11 with both stems bare and no fringe leaf at
`P_i` or at the corner of
the leaf, Section 14): the swept front has the value of the state, is typed, plane, written by the data after the move,
extends the program of the state by words of old and physical letters, keeps the ribbons of old letters based with a
port of each flag, and the old nodes of the state renamed are nodes the gather writes. -/
theorem tag4Bare_facts (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (base : ℕ)
    (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (bare : Tag4Bare M stem fringe d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag4WriteSwept M hostIn legs root stem fringe d base m) ∧
      TypedStep T R m (T.tag4WriteSwept M hostIn legs root stem fringe d base m) ∧
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).toMap.IsPlanar ∧
      WrittenData T M' (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
        (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) (legs4 M legs root stem d base)
        (T.physical4 M M' hostIn legs root stem fringe d base [])
        (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
          (stem (M.rot d))))))
        (root4 M legs root stem d base) (stem4 M legs root stem d base) (fringe4 M hostIn stem fringe d base []) ∧
      (∃ more : WordProgram, (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1 = m.1 ++ more ∧
        ∀ n ∈ more, NodeLetters m.1 T.LetterOK n) ∧
      T.OldBased (T.tag4WriteSwept M hostIn legs root stem fringe d base m) ∧
      OldOpposite T.oldLetters (T.tag4WriteSwept M hostIn legs root stem fringe d base m) ∧
      ∀ v ∈ old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
          (stem (M.rot d))))),
        T.GatherNode (T.tag4WriteSwept M hostIn legs root stem fringe d base m) v := by
  obtain ⟨val,-,typ⟩ := T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase
  have W' := T.tag4WriteBare_written R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order bare col' sh' step
  obtain ⟨-,more,hm,ok⟩ := T.tag4WriteSwept_oldSteps R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase
  refine ⟨val,typ,T.tag4WriteSwept_isPlanar R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order planar,W',⟨more,hm,ok⟩,T.tag4WriteSwept_oldBased R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase based,T.tag4WriteSwept_opposite R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase opp,fun v hv => ?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have um : u ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hu)
  have vF := W'.nodes.symm.subset (List.mem_append_right _ hv)
  exact (gOld u hu).keepRename _ ⟨more,hm⟩ (W.wf.recipes u um)
    (T.tag4WriteSwept_portWords R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase u um
      (gOld u hu).2.2.2 vF)

end ReplayTable

end SymPlGH.Record.Direct
