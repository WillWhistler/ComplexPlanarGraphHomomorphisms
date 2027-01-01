module

public import SymPlGH.Even.Direct.White.WhitePetalStateFoldFacts

/-!
# The clear of a white petal on a written state

Lemma 14.11. `tag4Clear_facts`:
on a written state with a white petal whose fused interior has no vacuum on the bank of the shore of the hub, the loop
leaves around the transparent interior; the drawing after the move has the value of the state, is typed and plane, is
written by the data after the move, extends the program of the state by words of old and physical letters, keeps every
ribbon of old letters based at the source one with a port of each flag, and its old nodes (the old nodes and junctions
outside the interior, and the interior reading the outer ribbon `vo` of the loop strip in place of `u`) are nodes the
gather writes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The clear of a white petal on a written state** (for Lemma 14.13). -/
theorem tag4Clear_facts [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = none) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag4WriteClear M hostIn legs root stem fringe d base
        (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m) ∧
      TypedStep T R m (T.tag4WriteClear M hostIn legs root stem fringe d base
        (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m) ∧
      (T.tag4WriteClear M hostIn legs root stem fringe d base (T.tag4IO M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) m).toMap.IsPlanar ∧
      WrittenData T M' (T.tag4WriteClear M hostIn legs root stem fringe d base
          (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m)
        (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) (legs4 M legs root stem d base)
        (T.physical4 M M' hostIn legs root stem fringe d base [])
        (T.tag4OldOut M hostIn legs root stem fringe old d base m ++
          (T.tag4Interior M hostIn legs root stem fringe d base m).map
            (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))))
        (root4 M legs root stem d base) (stem4 M legs root stem d base) (fringe4 M hostIn stem fringe d base []) ∧
      (∃ more : WordProgram, (T.tag4WriteClear M hostIn legs root stem fringe d base
          (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m)
          m).1 = m.1 ++ more ∧ ∀ n ∈ more, NodeLetters m.1 T.LetterOK n) ∧
      T.OldBased (T.tag4WriteClear M hostIn legs root stem fringe d base
        (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m) ∧
      OldOpposite T.oldLetters (T.tag4WriteClear M hostIn legs root stem fringe d base
        (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m) ∧
      ∀ v ∈ T.tag4OldOut M hostIn legs root stem fringe old d base m ++
          (T.tag4Interior M hostIn legs root stem fringe d base m).map
            (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))),
        T.GatherNode (T.tag4WriteClear M hostIn legs root stem fringe d base
          (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m)
          v := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (gOld v hv).1
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = none := hω
  have C := X.petalGather_clear R FR H hω'
  obtain ⟨-,w₁L,wlaL,w₂L,waL,wbL,wuL,wvoL,oldY⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  rw [wuL] at C
  obtain ⟨val,-,typC,planC,nodesC,namesC,wordsC⟩ := T.tag4WriteClear_spec R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb (T.tag4IO M hostIn legs root stem fringe d base m)
    (T.tag4Interior M hostIn legs root stem fringe d base m)
    (cornerNode (T.L.corner (M.shore (M.pair d))) (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))))
      (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d)))) ::
      T.tag4Outer M hostIn legs root stem fringe old d base m) C
  have oldNP' := oldNP
  have W' := T.tag4WriteClear_written R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb (T.tag4IO M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m)
    _ C (T.tag4OldOut M hostIn legs root stem fringe old d base m)
    (T.tag4Interior_split R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
      nb step oldNP') col' sh' step
  obtain ⟨⟨J,eJ,hJ⟩,moreL,hmL1,okL⟩ := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  have oppL := T.tag4WriteLoop_opposite R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb opp
  have basedL := T.tag4WriteLoop_oldBased R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb based
  have otherL := T.tag4OtherLegs_notOld R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb col' step
  have gL := T.tag4Loop_gatherNodes R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb oldNP gOld
  obtain ⟨-,wfL,-,nodesL,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  have progC :
      (T.tag4WriteClear M hostIn legs root stem fringe d base (T.tag4IO M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) m).1 =
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1 := rfl
  have nS : ∀ (e : ℕ) (t : Bool) (mm : Macro), macroWord mm e = [(T.L.strand t,false)] →
      ¬∀ a ∈ macroWord mm e, a.1 ∈ T.oldLetters := fun e t mm h hh =>
    T.strand_notOld t (hh _ (by rw [h]; exact List.mem_singleton_self _))
  have nH : ∀ (e : ℕ) (mm : Macro), macroWord mm e = [(T.L.host,false)] →
      ¬∀ a ∈ macroWord mm e, a.1 ∈ T.oldLetters :=
    fun e mm h hh => T.host_not_old (hh _ (by rw [h]; exact List.mem_singleton_self _))
  have uVo : sweepName base 4 1 ≠ sweepName base 4 0 := fun h => by
    have := (sweepName_injective base h).2; omega
  have intPort : ∀ q ∈ (T.tag4Interior M hostIn legs root stem fringe d base m).flatMap Prod.snd,
      q.1 ∈ T.tag4IO M hostIn legs root stem fringe d base m ∨ q.1 = sweepName base 4 1 := by
    intro q hq
    rcases List.mem_append.mp (H.ports.subset hq) with h | h
    · exact Or.inl (mem_bothEnds.mp h)
    · rw [List.mem_singleton.mp h]; exact Or.inr rfl
  have hubPort : ∀ q ∈ (T.petalHub (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base)).flatMap Prod.snd,
      q.1 = linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) ∨
      q.1 = tag4LoopLeg M legs root stem d base ∨ q.1 = sweepName base 4 1 ∨ q.1 = sweepName base 4 0 ∨
      ¬∀ a ∈ macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) q.1, a.1 ∈ T.oldLetters := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    have h1 : q.1 ∈ portList (T.petalHub (M.shore (M.pair d))
        (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
        (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
        (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
        (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base)) :=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (f := Prod.fst) hqv⟩
    simp only [portList,petalHub,copyNode,cornerNode,stripNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil,List.map_append,List.map_map,Function.comp_def,List.map_id',List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at h1
    rcases h1 with (h | h | h) | (h | h | h) | (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nS _ _ _ w₂L))))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (otherL _ h))))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nS _ _ _ w₂L))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nH _ _ waL))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nH _ _ wbL))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have zIn : ∀ q ∈ (cornerNode (T.L.corner (M.shore (M.pair d))) (linkEnd (root (M.face (M.rot d)))
      (stem (M.face (M.rot d)))) (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d)))) ::
      T.tag4Outer M hostIn legs root stem fringe old d base m).flatMap Prod.snd,
      q ∈ (T.tag4WriteClear M hostIn legs root stem fringe d base (T.tag4IO M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) m).2.2.flatMap Prod.snd := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact List.mem_flatMap.mpr ⟨v,nodesC.symm.subset (List.mem_append_left _ hv),hqv⟩
  have intIn : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m,
      renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0)) v ∈
        (T.tag4WriteClear M hostIn legs root stem fringe d base (T.tag4IO M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) m).2.2 :=
    fun v hv => nodesC.symm.subset (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
  have unbZ : unbundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
      (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 0)
      (chainPartner (tag4LoopLinks M hostIn legs root stem fringe d base))
      (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)) ∈
      T.tag4Outer M hostIn legs root stem fringe old d base m := by
    have hin := nodesL.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
    rcases List.mem_append.mp (H.before.subset hin) with h | h
    · rcases List.mem_append.mp h with h | h
      · simp [petalHub,unbundleNode,copyNode,cornerNode,stripNode] at h
      · exfalso
        have hq : (sweepName base 4 0,true) ∈ (T.tag4Interior M hostIn legs root stem fringe d base m).flatMap
            Prod.snd := List.mem_flatMap.mpr ⟨_,h,by simp [unbundleNode]⟩
        rcases intPort _ hq with h | h
        · exact (H.clear_io_apart _ h) (by simp)
        · exact uVo h.symm
    · exact h
  have uPort : (sweepName base 4 1,false) ∈ (T.tag4Interior M hostIn legs root stem fringe d base m).flatMap
      Prod.snd := H.ports.symm.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have notList : ∀ e, e ∈ T.tag4IO M hostIn legs root stem fringe d base m ∨ e = sweepName base 4 0 →
      e ∉ [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
        tag4LoopLeg M legs root stem d base,sweepName base 4 1] := by
    intro e he hm
    have D := H.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at D
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases he with he | rfl
    · have ha := H.clear_io_apart _ he
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
      rcases hm with h | h | h
      · exact ha.1 h
      · exact ha.2.1 h
      · exact ha.2.2.1 h
    · rcases hm with h | h | h
      · exact D.1.2.2.1 h.symm
      · exact D.2.1.2.1 h.symm
      · exact uVo h.symm
  refine ⟨val,typC,planC (T.tag4WriteLoop_isPlanar R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb planar),W',⟨moreL,by rw [progC,hmL1],okL⟩,?_,?_,?_⟩
  · -- the ribbons of old letters stay based
    intro e he hold
    obtain ⟨h₁,h₂⟩ := (namesC e).mp he
    rw [wordsC e h₂] at hold ⊢
    exact basedL e h₁ hold
  · -- the ribbons of old letters keep a port of each flag
    intro e he hold
    obtain ⟨h₁,h₂⟩ := (namesC e).mp he
    rw [wordsC e h₂] at hold
    by_cases hevo : e = sweepName base 4 0
    · subst hevo
      obtain ⟨q,hq,hqv⟩ := List.mem_flatMap.mp uPort
      refine ⟨List.mem_flatMap.mpr ⟨_,intIn q hq,List.mem_map.mpr ⟨_,hqv,by simp [loopRename]⟩⟩,
        zIn _ (List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ unbZ,by simp [unbundleNode]⟩)⟩
    obtain ⟨hf,ht⟩ := oppL e h₁ hold
    have lift : ∀ fl : Bool, (e,fl) ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2.flatMap
        Prod.snd → (e,fl) ∈ (T.tag4WriteClear M hostIn legs root stem fringe d base
          (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m)
          m).2.2.flatMap Prod.snd := by
      intro fl hq
      have hq' := (H.before.flatMap_right Prod.snd).subset hq
      simp only [List.flatMap_append,List.mem_append] at hq'
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h₂
      rcases hq' with (hq' | hq') | hq'
      · exfalso
        rcases hubPort _ hq' with h | h | h | h | h
        · exact h₂.1 h
        · exact h₂.2.1 h
        · exact h₂.2.2 h
        · exact hevo h
        · exact h hold
      · obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq'
        refine List.mem_flatMap.mpr ⟨_,intIn v hv,List.mem_map.mpr ⟨_,hqv,?_⟩⟩
        simp only [loopRename,Prod.mk.injEq,and_true]
        exact ite_eq_right h₂.2.2
      · exact zIn _ (List.mem_flatMap.mpr (by
          obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq'
          exact ⟨v,List.mem_cons_of_mem _ hv,hqv⟩))
    exact ⟨lift false hf,lift true ht⟩
  · -- the old nodes are nodes the gather writes
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨hv₁,hv₂⟩ := List.mem_filter.mp hv
      have pmL := T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
        Ob₁ order nb step oldNP
      have vN := pmL.symm.subset hv₁
      have vL := (List.mem_filter.mp vN).1
      refine (gL v vN).keep ⟨[],by rw [progC,List.append_nil]⟩ (wfL.recipes v vL) fun p hp => ?_
      refine wordsC p.1 fun hm => ?_
      -- a port of an old node outside the interior is no ribbon of the loop
      have vOut : v ∈ T.tag4LoopOuter M hostIn legs root stem fringe old d base m := by
        have outer := T.tag4LoopOuter_perm M hostIn legs root stem fringe old d base m
        rw [T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w] at outer
        exact outer.symm.subset (List.mem_append_right _ hv₁)
      have vZ : v ∈ T.tag4Outer M hostIn legs root stem fringe old d base m := by
        refine List.mem_filter.mpr ⟨vOut,?_⟩
        revert hv₂
        generalize decide (∃ q ∈ v.2,
          NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1)
          ∨ NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1
            (sweepName base 4 1)) = bb
        cases bb <;> simp
      have hZ : p.1 ∈ portList (T.tag4Outer M hostIn legs root stem fringe old d base m) :=
        List.mem_flatMap.mpr ⟨v,vZ,List.mem_map_of_mem (f := Prod.fst) hp⟩
      have nm := (H.restNames _ hZ).1
      have two := wfL.twice p.1 nm
      have total := (H.before.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq p.1
      rw [two] at total
      simp only [List.flatMap_append,List.count_append] at total
      have cZ : 0 < (portList (T.tag4Outer M hostIn legs root stem fringe old d base m)).count p.1 :=
        List.count_pos_iff.mpr hZ
      have uO : 0 < ((T.tag4Interior M hostIn legs root stem fringe d base m).flatMap
          fun v : MacroVertex => v.2.map Prod.fst).count (sweepName base 4 1) := by
        refine List.count_pos_iff.mpr ?_
        obtain ⟨v',hv',hq⟩ := List.mem_flatMap.mp uPort
        exact List.mem_flatMap.mpr ⟨v',hv',List.mem_map_of_mem (f := Prod.fst) hq⟩
      simp only [portList] at cZ
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with h | h | h <;> rw [h] at total cZ <;>
        simp [petalHub,copyNode,cornerNode,stripNode,List.count_cons,List.count_append] at total <;> omega
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
      have vN := (mem_bigonInterior.mp hv₀).1
      have vL := (List.mem_filter.mp vN).1
      refine (gL v₀ vN).keepRename _ ⟨[],by rw [progC,List.append_nil]⟩ (wfL.recipes v₀ vL) ?_
      simp only [renameNode,List.flatMap_map]
      refine List.flatMap_congr fun q hq => ?_
      have hq' : q ∈ (T.tag4Interior M hostIn legs root stem fringe d base m).flatMap Prod.snd :=
        List.mem_flatMap.mpr ⟨v₀,hv₀,hq⟩
      have key : macroWord (T.tag4WriteClear M hostIn legs root stem fringe d base
          (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m)
          (loopRename (sweepName base 4 1) (sweepName base 4 0) q.1) =
          macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) q.1 := by
        rcases intPort q hq' with h | h
        · rw [show loopRename (sweepName base 4 1) (sweepName base 4 0) q.1 = q.1 from ite_eq_right (fun e =>
            notList _ (Or.inl h) (by rw [e]; simp))]
          exact wordsC q.1 (notList _ (Or.inl h))
        · rw [show loopRename (sweepName base 4 1) (sweepName base 4 0) q.1 = sweepName base 4 0 from ite_eq_left h,
            wordsC _ (notList _ (Or.inr rfl)),wvoL,h,wuL]
      simp only [Function.comp_apply,portWord,key]

end ReplayTable

end SymPlGH.Record.Direct
