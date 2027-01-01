module

public import SymPlGH.Even.Direct.White.WhitePetalNextPaths

/-!
# The words of the material after the move of a white leaf petal

See Section 14. The material after the move away from the region of the
fold (the material away from the move, the shifted passed leaves and the strips moved by the clearing) is material of
the swept front (`tag4RestPhys_mem`, `tag4LoopPhys_mem`), and the bundling of the chain of the loop keeps its words
(`tag4Loop_wordsR`). The material away from the move keeps the words of the state (`tag4Rest_words`).

* `ReplayTable.tag4RestPhys_mem`, `ReplayTable.tag4LoopPhys_mem`, `ReplayTable.tag4Rest_words`,
  `ReplayTable.tag4Loop_wordsR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The material away from the move is material of the state and of the swept front.** -/
theorem tag4RestPhys_mem (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) :
    ∀ v ∈ T.petalRestPhys M hostIn legs root stem fringe d,
      v ∈ m.2.2 ∧ v ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2 := by
  intro v hv
  have col := W.coloured
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col W.shored
  have dvb' : M.rot d ≠ M.face (M.rot d) := fun h => va (by rw [← vb,← h,vdv])
  have pn := petal_nodes T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys (M.rot d) (M.pair d)
    (M.face (M.rot d)) (M.vertex (M.rot d)) (M.vertex (M.pair d))
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
        not_false_eq_true]
      exact ⟨⟨fun h => va (by rw [← h,vdv]),dvb'⟩,Ne.symm hub⟩)
    (by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
      · exact (M.mem_blackDarts _).mpr ⟨alt,ab⟩
      · exact (M.mem_blackDarts _).mpr ⟨blt,bb⟩)
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_false_eq_true]
      exact fun h => va (by rw [← h,vdv]))
    (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact col.vertex_mem_reps _ dvlt
      · exact col.vertex_mem_reps _ alt)
  refine ⟨pn.symm.subset ?_,?_⟩
  · simp only [petalRestPhys,List.mem_append,List.mem_cons] at hv ⊢
    tauto
  · have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
    obtain ⟨-,-,nodesC⟩ := C.spec mates
    refine nodesC.symm.subset (List.mem_append_left _ ?_)
    rw [T.petalRest_eq,List.map_append,T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w]
    exact List.mem_append_left _ hv

/-- **The physical nodes written by the loop passage are material of the swept front.** -/
theorem tag4LoopPhys_mem (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    ∀ v ∈ T.tag4LoopPhysical M hostIn legs root stem fringe d base,
      v ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2 := by
  intro v hv
  obtain ⟨-,-,-,nodesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb
  refine nodesF.symm.subset (List.mem_append_right _ ?_)
  unfold tag4LoopRest
  refine List.mem_append_right _ ?_
  have p := T.petalLoopOuter_perm (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
    (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
    (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
      (hostIn (M.face (M.rot d))))
    (stem (M.face (M.rot d))) (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1)
    (sweepName base 0 2) (tag4Chain M legs root d base) (sweepName base 2 0)
    (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length
  have : v ∈ T.petalLoopOuter (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
      (stem (M.face (M.rot d))) (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1)
      (sweepName base 0 2) (tag4Chain M legs root d base) (sweepName base 2 0)
      (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length :=
    p.symm.subset (List.mem_append_left _ hv)
  unfold petalLoopRest
  exact List.mem_append_left _ this

/-- **The material away from the move keeps the words of the state** in the swept front. -/
theorem tag4Rest_words (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) :
    ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d),
      e ∈ m.2.1.map Prod.fst ∧
        macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e = macroWord m e := by
  intro e he
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  obtain ⟨vm,vF⟩ := T.tag4RestPhys_mem R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    v hv
  obtain ⟨-,wfF,-⟩ := T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase
  have em := W.wf.ports v vm p hp'
  have eF := wfF.ports v vF p hp'
  exact ⟨by simpa [Macro.ribbonNames] using em,T.tag4WriteSwept_keep R Pone M m hostIn legs physical old root stem
    fringe W d w hub base hbase p.1 (by simpa [Macro.ribbonNames] using eF) (by simpa [Macro.ribbonNames] using em)⟩

/-- **The bundling of the chain of the loop keeps the words of the material after the move.** -/
theorem tag4Loop_wordsR (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst ∧
      e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst ∧
      macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e =
        macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := by
  intro e he
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  have vF : v ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2 := by
    rcases List.mem_append.mp hv with h | h
    · exact (T.tag4RestPhys_mem R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
        v h).2
    · exact T.tag4LoopPhys_mem R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
        order nb v h
  obtain ⟨-,wfF,-,-,-,-,-,namesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  obtain ⟨-,wfL,-,-,namesL,wordsL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outer := T.tag4LoopOuter_perm M hostIn legs root stem fringe old d base m
  rw [T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w] at outer
  have vL : v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2 := by
    refine region.symm.subset (List.mem_append_right _ (outer.symm.subset ?_))
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  have eF : p.1 ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    simpa [Macro.ribbonNames] using wfF.ports v vF p hp'
  have eL : p.1 ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    simpa [Macro.ribbonNames] using wfL.ports v vL p hp'
  have not4 : ∀ j, p.1 ≠ sweepName base 4 j := by
    intro j h
    rcases namesF _ eF with h' | ⟨k,j',hk,h'⟩
    · have := hbase _ h'; have := sweepName_ge base 4 j; omega
    · have := (sweepName_injective base (h'.symm.trans h)).1; rcases hk with rfl | rfl <;> omega
  rcases (namesL _).mp eL with ⟨-,hd⟩ | h | h
  · exact ⟨eF,eL,wordsL _ eF hd⟩
  · exact absurd h (not4 0)
  · exact absurd h (not4 1)

end ReplayTable

end SymPlGH.Record.Direct
