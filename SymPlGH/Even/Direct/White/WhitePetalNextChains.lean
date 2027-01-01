module

public import SymPlGH.Even.Direct.White.WhitePetalNextWords
public import SymPlGH.Even.Direct.White.WhiteBigonClear

/-!
# The stems after the move of a white leaf petal carry their words

See Section 14. The ribbons of the material away from the move are ports
of that material (`awayRibbons_rest`); the moved strips of the clearing of the stem of `P_j` carry on their new legs the
strand letter and on their `Y` ribbons the concatenated word of the crossings of the cleared stem, a word of old letters
based at the source one (`clearWords_props`). So every stem after the move carries its words (`chains4`), for any
drawing that keeps the words of the material after the move.

* `mem_ports_linkNodes`, `ReplayTable.awayRibbons_rest`, `ReplayTable.clearWords_props`, `ReplayTable.chains4`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The legs and `Y` ribbons of a chain of strips are ports of its strips. -/
theorem mem_ports_linkNodes (label prev : ℕ) (links : List StripLink) (hl : links ≠ []) :
    ∀ e ∈ linkLegs prev links ++ chainYs links, e ∈ portList (linkNodes label prev links) := by
  intro e he
  refine (linkNodes_portList label prev links).symm.subset ?_
  obtain ⟨⟨y₁,y₂,next,fr⟩,rest,rfl⟩ : ∃ l rest, links = l :: rest := by
    cases links with
    | nil => exact absurd rfl hl
    | cons l rest => exact ⟨l,rest,rfl⟩
  have e₁ : linkLegs prev ((y₁,y₂,next,fr) :: rest) = prev :: next :: (linkLegs next rest).tail := by
    show prev :: linkLegs next rest = _
    rw [← linkLegs_eq_cons_tail next rest]
  rw [List.mem_append] at he ⊢
  rcases he with h | h
  · rw [e₁] at h ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl (by rw [List.dropLast_cons_cons]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_append_left _ h')
  · exact Or.inr (List.mem_append_right _ h)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ribbons of the material away from the move are ports of it**: the stems, fringe leaves and names of the black
darts other than those of the petal, and the fringe leaves of `P_j`. -/
theorem awayRibbons_rest (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) :
    (∀ o ∈ M.blackDarts, o ∉ [M.rot d,M.pair d,M.face (M.rot d)] →
      (∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o),
        e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d)) ∧
      (∀ f ∈ fringe o, ∀ e ∈ leafRibbons f, e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d)) ∧
      legName (M.name o) ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d) ∧
      hostName (M.name o) ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d)) ∧
    (∀ f ∈ fringe (M.face (M.rot d)), ∀ e ∈ leafRibbons f,
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d)) := by
  have portOf : ∀ v ∈ T.petalRestPhys M hostIn legs root stem fringe d, ∀ e ∈ v.2.map Prod.fst,
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d) := fun v hv e he =>
    List.mem_flatMap.mpr ⟨v,hv,he⟩
  have leafPorts : ∀ f : FringeLeaf, ∀ e ∈ leafRibbons f, e ∈ portList (FringeLeaf.nodes T f) := by
    intro f e he
    refine (leafNodes_portList T f).symm.subset ?_
    simp only [leafRibbons,leafOld,List.mem_cons,List.mem_append] at he ⊢
    tauto
  have fromLeaves : ∀ (L : List FringeLeaf), (∀ v ∈ L.flatMap (FringeLeaf.nodes T),
      v ∈ T.petalRestPhys M hostIn legs root stem fringe d) → ∀ f ∈ L, ∀ e ∈ leafRibbons f,
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d) := by
    intro L hL f hf e he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafPorts f e he)
    exact portOf v (hL v (List.mem_flatMap.mpr ⟨f,hf,hv⟩)) e hp
  refine ⟨fun o oB on => ?_,fromLeaves _ fun v hv => ?_⟩
  · have oF : o ∈ M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)]) :=
      List.mem_filter.mpr ⟨oB,by simpa using on⟩
    have cornerIn : M.cornerOf T.L hostIn o ∈ T.petalRestPhys M hostIn legs root stem fringe d := by
      unfold petalRestPhys
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem oF)))
    have stem_in : ∀ v ∈ linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T),
        v ∈ T.petalRestPhys M hostIn legs root stem fringe d := by
      intro v hv
      unfold petalRestPhys
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o,oF,hv⟩))
    refine ⟨fun e he => ?_,fromLeaves _ fun v hv => stem_in v (List.mem_append_right _ hv),
      portOf _ cornerIn _ (by simp [LiveMap.cornerOf,cornerNode]),
      portOf _ cornerIn _ (by simp [LiveMap.cornerOf,cornerNode])⟩
    by_cases hs : stem o = []
    · have he' : e = root o := by
        rw [hs] at he; simpa [linkLegs,chainYs] using he
      have hr : root o = legName (M.name o) := by have := W.ends o oB; rw [hs] at this; exact this
      rw [he',hr]
      exact portOf _ cornerIn _ (by simp [LiveMap.cornerOf,cornerNode])
    · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (mem_ports_linkNodes _ _ _ hs e he)
      exact portOf v (stem_in v (List.mem_append_left _ hv)) e hp
  · unfold petalRestPhys
    exact List.mem_append_left _ hv

/-- **The moved strips of the clearing of the stem of `P_j` carry their words** in the swept front: the new legs the
strand letter, the `Y` ribbons the concatenated word of the crossings of the cleared stem, a word of old letters
based at
the source one. -/
theorem clearWords_props (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base)
    (hL : stem (M.face (M.rot d)) ≠ []) :
    let mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m
    let Y := crossWord (macroWord (T.tag4Merged M hostIn legs root stem d m)) (chainCross (stem (M.face (M.rot d))))
    (∀ e ∈ (tag4Chain M legs root d base).map (·.2.1), e ∈ mF.2.1.map Prod.fst →
      macroWord mF e = [(T.L.strand (M.shore (M.pair d)),false)]) ∧
    (∀ e ∈ sweepName base 2 0 :: (tag4Chain M legs root d base).map (·.2.2), e ∈ mF.2.1.map Prod.fst →
      macroWord mF e = Y) ∧
    (∀ a ∈ Y, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 Y := by
  intro mF Y
  have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,newLeg,-,newY,-⟩ := C.newWords
  have hmF : mF = T.petalConnect (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
      (root (M.face (M.rot d))) ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
      (stem (M.face (M.rot d))) (hostName (M.name (M.face (M.rot d)))) (tag4Rename M fringe d base)
      (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) (tag4Chain M legs root d base)
      (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length := rfl
  refine ⟨fun e he hm => ?_,fun e he hm => ?_,?_,?_⟩
  · rw [hmF] at hm ⊢; exact newLeg e he hL hm
  · rw [hmF] at hm ⊢
    refine newY e ?_ hL hm
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp (chainOuts_mem (sweepName base 2 0) _ e h) with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl (List.mem_singleton.mp h'))
  · refine old_crossWord _ _ _ fun e he => ?_
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    obtain ⟨c₁,c₂,-⟩ := C.cwb.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact c₂
    · rw [c₁]; exact c₂
  · refine pathChain_crossWord _ _ _ fun e he => ?_
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    obtain ⟨c₁,-,c₃⟩ := C.cwb.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact c₃
    · rw [c₁]; exact c₃

/-- **The stems after the move of a white petal carry their words**, in any drawing that keeps the words of the material
after the move and gives the leg of `P_j` the strand letter: the legs the strand letter of the shore, the `Y` ribbons
old
words based at the source one. -/
theorem chains4 (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (mN : Macro)
    (hF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord mN e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e)
    (hb₂ : macroWord mN (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)]) :
    ∀ k ∈ M'.blackDarts, ChainWords (macroWord mN) T.oldLetters T.letterPath (T.L.strand (M'.shore k))
      (root4 M legs root stem d base k) (stem4 M legs root stem d base k) := by
  intro k hk
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,-,-,-,-,-,-,-,-,-,-,-,-,-,-,sb,-⟩ := w.facts col sh
  obtain ⟨klt,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
  have shk : M'.shore k = M.shore (srcA M d k) := step.shore k klt
  rw [shk]
  have wRest := T.tag4Rest_words R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
  have toF := hF
  have restW : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d), macroWord mN e = macroWord m e := by
    intro e he
    have he' : e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
      rw [portList_append]; exact List.mem_append_left _ he
    rw [toF e he',(wRest e he).2]
  obtain ⟨away,-⟩ := T.awayRibbons_rest M m hostIn legs physical old root stem fringe W d
  by_cases h₀ : srcA M d k = M.face (M.rot d)
  · rw [root4_b _ _ _ _ _ _ _ h₀,stem4_b _ _ _ _ _ _ _ h₀,h₀,sb]
    refine ⟨fun e he => ?_,fun l hl => absurd hl List.not_mem_nil⟩
    simp only [linkLegs,List.mem_singleton] at he
    rw [he]; exact hb₂
  have on : srcA M d k ∉ [M.rot d,M.pair d,M.face (M.rot d)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨odv,oa,h₀⟩
  have stemW : ∀ e ∈ linkLegs (root (srcA M d k)) (stem (srcA M d k)) ++ chainYs (stem (srcA M d k)),
      macroWord mN e = macroWord m e := fun e he => restW e ((away _ oB on).1 e he)
  by_cases cx : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []
  · rw [root4_hub _ _ _ _ _ _ _ h₀ cx,stem4_hub _ _ _ _ _ _ _ h₀ cx]
    have sho : M.shore (srcA M d k) = M.shore (M.pair d) :=
      shore_of_vertex col sh ((M.mem_blackDarts _).mp oB).1 alt cx.1
    rw [sho]
    have rootIn : root (srcA M d k) ∈ (revChain (tag4Chain M legs root d base)).map (·.1) := by
      rw [revChain_fst,tag4Chain,clearChain_fst,order]
      have roots := T.hubRoots_perm M m hostIn legs physical old root stem fringe W d w hub Ob₁ order
      refine List.mem_reverse.mpr (List.mem_append_left _ (roots.subset (List.mem_map_of_mem ?_)))
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨oB,by simpa using on⟩,by simpa using cx.1⟩
    obtain ⟨l,hl,l₂,-,l₄,l₅,l₆,-⟩ := clearLinks_lookup (sweepName base 2 0) (revChain (tag4Chain M legs root d base))
      _ rootIn
    rw [hl,Option.toList_some,List.singleton_append]
    obtain ⟨cLeg,cY,cOld,cPath⟩ := T.clearWords_props R Pone M m hostIn legs physical old root stem fringe W d w hub
      base hbase cx.2
    have stripIn : ∀ v ∈ linkNodes (T.strip (M.shore (M.pair d)))
        (clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k))) [l],
        v ∈ T.tag4LoopPhysical M hostIn legs root stem fringe d base := by
      intro v hv
      have nx := T.newStrips4_perm M m hostIn legs physical old root stem fringe W d base w hub Ob₁ order
      have hv' : v ∈ (M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).flatMap
          fun o => T.newStrip4 M legs root stem d base o := by
        refine List.mem_flatMap.mpr ⟨srcA M d k,List.mem_filter.mpr ⟨oB,by simpa using on⟩,?_⟩
        unfold newStrip4
        rw [ite_eq_left_iff.mpr fun h => absurd cx h,hl,Option.toList_some]
        exact hv
      have := nx.subset hv'
      rw [ite_eq_right_iff.mpr fun h => absurd h cx.2] at this
      unfold tag4LoopPhysical petalLoopPhysical
      rw [ite_eq_right_iff.mpr fun h => absurd h cx.2]
      exact List.mem_append_right _ this
    have portsStrip : ∀ e ∈ linkLegs (clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k))) [l] ++
        chainYs [l], e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
          T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
      intro e he
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (mem_ports_linkNodes (T.strip (M.shore (M.pair d))) _ [l]
        (List.cons_ne_nil _ _) e he)
      rw [portList_append]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,stripIn v hv,hp⟩)
    obtain ⟨-,wfF,-⟩ := T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
      hbase
    have namesS : ∀ e ∈ linkLegs (clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k))) [l] ++
        chainYs [l], e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
      intro e he
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (mem_ports_linkNodes (T.strip (M.shore (M.pair d))) _ [l]
        (List.cons_ne_nil _ _) e he)
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      have vF := T.tag4LoopPhys_mem R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
        order (Or.inr (Or.inr (Or.inr cx.2))) v (stripIn v hv)
      simpa [Macro.ribbonNames] using wfF.ports v vF p hp'
    refine chainWords_cons ?_ ?_ ?_
    · have he : clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k)) ∈
          linkLegs (clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k))) [l] ++ chainYs [l] :=
        List.mem_append_left _ (head_mem_linkLegs _ _)
      rw [toF _ (portsStrip _ he)]
      refine cLeg _ ?_ (namesS _ he)
      rw [revChain_new] at l₆
      exact List.mem_reverse.mp l₆
    · have y₁ : l.1 ∈ chainYs [l] := by simp [chainYs]
      have y₂ : l.2.1 ∈ chainYs [l] := by simp [chainYs]
      have p₁ := portsStrip _ (List.mem_append_right _ y₁)
      have p₂ := portsStrip _ (List.mem_append_right _ y₂)
      rw [revChain_out] at l₄ l₅
      rw [toF _ p₁,toF _ p₂,cY _ l₄ (namesS _ (List.mem_append_right _ y₁)),
        cY _ (List.mem_cons_of_mem _ l₅) (namesS _ (List.mem_append_right _ y₂))]
      exact ⟨rfl,cOld,cPath⟩
    · rw [l₂]
      have cwo := W.chains _ oB
      rw [sho] at cwo
      exact chainWords_congr _ _ _ _ _ _ _ stemW cwo
  · rw [root4_else _ _ _ _ _ _ _ h₀ cx,stem4_else _ _ _ _ _ _ _ h₀ cx]
    exact chainWords_congr _ _ _ _ _ _ _ stemW (W.chains _ oB)

end ReplayTable

end SymPlGH.Record.Direct
