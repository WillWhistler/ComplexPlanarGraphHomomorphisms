module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWritten
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateA

/-!
# The words of the stems after the degree-two move of case A

See Section 14. Every ribbon of the physical material after the move is a
ribbon of the new drawing (`physA_names`); the concatenated words carried by the moved strips of the two clearings are
words of old letters with a closed letter path at the source one (`crossX_props`, `crossX'_props`); hence every stem
after the move carries its strand letter and old words based at the source one (`tag0_chains_a`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The chain words of a chain headed by a link follow from the words of that link and of the rest. -/
theorem chainWords_cons {word : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x prev : ℕ} {l : StripLink}
    {rest : List StripLink} (h₀ : word prev = [(x,false)])
    (h₁ : word l.2.1 = word l.1 ∧ (∀ a ∈ word l.1, a.1 ∈ oldLetters) ∧ PathChain letterPath 1 (word l.1))
    (h₂ : ChainWords word oldLetters letterPath x l.2.2.1 rest) :
    ChainWords word oldLetters letterPath x prev (l :: rest) := by
  obtain ⟨y₁,y₂,next,fr⟩ := l
  refine ⟨fun e he => ?_,fun l' hl' => ?_⟩
  · simp only [linkLegs,List.mem_cons] at he
    rcases he with rfl | he
    · exact h₀
    · exact h₂.1 e he
  · rcases List.mem_cons.mp hl' with rfl | hl'
    · exact h₁
    · exact h₂.2 l' hl'

/-- Every output of a chain is a middle of it or its last output. -/
theorem chainOuts_mem : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∀ w ∈ ts.map (·.2.2), w ∈ chainMiddles ts ++ [chainOut yIn ts]
  | _, [], w, h => absurd h (by simp)
  | _, [(o,f,w')], w, h => by simpa [chainMiddles,chainOut] using h
  | _, (o,f,w') :: t :: rest, w, h => by
      simp only [List.map_cons,List.mem_cons] at h
      simp only [chainMiddles,chainOut,List.cons_append,List.mem_cons]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (chainOuts_mem w' (t :: rest) w (by simpa using h))

/-- The legs and `Y` ribbons of a chain with a first strip. -/
theorem mem_legsYs_cons (c e : ℕ) (l : StripLink) (s : List StripLink) :
    e ∈ linkLegs c (l :: s) ++ chainYs (l :: s) ↔ e = c ∨ e = l.1 ∨ e = l.2.1 ∨ e ∈ linkLegs l.2.2.1 s ++ chainYs s := by
  obtain ⟨y₁,y₂,n,f⟩ := l
  simp only [linkLegs,chainYs,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

/-- A COPY node of more than one leg keeps a leg when the root of a dart is erased. -/
theorem erase_root_ne_nil {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (j : ℕ) (hj : j ∈ M.blackDarts)
    (hl : (legs (M.vertex j)).length ≠ 1) : (rotateAt (root j) (legs (M.vertex j))).tail ≠ [] :=
  W.rotateAt_tail_ne_nil hj hl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ribbons of the physical material and the corners after the move of case A are ribbons of the new drawing.** -/
theorem physA_names (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts,
      (∀ e ∈ linkLegs (rootA M hostIn legs root stem fringe d b k) (stemA M hostIn legs root stem fringe d b k) ++
        chainYs (stemA M hostIn legs root stem fringe d b k),
        e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst) ∧
      (∀ f ∈ fringeA M hostIn stem fringe d b k, ∀ e ∈ f.hostIn :: leafRibbons f,
        e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst) ∧
      legName (M'.name k) ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      hostName (M'.name k) ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := by
  have wf' := (T.tag0WriteASwept_value M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb).2
  have lay := T.tag0WriteASwept_layout M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step
  have inD : ∀ v, v ∈ M'.corners T.L (hostInA M hostIn stem fringe d) ++ M'.copies T.L (legsA M hostIn legs root stem fringe d b) ++
      ([] : List (List ℕ)).map (copyNode T.L) ++ T.physicalA M M' hostIn legs root stem fringe d b ++
      T.oldA M hostIn legs root stem fringe old d b m → ∀ p ∈ v.2,
      p.1 ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := fun v hv p hp =>
    wf'.ports v (lay.symm.subset hv) p hp
  have physIn : ∀ v ∈ T.physicalA M M' hostIn legs root stem fringe d b, ∀ p ∈ v.2,
      p.1 ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := fun v hv =>
    inD v (List.mem_append_left _ (List.mem_append_right _ hv))
  have port_in : ∀ k ∈ M'.blackDarts, ∀ x ∈ portList (linkNodes (T.strip (M'.shore k)) (rootA M hostIn legs root stem fringe d b k)
      (stemA M hostIn legs root stem fringe d b k) ++ (fringeA M hostIn stem fringe d b k).flatMap (FringeLeaf.nodes T)),
      x ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := by
    intro k hk x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact physIn v (List.mem_flatMap.mpr ⟨k,hk,hv⟩) p hp'
  intro k hk
  have cornerIn : legName (M'.name k) ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      hostName (M'.name k) ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := by
    have hc : cornerNode (M'.cornerLabel T.L k) (legName (M'.name k)) (hostInA M hostIn stem fringe d k)
        (hostName (M'.name k)) ∈ M'.corners T.L (hostInA M hostIn stem fringe d) := List.mem_map_of_mem hk
    have := inD _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))
    exact ⟨this (legName (M'.name k),false) (by simp [cornerNode]),this (hostName (M'.name k),false) (by simp [cornerNode])⟩
  refine ⟨fun e he => ?_,fun f hf e he => ?_,cornerIn⟩
  · by_cases hs : stemA M hostIn legs root stem fringe d b k = []
    · have hend := T.ends_a M M' m hostIn legs physical old root stem fringe W d z b step k hk
      rw [hs] at he hend
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at he
      simp only [linkEnd] at hend
      rw [he,hend]; exact cornerIn.1
    · refine port_in k hk e ?_
      rw [portList_append]
      refine List.mem_append_left _ ?_
      rcases List.mem_append.mp he with h | h
      · exact linkLegs_mem_portList _ _ _ hs e h
      · exact chainYs_mem_portList _ _ _ e h
  · refine port_in k hk e ?_
    rw [portList_append,portList_flatMap]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,?_⟩)
    rcases List.mem_cons.mp he with rfl | h
    · exact (leafNodes_portList T f).symm.subset List.mem_cons_self
    · exact leafRibbons_ports T f e h

/-- The `Y` ribbons of a stem carry old words with a closed letter path at the source one. -/
theorem ys_props (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (j : ℕ) (hj : j ∈ M.blackDarts) :
    ∀ y ∈ chainYs (stem j), (∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m y) := by
  intro y hy
  obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp hy
  obtain ⟨w₁,w₂,w₃⟩ := (W.chains j hj).2 l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
  rcases hel with rfl | rfl
  · exact ⟨w₂,w₃⟩
  · rw [w₁]; exact ⟨w₂,w₃⟩

/-- The old ribbons of the passed leaves carry old words with a closed letter path at the source one. -/
theorem leafOld_props (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (j : ℕ) (hj : j ∈ M.blackDarts) :
    ∀ f ∈ fringe j, ∀ e ∈ leafOld f, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m e) := by
  intro f hf e he
  obtain ⟨-,-,l3,l4,l5⟩ := W.leaves j hj f hf
  simp only [leafOld,List.mem_cons] at he
  rcases he with rfl | he
  · exact ⟨l4,l5⟩
  · obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp he
    obtain ⟨w₁,w₂,w₃⟩ := l3.2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
    rcases hel with rfl | rfl
    · exact ⟨w₂,w₃⟩
    · rw [w₁]; exact ⟨w₂,w₃⟩

/-- **The concatenated word moved by the clearing of `x`** is a word of old letters with a closed letter path at the
source one. -/
theorem crossX_props (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    (∀ a ∈ crossWord (macroWord (T.tag0PassA M hostIn legs root stem fringe d b m)) (chainCross (stemXA M hostIn stem fringe d b)),
      a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (crossWord (macroWord (T.tag0PassA M hostIn legs root stem fringe d b m))
      (chainCross (stemXA M hostIn stem fringe d b))) := by
  obtain ⟨-,aux₁,aux₂⟩ := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z h₁ h₂ b hb
  have oldsEq := tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,-⟩ := D
  have olds : ∀ e ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld,
      (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m e) := by
    intro e he
    rw [oldsEq] at he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp hf with hf | hf
    · exact T.leafOld_props M m hostIn legs physical old root stem fringe W _ dxB f hf e he
    · exact T.leafOld_props M m hostIn legs physical old root stem fringe W _ dzB f hf e he
  have crossMem : ∀ p ∈ pathCrossings (tag0PathA M hostIn stem fringe d), p.1 ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld :=
    fun p hp => (pathCrossings_perm _).subset (List.mem_map_of_mem hp)
  have each : ∀ e ∈ (chainCross (stemXA M hostIn stem fringe d b)).map Prod.fst,
      (∀ a ∈ macroWord (T.tag0PassA M hostIn legs root stem fringe d b m) e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord (T.tag0PassA M hostIn legs root stem fringe d b m) e) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    have yOf : ∀ l ∈ stem (M.pair (M.rot (M.degreeTwoBlack d))), linkOuter l ∈ chainYs (stem (M.pair (M.rot (M.degreeTwoBlack d)))) :=
      fun l hl => by rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have ysCase : ∀ y ∈ chainYs (stem (M.pair (M.rot (M.degreeTwoBlack d)))),
        (∀ a ∈ macroWord (T.tag0PassA M hostIn legs root stem fringe d b m) y, a.1 ∈ T.oldLetters) ∧
        PathChain T.letterPath 1 (macroWord (T.tag0PassA M hostIn legs root stem fringe d b m) y) := fun y hy => by
      rw [aux₁ y hy]; exact T.ys_props M m hostIn legs physical old root stem fringe W _ dxB y hy
    unfold stemXA passLinks at hl
    split_ifs at hl with hfs
    · exact ysCase _ (yOf l hl)
    · rcases List.mem_append.mp hl with hl | hl
      · exact ysCase _ (yOf l hl)
      · rw [List.mem_singleton] at hl; subst hl
        show (∀ a ∈ macroWord _ (sweepName b 0 2), a.1 ∈ T.oldLetters) ∧
          PathChain T.letterPath 1 (macroWord _ (sweepName b 0 2))
        rw [aux₂ hfs 2 (Or.inr rfl)]
        have olds' : ∀ e ∈ (pathCrossings (tag0PathA M hostIn stem fringe d)).map Prod.fst,
            (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m e) := by
          intro e he
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
          exact olds _ (crossMem q hq)
        exact ⟨old_crossWord _ _ _ fun e he => (olds' e he).1,
          pathChain_crossWord _ _ _ fun e he => (olds' e he).2⟩
  exact ⟨old_crossWord _ _ _ fun e he => (each e he).1,pathChain_crossWord _ _ _ fun e he => (each e he).2⟩

/-- **The concatenated word moved by the clearing of `x'`** is a word of old letters with a closed letter path at the
source one. -/
theorem crossX'_props (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) :
    (∀ a ∈ crossWord (macroWord m) (chainCross (stem (M.face (M.degreeTwoBlack d)))), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (crossWord (macroWord m) (chainCross (stem (M.face (M.degreeTwoBlack d))))) := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,-,dx'B,-⟩ := D
  have each : ∀ e ∈ (chainCross (stem (M.face (M.degreeTwoBlack d)))).map Prod.fst,
      (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m e) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    refine T.ys_props M m hostIn legs physical old root stem fringe W _ dx'B _ ?_
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  exact ⟨old_crossWord _ _ _ fun e he => (each e he).1,pathChain_crossWord _ _ _ fun e he => (each e he).2⟩

/-- **The stems after the move of case A carry their words**: the legs the strand letter of the shore, the `Y` ribbons
old words with a closed letter path at the source one. -/
theorem tag0_chains_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ChainWords (macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m)) T.oldLetters
      T.letterPath (T.L.strand (M'.shore k)) (rootA M hostIn legs root stem fringe d b k)
      (stemA M hostIn legs root stem fringe d b k) := by
  intro k hk
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-,-,-,-⟩ := D
  have e₁ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dxB h₁
  have e₂ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dx'B h₂
  obtain ⟨klt,oB,-,ox⟩ := tagB_survivor W.coloured z step hk
  have shk : M'.shore k = M.shore (srcA M d k) := step.shore k klt
  obtain ⟨-,-,shV⟩ := z.shores W.coloured W.shored
  have nm := (T.physA_names M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step k hk).1
  obtain ⟨hL,hH₂,hH₃,-⟩ := T.high_word_a M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb
  have low := T.low_word_a M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb
  have cX := T.crossX_props M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb
  have cX' := T.crossX'_props M m hostIn legs physical old root stem fringe W d z
  -- an old stem keeps its words
  have keep : ∀ (r : ℕ) (rest : List StripLink),
      (∀ e ∈ linkLegs r rest ++ chainYs rest, e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst) →
      r = root (srcA M d k) → rest = stem (srcA M d k) →
      ChainWords (macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
        (T.L.strand (M'.shore k)) r rest := by
    intro r rest hin hr hrest
    subst hr hrest
    rw [shk]
    have same : ∀ e ∈ linkLegs (root (srcA M d k)) (stem (srcA M d k)) ++ chainYs (stem (srcA M d k)),
        macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e = macroWord m e :=
      fun e he => (low e (hin e he) (hb e ((W.stem_in oB).1 e he))).2
    have cw := W.chains _ oB
    refine ⟨fun e he => by rw [same e (List.mem_append_left _ he)]; exact cw.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs (stem (srcA M d k)) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs (stem (srcA M d k)) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [same _ (List.mem_append_right _ y₁),same _ (List.mem_append_right _ y₂)]
    exact cw.2 l hl
  -- the roots at a neighbour are old legs of its clearing chain
  have rootIn : ∀ j ∈ M.blackDarts, M.vertex (srcA M d k) = M.vertex j → srcA M d k ≠ j →
      root (srcA M d k) ∈ (rotateAt (root j) (legs (M.vertex j))).tail := by
    intro j hj hv hn
    have p := W.copyLegs (M.vertex j) (W.coloured.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1)
    have q := (rotateAt_tail_perm (p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,by simp⟩)))).trans
      (erase_roots _ _ root j (List.mem_filter.mpr ⟨hj,by simp⟩) p)
    exact q.symm.subset (List.mem_map_of_mem ((List.mem_erase_of_ne hn).mpr (List.mem_filter.mpr ⟨oB,by simp [hv]⟩)))
  by_cases c₀ : srcA M d k = M.face (M.degreeTwoBlack d)
  · rw [rootA_dx' M hostIn legs root stem fringe d b k c₀,stemA_dx' M hostIn legs root stem fringe d b k c₀] at nm ⊢
    refine ⟨fun e he => ?_,fun l hl => absurd hl List.not_mem_nil⟩
    simp only [linkLegs,List.mem_singleton] at he
    subst he
    have hd := nm _ (List.mem_append_left _ List.mem_cons_self)
    rw [(low _ hd (hb _ (W.names_of_black T dx'B).1)).2,W.legWord T dx'B,shk,c₀]
  by_cases c₁ : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []
  · rw [rootA_x M hostIn legs root stem fringe d b k c₀ c₁,stemA_x M hostIn legs root stem fringe d b k c₀ c₁] at nm ⊢
    have ro : root (srcA M d k) ∈ (revChain (chainXA M legs root d b)).map (·.1) := by
      rw [revChain_fst,List.mem_reverse]; unfold chainXA; rw [clearChain_fst]; exact rootIn _ dxB c₁.1 ox
    obtain ⟨⟨y₁,y₂,n,f⟩,hl,l₁,-,m₁,m₂,m₃,-⟩ := clearLinks_lookup (sweepName b 2 0) _ _ ro
    rw [revChain_out] at m₁ m₂
    rw [revChain_new,List.mem_reverse] at m₃
    simp only at l₁ m₁ m₂
    subst l₁
    rw [hl] at nm ⊢
    simp only [Option.toList_some,List.singleton_append] at nm ⊢
    have nm' := fun e h => nm e ((mem_legsYs_cons _ e _ _).mpr h)
    have shx : M.shore (srcA M d k) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))) := shV _ oB (Or.inl c₁.1)
    have inH : ∀ y, y ∈ sweepName b 2 0 :: (chainXA M legs root d b).map (·.2.2) →
        y ∈ sweepName b 2 0 :: (chainMiddles (chainXA M legs root d b) ++
          [chainOut (sweepName b 2 0) (chainXA M legs root d b)]) := by
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (chainOuts_mem _ _ y h)
    have w₁ := hH₂ y₁ (inH y₁ m₁) (nm' y₁ (Or.inr (Or.inl rfl)))
    have w₂ := hH₂ y₂ (inH y₂ (List.mem_cons_of_mem _ m₂)) (nm' y₂ (Or.inr (Or.inr (Or.inl rfl))))
    refine chainWords_cons ?_ ⟨by rw [w₁,w₂],by rw [w₁]; exact cX.1,by rw [w₁]; exact cX.2⟩
      (keep _ _ (fun e he => nm' e (Or.inr (Or.inr (Or.inr he)))) rfl rfl)
    rw [shk,shx]
    exact hL _ (List.mem_append_left _ m₃) (nm' _ (Or.inl rfl))
  by_cases c₂ : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ []
  · rw [rootA_x' M hostIn legs root stem fringe d b k c₀ c₁ c₂,stemA_x' M hostIn legs root stem fringe d b k c₀ c₁ c₂]
      at nm ⊢
    have ro : root (srcA M d k) ∈ (revChain (chainX'A M legs root d b)).map (·.1) := by
      rw [revChain_fst,List.mem_reverse]; unfold chainX'A; rw [clearChain_fst]; exact rootIn _ dx'B c₂.1 c₀
    obtain ⟨⟨y₁,y₂,n,f⟩,hl,l₁,-,m₁,m₂,m₃,-⟩ := clearLinks_lookup (sweepName b 3 0) _ _ ro
    rw [revChain_out] at m₁ m₂
    rw [revChain_new,List.mem_reverse] at m₃
    simp only at l₁ m₁ m₂
    subst l₁
    rw [hl] at nm ⊢
    simp only [Option.toList_some,List.singleton_append] at nm ⊢
    have nm' := fun e h => nm e ((mem_legsYs_cons _ e _ _).mpr h)
    have shx : M.shore (srcA M d k) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))) := shV _ oB (Or.inr c₂.1)
    have inH : ∀ y, y ∈ sweepName b 3 0 :: (chainX'A M legs root d b).map (·.2.2) →
        y ∈ sweepName b 3 0 :: (chainMiddles (chainX'A M legs root d b) ++
          [chainOut (sweepName b 3 0) (chainX'A M legs root d b)]) := by
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (chainOuts_mem _ _ y h)
    have w₁ := hH₃ y₁ (inH y₁ m₁) (nm' y₁ (Or.inr (Or.inl rfl)))
    have w₂ := hH₃ y₂ (inH y₂ (List.mem_cons_of_mem _ m₂)) (nm' y₂ (Or.inr (Or.inr (Or.inl rfl))))
    refine chainWords_cons ?_ ⟨by rw [w₁,w₂],by rw [w₁]; exact cX'.1,by rw [w₁]; exact cX'.2⟩
      (keep _ _ (fun e he => nm' e (Or.inr (Or.inr (Or.inr he)))) rfl rfl)
    rw [shk,shx]
    exact hL _ (List.mem_append_right _ m₃) (nm' _ (Or.inl rfl))
  rw [rootA_else M hostIn legs root stem fringe d b k c₀ c₁ c₂,stemA_else M hostIn legs root stem fringe d b k c₀ c₁ c₂]
    at nm ⊢
  exact keep _ _ nm rfl rfl

end ReplayTable

end SymPlGH.Record.Direct
