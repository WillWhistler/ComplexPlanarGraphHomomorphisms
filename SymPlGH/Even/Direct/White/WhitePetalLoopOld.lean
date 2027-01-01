module

public import SymPlGH.Even.Direct.White.WhitePetalLoopPlanar
public import SymPlGH.Even.Direct.OldSteps
public import SymPlGH.Even.Direct.StemBundleRecord
public import SymPlGH.Even.Direct.Bigon.BigonPortFaces
public import SymPlGH.Even.Direct.White.WhitePetalShapeFold
public import SymPlGH.Even.Direct.Degree.DegreeTwoTyped
public import SymPlGH.Even.Direct.Bigon.BigonJunctionPorts

/-!
# The front of the move of a white petal writes junctions on old words

Lemmas 14.11 and 14.23. The fusion of the two corners of the
hub into the loop and the bare loop replace physical nodes by physical nodes and keep the word program
(`oldSteps_loopFuse`, `oldSteps_bareLoop`). So the loop passage (`PetalConnectHyps.oldSteps`, through
`PetalConnectHyps.induction`), the front of the move after the contraction of the stem of the leaf and the bundled front
on a written state (`tag4WriteLoop_oldSteps`) are steps on old nodes (`OldSteps`): the nodes that are not physical after
the front are the old nodes renamed by the contraction of the stem of the leaf and grouping junctions reading old words,
and the word program is extended by nodes reading words of old and physical letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fusion of the two corners of the hub into the loop writes no node that is not physical** (Lemma 14.11). -/
theorem oldSteps_loopFuse (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.loopFuse m s ℓ₁ ℓ₂ h a b X) := by
  refine ⟨AddsOldJunctions.of_eq T [] ?_ (fun v hv => absurd hv List.not_mem_nil),[],
    by simp [loopFuse,Macro.replaceRegion],fun n hn => absurd hn List.not_mem_nil⟩
  unfold loopFuse
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_corner _ _ _ _)]
  simp [nonPhys,T.physNode_copy,T.physNode_corner]

/-- **The bare loop writes no node that is not physical** (Lemma 14.11 with a bare stem). -/
theorem oldSteps_bareLoop (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂) := by
  refine ⟨AddsOldJunctions.of_eq T [] ?_ (fun v hv => absurd hv List.not_mem_nil),[],
    by simp [bareLoop,Macro.replaceRegion],fun n hn => absurd hn List.not_mem_nil⟩
  unfold bareLoop
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_corner _ _ _ _)]
  simp [nonPhys,T.physNode_copy,T.physNode_corner]

variable {T} in
/-- **The loop passage is a step on old nodes** (Lemma 14.11): the pass, the clearing of the stem of `P_j` and the
loop fusion (or the bare loop) write junctions on old words only, from a word program extending `ws`. -/
theorem PetalConnectHyps.oldSteps {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ}
    {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (ws : WordProgram)
    (pre : ∃ more, m.1 = ws ++ more) (pos : 0 < m.1.length) :
    T.OldSteps ws e₀ (fun x => x) m (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) := by
  refine H.induction mates (fun a b => (∃ more, a.1 = ws ++ more) → 0 < a.1.length →
      T.OldSteps ws e₀ (fun x => x) a b) ?_ ?_ ?_ ?_ ?_ pre pos
  · intro a b c hab hbc pa qa
    have h₁ := hab pa qa
    obtain ⟨more,hm⟩ := h₁.ext
    have qb : 0 < b.1.length := by rw [hm,List.length_append]; omega
    exact h₁.trans T (hbc (h₁.pre T pa) qb)
  · intro _ _ _ _ _ _ _ _ _ _ _
    exact T.oldSteps_bareLoop ws e₀ m s rx rb bx ax hb _ _
  · intro _ _ _ _ _ _ pa qa
    refine T.oldSteps_passOpt ws m pa (NamesOK.of_wellFormed H.wf) qa s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀
      (fun f hf => (H.shapes f hf).member) fun e he x hx' => ?_
    obtain ⟨f,hf,hef⟩ := List.mem_flatMap.mp he
    have S := H.shapes f hf
    simp only [leafOld,List.mem_cons,List.mem_flatMap] at hef
    rcases hef with rfl | ⟨l,hl,hel⟩
    · exact S.oldInput x hx'
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
      obtain ⟨e₁,o₁,-⟩ := S.chain.2 l hl
      rcases hel with rfl | rfl
      · exact o₁ x hx'
      · rw [e₁] at hx'; exact o₁ x hx'
  · intro m₁ _ X wf₁ _ cw₁ _ _ _ _ _ helen₁ _ _ _ pa qa
    refine T.oldSteps_clearOpt ws m₁ pa (NamesOK.of_wellFormed wf₁) qa s rb Lb tb Bc Bc' e₀ fun e he x hx' => ?_
    rw [chainCross_fst] at he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    obtain ⟨e₁,o₁,-⟩ := cw₁.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h] at hx'
    · exact o₁ x hx'
    · rw [e₁] at hx'; exact o₁ x hx'
  · intro m₂ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact T.oldSteps_loopFuse ws e₀ m₂ s _ _ bx _ hb _

/-- **The bundled front of the move of a petal is a step on old nodes on a written state** (for
Lemma 14.13): the nodes that are not physical after it are the old nodes renamed by the contraction
of the stem of the leaf
and grouping junctions reading old words at the empty word appended to the program of the state. -/
theorem tag4WriteLoop_oldSteps (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    T.OldSteps m.1 m.1.length (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d)))) m (T.tag4WriteLoop M hostIn legs root stem fringe d base m) := by
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,-,HC⟩ := HF.connect
  obtain ⟨-,-,-,-,-,-,cw,-,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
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
  have s₄ : T.OldSteps m.1 m.1.length (fun x => x) (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m) := by
    have preF := s₃.pre T pre₂
    refine T.oldSteps_bundleChainStep m.1 (T.tag4WriteSwept M hostIn legs root stem fringe d base m) preF
      (NamesOK.of_wellFormed ?_) ?_ (M.shore (M.pair d)) (tag4LoopLeg M legs root stem d base)
      (tag4LoopLinks M hostIn legs root stem fringe d base) (sweepName base 4 0) (sweepName base 4 1) m.1.length
      fun e he x hx' => ?_
    · exact (T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase).2.1
    · obtain ⟨more,hm⟩ := ((s₁.trans T s₂).trans T s₃).ext
      have hm' : (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1 = m₀.1 ++ more := hm
      rw [hm']; simp [hm₀,Macro.extendWords]
    · rw [chainCross_fst] at he
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁,o₁,-⟩ := cw.2 l hl
      rcases linkOuter_mem l with h | h <;> rw [h] at hx'
      · exact o₁ x hx'
      · rw [e₁] at hx'; exact o₁ x hx'
  exact (((s₀.trans T s₁).trans T s₂).trans T s₃).trans T s₄

/-- **The port words of the old nodes after the bundled front** (Lemma 14.11): a node of the drawing
whose ports read old
letters, renamed by the contraction of the stem of the leaf, has the same words at its ports in the bundled drawing: the
contraction identifies ribbons with equal words, and the front keeps every ribbon of old letters of the state. -/
theorem tag4WriteLoop_portWords (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (u : MacroVertex) (hu : u ∈ m.2.2) (oldPorts : ∀ p ∈ u.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (hv : renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))) u ∈
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) :
    (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))) u).2.flatMap
        (portWord (macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m))) =
      u.2.flatMap (portWord (macroWord m)) := by
  have col := W.coloured
  obtain ⟨-,dvlt,-,-,dvb,-,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have dvB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  obtain ⟨-,wfL,-,-,namesL,wordsL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,cwF,-,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  set pairs := stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)) with hpairs
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  set mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m with hmF
  have pairsSame : ∀ q ∈ pairs, macroWord m q.1 = macroWord m q.2 := by
    intro q hq
    simp only [hpairs,stemPairs,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' _ dvB).trans (W.hostWord _ dvB).symm
    · exact ((W.chains _ dvB).2 l hl).1.symm
  refine portWords_rename _ m mL u fun p hp => ?_
  have pIn := wfL.ports _ hv (mergeRename pairs p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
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
  have xlt := hbase x xIn
  have xL : x ∈ mL.2.1.map Prod.fst := by simpa [Macro.ribbonNames] using pIn
  rcases (namesL x).mp xL with ⟨xF,xLeg⟩ | h | h
  · rw [wordsL x xF xLeg,T.tag4WriteSwept_keep R Pone M m hostIn legs physical old root stem fringe W d w hub base
      hbase x xF xIn,wx]
  · have := sweepName_ge base 4 0; omega
  · have := sweepName_ge base 4 1; omega

variable {T} in
/-- **The nodes that are not physical read old letters after a typed step on old nodes** (Section 14): a renamed
node with the same port words reads old letters when it did before the step; a grouping junction carried from the
drawing reads the words of an old node, and a new one reads its concatenated word, of old letters. -/
theorem oldPorts_of_oldSteps {R : RouteTyping} {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro}
    (st : T.OldSteps ws e₀ σ m m') (typed : TypedStep T R m m')
    (oldPorts : ∀ v ∈ T.nonPhys m.2.2, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (renamed : ∀ v ∈ T.nonPhys m.2.2, renameNode σ v ∈ m'.2.2 →
      (renameNode σ v).2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m))) :
    ∀ v ∈ T.nonPhys m'.2.2, ∀ p ∈ v.2, ∀ a ∈ macroWord m' p.1, a.1 ∈ T.oldLetters := by
  obtain ⟨⟨J,e,hJ⟩,-⟩ := st
  -- letters of the port words of a node are old when its concatenated port word reads old letters
  have viaFlat : ∀ (v : MacroVertex) (word : ℕ → Word), (∀ b ∈ v.2.flatMap (portWord word), b.1 ∈ T.oldLetters) →
      ∀ p ∈ v.2, ∀ a ∈ word p.1, a.1 ∈ T.oldLetters := by
    intro v word h p hp a ha
    obtain ⟨b,hb,hba⟩ := mem_portWord_of_mem word p ha
    rw [← hba]; exact h b (List.mem_flatMap.mpr ⟨p,hp,hb⟩)
  have flatOld : ∀ (v : MacroVertex) (word : ℕ → Word), (∀ p ∈ v.2, ∀ a ∈ word p.1, a.1 ∈ T.oldLetters) →
      ∀ b ∈ v.2.flatMap (portWord word), b.1 ∈ T.oldLetters := by
    intro v word h b hb
    obtain ⟨p,hp,hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨a,ha,hab⟩ := mem_portWord_fst word p hb'
    rw [← hab]; exact h p hp a ha
  intro v hv
  have vm : v ∈ m'.2.2 := (List.mem_filter.mp hv).1
  rw [e] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    refine viaFlat _ _ ?_
    rw [renamed u hu vm]
    exact flatOld u _ (oldPorts u hu)
  · obtain ⟨w,hw,-,old⟩ := hJ v hv
    refine viaFlat _ _ ?_
    rcases typed.2 v vm with ⟨u,hu,hl,hpw⟩ | ⟨⟨-,hrec⟩,-⟩
    · have uNP : u ∈ T.nonPhys m.2.2 := by
        refine List.mem_filter.mpr ⟨hu,?_⟩
        simp only [physNode,← hl,hw,Bool.not_false]
      show ∀ b ∈ portWords m' v, b.1 ∈ T.oldLetters
      rw [hpw]
      exact flatOld u _ (oldPorts u uNP)
    · obtain ⟨⟨-,-,tgt⟩,-⟩ := hrec _ hw
      intro b hb
      rw [← tgt] at hb
      simp only [junctionRecipe,Expr.tgt,List.mem_append] at hb
      rcases hb with hb | hb
      · exact old b hb
      · simp only [SymPlGH.NativeOwner.WordNode.dualWord,List.mem_map,List.mem_reverse] at hb
        obtain ⟨c,hc,rfl⟩ := hb
        exact old c hc

end ReplayTable

end SymPlGH.Record.Direct
