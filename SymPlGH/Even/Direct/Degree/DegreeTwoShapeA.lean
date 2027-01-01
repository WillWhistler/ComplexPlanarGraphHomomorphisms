module

public import SymPlGH.Even.Direct.Degree.DegreeTwoStepsA
public import SymPlGH.Even.Direct.Degree.DegreeTwoOppositeA
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateA
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextASeparate
public import SymPlGH.Even.Direct.Degree.DegreeTwoTyped
public import SymPlGH.Even.Direct.Bigon.BigonOldShape
public import SymPlGH.Even.Direct.WrittenLetters
public import SymPlGH.Even.Direct.StemBundleWritten
public import SymPlGH.Even.Direct.StemPassSep
public import SymPlGH.Even.Direct.WrittenPhysical

/-!
# The state after the degree-two move of case A writes the live map after the cut

Lemmas 14.8 and 14.23. After the move of case A the
replay state `tag0StateA` is a `Shape` of the live map after the cut (`tag0StateA_shape`): the written data after the
cut (`tag0WriteASwept_written`) give the nodes and the physical clause. The non-physical nodes of the new drawing are
the old nodes renamed by the contraction of the stem of `z` and the swap of the two legs, and grouping junctions on old
words (`tag0WriteASwept_oldSteps`). A renamed old node has the same words at its ports (`tag0WriteASwept_portWords`:
the contraction identifies ribbons with equal words, the swap moves strand ribbons only, and the move keeps every
ribbon of old letters below the base), so it stays a record node, natural and in normal form; the ports of a junction
read old letters since the move is a typed step (`tag0WriteASwept_typed`). The writer reads the empty word at the
length of the program before the move (`tag0WriteASwept_emptyWord`), the words appended to the program have old and
physical letters, the old ribbons keep based words (`tag0WriteASwept_based`), the record clauses carry over
(`tag0StateA_record`, `tag0StateA_history`), the new drawing is plane with the nesting record of its components, and
every old ribbon keeps a port with each flag (`tag0WriteASwept_opposite`). The face assignment of the old ribbons after
the cut is the clause of Lemma 14.23 that this theorem takes as a hypothesis on the new drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The empty word of the move of case A**: the writer reads the empty word at the length of the word program of
the drawing before the move. -/
theorem tag0WriteASwept_emptyWord (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    (T.tag0WriteASwept M hostIn legs root stem fringe d b m).1.word m.1.length = [] ∧
      m.1.length < (T.tag0WriteASwept M hostIn legs root stem fringe d b m).1.length := by
  have pre : (m.1 ++ [WordNode.empty]) <+: (T.tag0WriteASwept M hostIn legs root stem fringe d b m).1 := by
    simp only [tag0WriteASwept, tag0WriteA, degreeTwoWrite, connectWrite, clearFuse, passOpt, passStep, clearOpt,
      clearStep, bundleChainStep, permCopy, Macro.replaceRegion, Macro.mergeRegion, Macro.rename, Macro.extendWords,
      Macro.withCross]
    split_ifs <;> simp [List.append_assoc]
  obtain ⟨more,e⟩ := pre
  have lt : m.1.length < (m.1 ++ [WordNode.empty]).length := by simp
  refine ⟨?_,?_⟩
  · rw [← e,WordProgram.word_append _ _ lt]
    exact WordProgram.word_snoc_empty m.1
  · rw [← e,List.length_append]
    omega

/-- **The move of case A keeps the based words of the old ribbons** (Section 14): a kept ribbon keeps its
word; a renamed old ribbon of a passed leaf reads the word of that old ribbon; the bundles of the pass and of the two
clearings read the concatenated words of the crossings of the path and of the chains, whose ribbons carry based words;
the new legs carry a strand letter. -/
theorem tag0WriteASwept_based (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (based : T.OldBased m) :
    T.OldBased (T.tag0WriteASwept M hostIn legs root stem fringe d b m) := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  obtain ⟨words,ysPass,bPass⟩ := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) b hb
  have oldsEq := tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set fs := tag0PathA M hostIn stem fringe d with hfs
  -- the old ribbons of the passed leaves are ribbons of old letters of the drawing
  have leafIn : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst ∧ ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters := by
    intro e he
    rw [oldsEq,List.flatMap_append] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      exact ⟨W.fringe_names dxB e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩),W.leafOld_old dxB e he⟩
    · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      exact ⟨W.fringe_names dzB e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩),W.leafOld_old dzB e he⟩
  have crossPath : PathChain T.letterPath 1 (crossWord (macroWord m) (pathCrossings fs)) :=
    pathChain_crossWord _ _ _ fun x hx => by
      have hx' := (pathCrossings_perm fs).subset hx
      exact based x (leafIn x hx').1 (leafIn x hx').2
  -- the `Y` ribbons of the stems carry based words
  have chainBased : ∀ i ∈ M.blackDarts, ∀ y ∈ chainYs (stem i), PathChain T.letterPath 1 (macroWord m y) := by
    intro i hi y hy
    obtain ⟨l,hl,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨wl,-,pc⟩ := (W.chains i hi).2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact pc
    · rw [wl]; exact pc
  intro e he hold
  rcases words e he with ⟨hm,hw⟩ | hF
  · rw [hw] at hold ⊢; exact based e hm hold
  rcases hF with ⟨-,⟨e',he',-,hw⟩ | ⟨-,hw⟩ | ⟨-,-,hw⟩ | ⟨-,-,hw⟩⟩ | ⟨hw,-⟩
  · rw [hw]; exact based e' (leafIn e' he').1 (leafIn e' he').2
  · rw [hw]; exact crossPath
  · rw [hw]
    refine pathChain_crossWord _ _ _ fun y hy => ?_
    have hy' := chainCross_ys _ y hy
    rw [chainYs_passLinks_eq] at hy'
    rcases List.mem_append.mp hy' with hy' | hy'
    · rw [ysPass y hy']; exact chainBased dx dxB y hy'
    · by_cases hf : fs = []
      · simp [hf] at hy'
      · simp only [hf,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hy'
        rcases hy' with rfl | rfl
        · rw [bPass hf 1 (Or.inl rfl)]; exact crossPath
        · rw [bPass hf 2 (Or.inr rfl)]; exact crossPath
  · rw [hw]
    exact pathChain_crossWord _ _ _ fun y hy => chainBased dx' dx'B y (chainCross_ys _ y hy)
  · rw [hw] at hold
    exact absurd (hold _ (List.mem_singleton_self _)) (T.strand_notOld _)

/-- **The port words of the old nodes after the move of case A** (Section 14): a node of the drawing whose ports read
old letters, renamed by the contraction of the stem of `z` and the swap of the leg of the corner of `x` after the pass
with the leg of `x'`, has the same words at its ports in the new drawing: the contraction identifies ribbons with equal
words, the swap moves strand ribbons only, and the move keeps every ribbon of old letters below the base. -/
theorem tag0WriteASwept_portWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (u : MacroVertex) (hu : u ∈ m.2.2)
    (oldPorts : ∀ p ∈ u.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (hv : renameNode (Equiv.swap (tag0LegA M hostIn root stem fringe d b)
        (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))) ∘
      mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d)))) u ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.2) :
    (renameNode (Equiv.swap (tag0LegA M hostIn root stem fringe d b)
        (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))) ∘
      mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d)))) u).2.flatMap
        (portWord (macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m))) =
      u.2.flatMap (portWord (macroWord m)) := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  have wf' := (T.tag0WriteASwept_value_full M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb).2.1
  obtain ⟨words,-,-⟩ := T.tag0WriteASwept_words M m hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) b hb
  obtain ⟨-,in₂⟩ := clearNames_props b 2 _ (W.rotateAt_tail_ne_nil dxB h₁)
  obtain ⟨-,in₃⟩ := clearNames_props b 3 _ (W.rotateAt_tail_ne_nil dx'B h₂)
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set pairs := stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz) with hpairs
  set ℓ := tag0LegA M hostIn root stem fringe d b with hℓ
  set ℓ' := linkEnd (root dx') (stem dx') with hℓ'
  set m' := T.tag0WriteASwept M hostIn legs root stem fringe d b m with hm'
  have pairsSame : ∀ q ∈ pairs, macroWord m q.1 = macroWord m q.2 := by
    intro q hq
    simp only [hpairs,stemPairs,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' dz dzB).trans (W.hostWord dz dzB).symm
    · exact ((W.chains dz dzB).2 l hl).1.symm
  refine portWords_rename _ m m' u fun p hp => ?_
  have pIn := wf'.ports _ hv ((Equiv.swap ℓ ℓ' ∘ mergeRename pairs) p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  simp only [Function.comp_apply] at pIn ⊢
  -- a ribbon with the word of the port carries no strand letter
  have strandOut : ∀ x, macroWord m x = macroWord m p.1 → ∀ t, macroWord m x ≠ [(T.L.strand t,false)] :=
    fun x hx t h => T.strand_notOld t (oldPorts p hp (T.L.strand t,false)
      (by rw [← hx,h]; exact List.mem_singleton_self _))
  have wx : macroWord m (mergeRename pairs p.1) = macroWord m p.1 := macroWord_mergeRename _ _ pairsSame p.1
  have xIn : mergeRename pairs p.1 ∈ m.2.1.map Prod.fst := by
    rcases mergeRename_mem pairs p.1 with h | ⟨q,hq,e2,e1⟩
    · rw [h]; exact W.wf.ports u hu p hp
    · rw [e1]
      simp only [hpairs,stemPairs,List.mem_cons,List.mem_map] at hq
      rcases hq with rfl | ⟨l,hl,rfl⟩
      · exfalso
        have hw : macroWord m p.1 = [(T.L.host,false)] := by rw [← e2]; exact W.hostWord dz dzB
        exact T.host_not_old (oldPorts p hp (T.L.host,false) (by rw [hw]; exact List.mem_singleton_self _))
      · exact W.stemNames dzB l.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
  generalize mergeRename pairs p.1 = x at pIn wx xIn ⊢
  have xlt := hb x xIn
  have nℓ' : x ≠ ℓ' := fun e => strandOut x wx (M.shore dx') (by rw [e,hℓ',W.ends dx' dx'B]; exact W.legWord T dx'B)
  have nℓ : x ≠ ℓ := by
    intro e
    rw [hℓ,tag0LegA,linkEnd_passLinks] at e
    split_ifs at e
    · exact strandOut x wx (M.shore dx) (by rw [e,W.ends dx dxB]; exact W.legWord T dxB)
    · have := sweepName_ge b 0 0; omega
  rw [Equiv.swap_apply_of_ne_of_ne nℓ nℓ'] at pIn ⊢
  have xIn' : x ∈ m'.2.1.map Prod.fst := by simpa [Macro.ribbonNames] using pIn
  rcases words x xIn' with ⟨-,hw⟩ | hF
  · rw [hw,wx]
  · exfalso
    rcases hF with ⟨hbx,-⟩ | ⟨-,h⟩
    · omega
    · rcases h with h | h | h | h
      · have := sweepName_ge b 0 0; omega
      · obtain ⟨j,hj⟩ := in₂ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        have := sweepName_ge b 2 j; omega
      · obtain ⟨j,hj⟩ := in₃ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        have := sweepName_ge b 3 j; omega
      · exact nℓ' h

/-- **The old clauses after the move of case A** (for Lemma 14.13): every old node after the move is a node of
the record of the new drawing, natural when it is an old coupon, in normal form when it is an owner, and its ports read
ribbons of old letters. The old nodes after the move are the old nodes renamed, which keep the words at their ports, and
grouping junctions on old words, whose ports read old letters since the move is a typed step. -/
theorem tag0WriteASwept_oldClauses (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.freshBase s.1,
      T.RecordNode (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1) v ∧
      ((∃ l, v.1 = .inl l) → T.NaturalNode (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1) v ∨
        T.VacuumNode v) ∧
      (∀ recipe, v.1 = .inr recipe →
        T.OwnerForm (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).1 recipe) ∧
      ∀ p ∈ v.2, ∀ a ∈ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1) p.1,
        a.1 ∈ T.oldLetters := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have uIn : ∀ u ∈ old, u ∈ s.1.2.2 := fun u hu => shape.nodes.symm.subset (List.mem_append_right _ hu)
  have within : ∀ u ∈ old, ∀ recipe, u.1 = .inr recipe → recipe.Within s.1.1.length := fun u hu recipe hr =>
    shape.wellFormed.recipes u (uIn u hu) recipe hr
  have W' := T.tag0WriteASwept_written M M' s.1 hostIn legs physical old root stem fringe W d z h₁ h₂ T.matesOn_old
    s.freshBase hb col' sh' step
  have vIn : ∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.freshBase s.1,
      v ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).2.2 := fun v hv =>
    W'.nodes.symm.subset (List.mem_append_right _ hv)
  clear W'
  have typed := T.tag0WriteASwept_typed allOneRoute T.allOneRoute_physicalOne M s.1 hostIn legs physical old root stem
    fringe W d z h₁ h₂ T.matesOn_old s.freshBase hb
  have e₀word := (T.tag0WriteASwept_emptyWord M hostIn legs root stem fringe d s.freshBase s.1).1
  obtain ⟨⟨J,eJ,hJ⟩,more,eP,-⟩ := T.tag0WriteASwept_oldSteps M s.1 hostIn legs physical old root stem fringe W d z h₁
    h₂ T.matesOn_old s.freshBase hb
  have ports := fun u (hu : u ∈ old) hv => T.tag0WriteASwept_portWords M s.1 hostIn legs physical old root stem fringe
    W d z h₁ h₂ T.matesOn_old s.freshBase hb u (uIn u hu) (shape.oldPorts u hu) hv
  -- the old nodes after the move are non-physical: the old nodes renamed and the junctions
  have oldNP' : ∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.freshBase s.1, T.physNode v = false := by
    intro v hv
    simp only [oldA,List.mem_map] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    rw [T.physNode_rename]
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      rw [T.physNode_rename]; exact oldNP u hu
    · simp only [junctionsA,List.mem_append] at hw
      rcases hw with (hw | hw) | hw <;> split_ifs at hw <;>
        simp only [List.not_mem_nil,List.mem_cons,or_false] at hw <;> rcases hw with rfl | rfl <;> rfl
  revert vIn typed e₀word eJ hJ eP ports
  generalize T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1 = m'
  intro vIn typed e₀word eJ hJ eP ports
  revert eJ ports
  generalize (⇑(Equiv.swap (tag0LegA M hostIn root stem fringe d s.freshBase)
      (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))))) ∘
    mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d)))) = ρ
  intro eJ ports
  have ext : ∃ more : WordProgram, m'.1 = s.1.1 ++ more := ⟨more,eP⟩
  -- so they are the old nodes renamed or junctions on old words
  have cls : ∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.freshBase s.1,
      (∃ u ∈ old, v = renameNode ρ u) ∨ T.OldJunction s.1.1.length m' v := by
    intro v hv
    have vn : v ∈ T.nonPhys m'.2.2 := List.mem_filter.mpr ⟨vIn v hv,by simp [oldNP' v hv]⟩
    rw [eJ] at vn
    rcases List.mem_append.mp vn with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨u,(T.nonPhys_written W oldNP).subset hu,rfl⟩
    · exact Or.inr (hJ v h)
  intro v hv
  rcases cls v hv with ⟨u,hu,rfl⟩ | ⟨w,hrec,-,wold⟩
  · have pw := ports u hu (vIn _ hv)
    refine ⟨?_,?_,?_,oldPorts_of_portWords T.oldLetters u _ _ _ pw (shape.oldPorts u hu)⟩
    · rcases T.recordNode_of_extends ext (within u hu) (shape.oldNodes u hu) with ⟨l,hl,e⟩ | ⟨recipe,e,labels,words⟩
      · exact Or.inl ⟨l,hl,by simpa [renameNode] using e⟩
      · exact Or.inr ⟨recipe,by simpa [renameNode] using e,labels,words⟩
    · intro hl
      have hl' : ∃ l, u.1 = .inl l := by simpa [renameNode] using hl
      obtain ⟨l,el⟩ := hl'
      rcases shape.oldNatural u hu ⟨l,el⟩ with nat | ⟨sh,l',hl',e'⟩
      swap
      · exact Or.inr ⟨sh,l',hl',e'⟩
      refine Or.inl ?_
      intro n h hp
      have := nat n h hp
      unfold nodeState at this ⊢
      have el' : (renameNode ρ u).1 = .inl l := by simpa [renameNode] using el
      rw [el'] at ⊢; rw [el] at this
      simp only at this ⊢
      rw [pw]
      exact this
    · intro recipe hr
      have hr' : u.1 = .inr recipe := by simpa [renameNode] using hr
      rw [eP]
      exact ownerForm_append T _ _ recipe (within u hu recipe hr') (shape.normalForm u hu recipe hr')
  · refine ⟨Or.inr ⟨junctionRecipe s.1.1.length w,hrec,by simp [junctionRecipe,Expr.labels],
      fun w' hw' a ha => Or.inl ?_⟩,fun ⟨l,el⟩ => (by rw [hrec] at el; cases el),fun recipe hr => ?_,
      T.junction_oldPorts allOneRoute W.wf typed (vIn v hv) hrec le_rfl wold⟩
    · simp [junctionRecipe,Expr.addresses] at hw'
      rcases hw' with rfl | rfl
      · rw [e₀word] at ha; exact absurd ha List.not_mem_nil
      · exact wold a ha
    · rw [hrec] at hr
      cases hr
      exact (T.junctionRecipe_normalForm m'.1 _ _ e₀word wold).ownerForm

/-- **The state after the move of case A writes the live map after the cut** (Section 14).
The face assignment after the cut is a hypothesis on the new drawing. -/
theorem tag0StateA_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).ribbonNames,
        (∃ a ∈ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1) e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.freshBase s.1, ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeA M hostIn stem fringe d s.freshBase i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stemA M hostIn legs root stem fringe d s.freshBase i,
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    Shape T entrance M' (T.tag0StateA M hostIn legs root stem fringe d s) (hostInA M hostIn stem fringe d)
      (legsA M hostIn legs root stem fringe d s.freshBase) [] (T.physicalA M M' hostIn legs root stem fringe d
          s.freshBase)
      (T.oldA M hostIn legs root stem fringe old d s.freshBase s.1) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have W' := T.tag0WriteASwept_written M M' s.1 hostIn legs physical old root stem fringe W d z h₁ h₂ T.matesOn_old
    s.freshBase hb col' sh' step
  have V := T.tag0WriteASwept_value_full M s.1 hostIn legs physical old root stem fringe W d z h₁ h₂ T.matesOn_old
    s.freshBase hb
  obtain ⟨wiring,names⟩ := T.tag0StateA_record M hostIn legs physical old root stem fringe d z s W h₁ h₂ shape.wiring
  have history := T.tag0StateA_history entrance M s hostIn legs physical old root stem fringe shape W d z h₁ h₂
  have opposite := T.tag0WriteASwept_opposite M s.1 hostIn legs physical old root stem fringe W d z h₁ h₂
    T.matesOn_old s.freshBase hb fun e he ho => shape.opposite e (by simpa [Macro.ribbonNames] using he) ho
  have based := T.tag0WriteASwept_based M s.1 hostIn legs physical old root stem fringe W d z h₁ h₂ s.freshBase hb
    fun e he ho => shape.oldBased e (by simpa [Macro.ribbonNames] using he) ho
  have oldC := T.tag0WriteASwept_oldClauses entrance M M' s hostIn legs physical old root stem fringe shape W d z h₁ h₂
    col' sh' step
  obtain ⟨-,more,eP,ok⟩ := T.tag0WriteASwept_oldSteps M s.1 hostIn legs physical old root stem fringe W d z h₁ h₂
    T.matesOn_old s.freshBase hb
  have d1 : (T.tag0StateA M hostIn legs root stem fringe d s).1 =
      T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1 := by
    simp only [tag0StateA,MacroState.afterMove]
  have dn : (T.tag0StateA M hostIn legs root stem fringe d s).nesting =
      (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).nestingOf := by
    simp only [tag0StateA,MacroState.afterMove,MacroState.nesting]
  have dp : (T.tag0StateA M hostIn legs root stem fringe d s).probes = s.probes := by
    simp only [tag0StateA,MacroState.afterMove,MacroState.probes]
  refine { wellFormed := V.2.1
           plane := by rw [dn,d1]; exact Macro.isPlaneDrawing_nestingOf _ (V.2.2 shape.plane.planar)
           nodes := W'.nodes
           legWord := fun i hi => by rw [d1,W'.legWord T hi]; simp [LiveMap.letter,PhysicalLabels.strand]
           hostWord := W'.hostWord
           oldNodes := fun v hv => (oldC v hv).1
           oldNatural := fun v hv => (oldC v hv).2.1
           normalForm := fun v hv => (oldC v hv).2.2.1
           letters := W'.letters T fun v hv => (oldC v hv).2.2.2
           oldPorts := fun v hv => (oldC v hv).2.2.2
           oldBased := fun e he ho => based e (by simpa [Macro.ribbonNames,d1] using he) ho
           entranceNames := fun e he => names e (shape.entranceNames e he)
           probes := ?_
           probesWithin := fun p hp => by
             rw [dp] at hp
             rw [d1,eP,List.length_append]
             exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
           wiring := wiring
           strands := startsNamed_of_record shape.strands rfl names
           opposite := fun e he ho => opposite e (by simpa [Macro.ribbonNames,d1] using he) ho
           history := history
           physicalClause := W'.physicalClause faces }
  -- the island probes read the old program or new words of old and physical letters
  intro p hp
  rw [dp] at hp
  obtain ⟨labels,words⟩ := shape.probes p hp
  refine ⟨labels,fun w hw a ha => ?_⟩
  rw [d1,eP] at ha
  by_cases hlt : w < s.1.1.length
  · rw [WordProgram.word_append _ _ hlt] at ha
    exact words w hw a ha
  · exact word_append_letters s.1.1 more T.LetterOK ok w (by omega) a ha

end ReplayTable

end SymPlGH.Record.Direct
