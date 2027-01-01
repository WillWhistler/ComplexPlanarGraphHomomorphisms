module

public import SymPlGH.Even.Direct.White.WhitePetalNextChains

/-!
# The fringe leaves and host ribbons after the move of a white leaf petal

See Section 14. A shifted passed leaf is a passed leaf with its old
ribbons renamed by the pass and its host ribbons shifted (`shifted4_mem`); it carries the words of the passed leaf
(`chainWords_renameYs`). So, in any drawing that keeps the words of the material after the move, the fringe leaves
after the move carry their words (`leaves4`), and the host ribbons written by the corners and by the fringe leaves the
host letter (`host_word4`, `host_out_word4`), the leaves `ext` given with their words.

* `chainWords_renameYs`, `ReplayTable.shifted4_mem`, `ReplayTable.leaves4`, `ReplayTable.host_word4`,
  `ReplayTable.host_out_word4`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A chain of strips with its `Y` ribbons renamed carries the words of the chain when the legs keep their words and
the renamed `Y` ribbons carry the words of the old ones. -/
theorem chainWords_renameYs {word word' : ℕ → Word} {old : List ℕ} {path : ℕ → ℕ × ℕ} {x r : ℕ}
    {links : List StripLink} (σ : ℕ → ℕ) (hlegs : ∀ e ∈ linkLegs r links, word' e = word e)
    (hys : ∀ l ∈ links, word' (σ l.1) = word l.1 ∧ word' (σ l.2.1) = word l.2.1)
    (cw : ChainWords word old path x r links) :
    ChainWords word' old path x r (links.map fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2)) := by
  refine ⟨fun e he => ?_,fun l hl => ?_⟩
  · rw [linkLegs_rename] at he; rw [hlegs e he]; exact cw.1 e he
  · obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
    obtain ⟨c₁,c₂,c₃⟩ := cw.2 l₀ hl₀
    obtain ⟨h₁,h₂⟩ := hys l₀ hl₀
    simp only
    rw [h₁,h₂]
    exact ⟨c₁,c₂,c₃⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A shifted passed leaf is a passed leaf renamed by the pass**, its host ribbons shifted. -/
theorem shifted4_mem (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d base : ℕ) (f' : FringeLeaf) (hf' : f' ∈ shifted4 M hostIn stem fringe d base) :
    ∃ g ∈ tag4Leaves M hostIn stem fringe d, f'.shore = g.shore ∧ f'.decoder = g.decoder ∧ f'.leg = g.leg ∧
      f'.links = g.links.map (fun l => (tag4Rename M fringe d base l.1,tag4Rename M fringe d base l.2.1,l.2.2.1,
        l.2.2.2)) ∧
      f'.input = tag4Rename M fringe d base g.input ∧
      (f'.hostOut = hostName (M.name (M.pair d)) ∨ f'.hostOut = g.hostOut) := by
  unfold shifted4 at hf'
  split_ifs at hf' with hfs
  · exact absurd hf' List.not_mem_nil
  obtain ⟨f₁,hf₁,x,y,rfl,hy⟩ := mem_shiftPath _ _ _ _ hf'
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf₁
  exact ⟨g,hg,rfl,rfl,rfl,rfl,rfl,hy⟩

/-- The shifted passed leaves are material of the loop passage. -/
theorem shifted4_nodes_mem (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) :
    ∀ f ∈ shifted4 M hostIn stem fringe d base, ∀ v ∈ FringeLeaf.nodes T f,
      v ∈ T.tag4LoopPhysical M hostIn legs root stem fringe d base := by
  intro f hf v hv
  have h : v ∈ (shifted4 M hostIn stem fringe d base).flatMap (FringeLeaf.nodes T) := List.mem_flatMap.mpr ⟨f,hf,hv⟩
  rw [T.shifted4_nodes] at h
  unfold tag4LoopPhysical petalLoopPhysical
  exact List.mem_append_left _ h

/-- A shifted passed leaf exists only at a petal that is not bare. -/
theorem shifted4_nb (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d base : ℕ) (f : FringeLeaf) (hf : f ∈ shifted4 M hostIn stem fringe d base) :
    fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [] := by
  unfold shifted4 at hf
  split_ifs at hf with hfs
  · exact absurd hf List.not_mem_nil
  · unfold tag4Leaves at hfs
    by_cases h : fringe (M.pair d) = []
    · exact Or.inr (Or.inl fun h' => hfs (by simp [h,h']))
    · exact Or.inl h

/-- **The words of the shifted passed leaves**: in any drawing that keeps the words of the swept front on their ribbons,
a shifted leaf carries the words of the passed leaf, and its outgoing host ribbon the host letter. -/
theorem shifted4_words (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (word : ℕ → Word)
    (hw : ∀ f ∈ shifted4 M hostIn stem fringe d base, ∀ e ∈ leafRibbons f,
      word e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e) :
    ∀ f ∈ shifted4 M hostIn stem fringe d base, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords word T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ word f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (word f.input) ∧
      word f.hostOut = [(T.L.host,false)] := by
  intro f hf
  have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨keep,-,-,-,-,σW⟩ := C.newWords
  obtain ⟨g,hg,sh,dec,leg,links,input,out⟩ := shifted4_mem M hostIn stem fringe d base f hf
  obtain ⟨-,wfF,-⟩ := T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase
  have hfw := hw f hf
  -- the ribbons of the shifted leaf are ribbons of the swept front
  have fIn : ∀ e ∈ leafRibbons f, e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro e he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f e he)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    have vF := T.tag4LoopPhys_mem R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
      order nb v (T.shifted4_nodes_mem M hostIn legs root stem fringe d base f hf v hv)
    simpa [Macro.ribbonNames] using wfF.ports v vF p hp'
  -- the ribbons of the passed leaf are ribbons of the drawing after the contraction
  have gNodes : ∀ v ∈ FringeLeaf.nodes T g, v ∈ (T.tag4Merged M hostIn legs root stem d m).2.2 := fun v hv =>
    C.hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))
  have gIn : ∀ e ∈ leafRibbons g, e ∈ (T.tag4Merged M hostIn legs root stem d m).2.1.map Prod.fst := by
    intro e he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T g e he)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    simpa [Macro.ribbonNames] using C.wf.ports v (gNodes v hv) p hp'
  have S := C.shapes g hg
  have legRen : linkLegs g.leg (g.links.map fun l =>
      (tag4Rename M fringe d base l.1,tag4Rename M fringe d base l.2.1,l.2.2.1,l.2.2.2)) = linkLegs g.leg g.links :=
    linkLegs_rename (tag4Rename M fringe d base) g.leg g.links
  have legsF : ∀ e ∈ linkLegs g.leg g.links, e ∈ leafRibbons f := by
    intro e he
    simp only [leafRibbons,List.mem_cons,List.mem_append]
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [leg,links,legRen]; exact he
  have legsG : ∀ e ∈ linkLegs g.leg g.links, e ∈ leafRibbons g := by
    intro e he
    simp only [leafRibbons,List.mem_cons,List.mem_append]; exact Or.inr (Or.inr (Or.inl he))
  have legW : ∀ e ∈ linkLegs g.leg g.links, word e = macroWord (T.tag4Merged M hostIn legs root stem d m) e := by
    intro e he
    rw [hfw e (legsF e he)]
    exact keep e (fIn e (legsF e he)) (gIn e (legsG e he))
  have oldG : ∀ y ∈ leafOld g, y ∈ (tag4Leaves M hostIn stem fringe d).flatMap leafOld := fun y hy =>
    List.mem_flatMap.mpr ⟨g,hg,hy⟩
  have σIn : ∀ y ∈ leafOld g, tag4Rename M fringe d base y ∈ leafRibbons f → word (tag4Rename M fringe d base y) =
      macroWord (T.tag4Merged M hostIn legs root stem d m) y := fun y hy hr => by
    rw [hfw _ hr]
    exact σW y (oldG y hy) (fIn _ hr)
  have inputF : f.input ∈ leafRibbons f := by simp [leafRibbons]
  have inputW : word f.input = macroWord (T.tag4Merged M hostIn legs root stem d m) g.input := by
    have := σIn g.input List.mem_cons_self (by rw [← input]; exact inputF)
    rw [input]; exact this
  refine ⟨by rw [dec,sh]; exact S.member,?_,?_,by rw [inputW]; exact S.oldInput,
    by rw [inputW]; exact C.inputsBased g hg,
    ?_⟩
  · rw [links]; intro l hl
    obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
    exact S.flags l₀ hl₀
  · rw [sh,leg,links]
    refine chainWords_renameYs (tag4Rename M fringe d base) legW (fun l hl => ?_) S.chain
    have hl' : (tag4Rename M fringe d base l.1,tag4Rename M fringe d base l.2.1,l.2.2.1,l.2.2.2) ∈ f.links := by
      rw [links]; exact List.mem_map_of_mem hl
    have r₁ : tag4Rename M fringe d base l.1 ∈ leafRibbons f := by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨_,hl',by simp⟩))
    have r₂ : tag4Rename M fringe d base l.2.1 ∈ leafRibbons f := by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨_,hl',by simp⟩))
    have o₁ : l.1 ∈ leafOld g := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    have o₂ : l.2.1 ∈ leafOld g := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    exact ⟨σIn _ o₁ r₁,σIn _ o₂ r₂⟩
  · have outF : f.hostOut ∈ leafRibbons f := by simp [leafRibbons]
    rw [hfw _ outF]
    rcases out with h | h
    · have hxIn : hostName (M.name (M.pair d)) ∈ (T.tag4Merged M hostIn legs root stem d m).2.1.map Prod.fst := by
        have v := C.hn.symm.subset (List.mem_append_left _ List.mem_cons_self)
        simpa [Macro.ribbonNames,cornerNode] using
          C.wf.ports _ v (hostName (M.name (M.pair d)),false) (by simp [cornerNode])
      have hF : hostName (M.name (M.pair d)) ∈
          (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
        rw [← h]; exact fIn _ outF
      rw [h]
      exact (keep _ hF hxIn).trans C.whx
    · exact (keep _ (fIn _ outF) (by rw [h]; exact gIn _ (by simp [leafRibbons]))).trans
        (by rw [h]; exact C.hostsOld g hg)

/-- The ribbons of the shifted passed leaves are ports of the material after the move. -/
theorem shifted4_ribbons (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) :
    ∀ f ∈ shifted4 M hostIn stem fringe d base, ∀ e ∈ leafRibbons f,
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
  intro f hf e he
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f e he)
  rw [portList_append]
  exact List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v,T.shifted4_nodes_mem M hostIn legs root stem fringe d base f hf v hv,hp⟩)

/-- **The fringe leaves after the move of a white petal carry their words**, in any drawing that keeps the words of the
material after the move, the leaves `ext` given with their words. -/
theorem leaves4 (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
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
    (ext : List FringeLeaf)
    (extLeaves : ∀ f ∈ ext, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord mN) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord mN f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord mN f.input)) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringe4 M hostIn stem fringe d base ext k, f.decoder ∈ T.decoders f.shore ∧
      (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord mN) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord mN f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord mN f.input) := by
  intro k hk f hf
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
  have wRest := T.tag4Rest_words R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
  have toF := hF
  have restW : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d), macroWord mN e = macroWord m e := by
    intro e he
    have he' : e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
      rw [portList_append]; exact List.mem_append_left _ he
    rw [toF e he',(wRest e he).2]
  obtain ⟨away,bLeaves⟩ := T.awayRibbons_rest M m hostIn legs physical old root stem fringe W d
  unfold fringe4 at hf
  rcases List.mem_append.mp hf with hf | hf
  · -- a leaf kept from the dart before the cut
    have inR : ∀ e ∈ leafRibbons f, e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d) := by
      by_cases h₀ : srcA M d k = M.face (M.rot d)
      · rw [h₀] at hf; exact bLeaves f hf
      · have on : srcA M d k ∉ [M.rot d,M.pair d,M.face (M.rot d)] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨odv,oa,h₀⟩
        exact (away _ oB on).2.1 f hf
    have keep : ∀ e ∈ leafRibbons f, macroWord mN e = macroWord m e := fun e he => restW e (inR e he)
    obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := W.leaves _ oB f hf
    have legsIn : ∀ e ∈ linkLegs f.leg f.links, e ∈ leafRibbons f := fun e he => by
      simp only [leafRibbons,List.mem_cons,List.mem_append]; exact Or.inr (Or.inr (Or.inl he))
    have ysIn : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := fun l hl => by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩)),Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩))⟩
    have inputIn : f.input ∈ leafRibbons f := by simp [leafRibbons]
    refine ⟨l₁,l₂,⟨fun e he => by rw [keep e (legsIn e he)]; exact l₃.1 e he,fun l hl => ?_⟩,
      by rw [keep _ inputIn]; exact l₄,by rw [keep _ inputIn]; exact l₅⟩
    rw [keep _ (ysIn l hl).1,keep _ (ysIn l hl).2]
    exact l₃.2 l hl
  · split_ifs at hf with hface
    · rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨a₁,a₂,a₃,a₄,a₅,-⟩ := T.shifted4_words R Pone M m hostIn legs physical old root stem fringe W d w hub
          mates base hbase Ob₁ order (shifted4_nb M hostIn stem fringe d base f hf) (macroWord mN)
          (fun f' hf' e he => toF e (T.shifted4_ribbons M hostIn legs root stem fringe d base f' hf' e he)) f hf
        exact ⟨a₁,a₂,a₃,a₄,a₅⟩
      · exact extLeaves f hf
    · exact absurd hf List.not_mem_nil

/-- **The host ribbons written by the corners after the move of a white petal carry the host letter.** -/
theorem host_word4 (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (mN : Macro)
    (hF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord mN e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e)
    (hbo : macroWord mN (hostName (M.name (M.face (M.rot d)))) = [(T.L.host,false)]) :
    ∀ k ∈ M'.blackDarts, macroWord mN (hostName (M'.name k)) = [(T.L.host,false)] := by
  intro k hk
  have col := W.coloured
  have sh := W.shored
  obtain ⟨klt,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
  have wRest := T.tag4Rest_words R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
  obtain ⟨away,-⟩ := T.awayRibbons_rest M m hostIn legs physical old root stem fringe W d
  have nk : M'.name k = M.name (srcA M d k) := step.name k klt
  rw [nk]
  by_cases h₀ : srcA M d k = M.face (M.rot d)
  · rw [h₀]; exact hbo
  · have on : srcA M d k ∉ [M.rot d,M.pair d,M.face (M.rot d)] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨odv,oa,h₀⟩
    have he := (away _ oB on).2.2.2
    have he' : hostName (M.name (srcA M d k)) ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
      rw [portList_append]; exact List.mem_append_left _ he
    rw [hF _ he',(wRest _ he).2]
    exact W.hostWord _ oB

/-- **The host ribbons written by the fringe leaves after the move of a white petal carry the host letter**, the leaves
`ext` given with theirs. -/
theorem host_out_word4 (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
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
    (ext : List FringeLeaf) (extOut : ∀ f ∈ ext, macroWord mN f.hostOut = [(T.L.host,false)]) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringe4 M hostIn stem fringe d base ext k,
      macroWord mN f.hostOut = [(T.L.host,false)] := by
  intro k hk f hf
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
  have wRest := T.tag4Rest_words R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
  have toF := hF
  obtain ⟨away,bLeaves⟩ := T.awayRibbons_rest M m hostIn legs physical old root stem fringe W d
  have outIn : f.hostOut ∈ leafRibbons f := by simp [leafRibbons]
  unfold fringe4 at hf
  rcases List.mem_append.mp hf with hf | hf
  · have inR : f.hostOut ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d) := by
      by_cases h₀ : srcA M d k = M.face (M.rot d)
      · rw [h₀] at hf; exact bLeaves f hf _ outIn
      · have on : srcA M d k ∉ [M.rot d,M.pair d,M.face (M.rot d)] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨odv,oa,h₀⟩
        exact (away _ oB on).2.1 f hf _ outIn
    have he' : f.hostOut ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
      rw [portList_append]; exact List.mem_append_left _ inR
    rw [toF _ he',(wRest _ inR).2]
    exact W.hostOutWord _ oB f hf
  · split_ifs at hf with hface
    · rcases List.mem_append.mp hf with hf | hf
      · exact (T.shifted4_words R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
          order (shifted4_nb M hostIn stem fringe d base f hf) (macroWord mN)
          (fun f' hf' e he => toF e (T.shifted4_ribbons M hostIn legs root stem fringe d base f' hf' e he))
          f hf).2.2.2.2.2
      · exact extOut f hf
    · exact absurd hf List.not_mem_nil

end ReplayTable

end SymPlGH.Record.Direct
