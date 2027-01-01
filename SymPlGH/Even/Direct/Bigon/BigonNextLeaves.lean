module

public import SymPlGH.Even.Direct.Bigon.BigonNextChainsBare

/-!
# The fringe leaves after the black bigon move

See Section 14. After the black bigon move every fringe leaf keeps the
structure of a fringe leaf. A leaf of a dart other than `d` and `e` is among the other nodes of the sweep; renamed along
the sweep and by the two merges, its ribbons carry the words they had (`tag1_leafWord`). A leaf slid by the sweep is
among the other nodes at the end of the sweep with the structure of a fringe leaf there (`sweep_slidShapes`); the
closing
and the two merges carry its ribbons with their words (`tag1_slidWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ribbons of a fringe leaf of a dart other than `d` and `e` keep their words** through the black bigon move
(Lemma 14.9): renamed along the sweep and by the two merges, they carry the words they had in the state. -/
theorem tag1_leafWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) :
    ∀ f ∈ fringe o, ∀ x ∈ f.input :: (linkLegs f.leg f.links ++ chainYs f.links),
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
          (tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b x)) =
        macroWord m x := by
  intro f hf x hx
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have xIn : x ∈ m.2.1.map Prod.fst := W.fringe_names oB x (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ hx⟩)
  -- the ribbons of the leaf are leaf legs of `o` or old ribbons
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ shapeSlots M := fun k j hk hj => mem_shapeSlots M k j hk hj
  have oldOf : ∀ y ∈ leafOld f, y ∈ M.blackDarts.flatMap (shapeOld stem fringe) := fun y hy =>
    List.mem_flatMap.mpr ⟨o,oB,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have apart : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (2,o) → x ∉ shapePiece M root stem fringe (k,j) := by
    intro k j hk hj ne hxk
    rcases List.mem_cons.mp hx with h | h
    · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩) (oldOf x (by rw [h]; exact List.mem_cons_self))
    · rcases List.mem_append.mp h with h | h
      · exact slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 2 o (by omega) oB) ne hxk (List.mem_flatMap.mpr ⟨f,hf,h⟩)
      · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩) (oldOf x (List.mem_cons_of_mem _ h))
  have legApart : ∀ j, j ∈ M.blackDarts → x ∉ linkLegs (root j) (stem j) := fun j hj h =>
    apart 0 j (by omega) hj (by simp) h
  have hostApart : ∀ j, j ∈ M.blackDarts → x ≠ hostName (M.name j) := fun j hj e =>
    apart 1 j (by omega) hj (by simp) (by
      show x ∈ hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut
      rw [e]; exact List.mem_cons_self)
  -- the preparation keeps it
  have nPath : x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hostApart d dB h
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (by simp) (List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (fun e => od (congrArg Prod.snd e).symm) h
  have k₈ := T.tag1Prepare_keepWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry x xIn
    nPath (legApart d dB) (legApart _ bxB) (legApart _ eB) (legApart _ ayB)
  -- the node of the leaf reading `x` is among the other nodes of the sweep
  obtain ⟨-,X,St₀⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rp := T.tag1Prepare_restPhys M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP X St₀
  obtain ⟨v,hv,p,hp,px⟩ := T.leaf_port_of_mem f x hx
  have vRest : v ∈ blackBigonRest T M hostIn legs [] root stem fringe d := by
    unfold blackBigonRest
    dsimp only
    by_cases h₁ : o = M.rotBefore (M.pair (M.face d))
    · rw [h₁] at hf
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩)))))
    by_cases h₂ : o = M.rot (M.rot (M.face d))
    · rw [h₂] at hf
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩)))))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o,List.mem_filter.mpr ⟨oB,by
        simp [od,oe,h₁,h₂]⟩,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩)⟩))
  have vPrep : v ∈ T.tag1PrepRest M hostIn legs root stem fringe d b := by
    unfold tag1PrepRest
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ vRest))))
  have vX : v ∈ X := (List.mem_filter.mp (rp.symm.subset vPrep)).1
  have kT := T.tag1Write_trackWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St₀ v vX p
      hp
  rw [px] at kT
  exact kT.2.trans k₈.2

/-- **The leaves slid by the sweep keep their structure in the written drawing** (Section 14): at the end of the
sweep a slid leaf is among the other nodes with the structure of a fringe leaf; the closing and the two merges carry its
ribbons with their words. -/
theorem tag1_slidShape (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ g ∈ tag1SlidU M hostIn legs root stem fringe d b ++ tag1SlidV M hostIn legs root stem fringe d b,
      T.LeafShape (macroWord (T.tag1Write M hostIn legs root stem fringe d b m))
          (g.renameAll (tag1Merge M hostIn legs root stem fringe d b)) ∧
        PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
          (g.renameAll (tag1Merge M hostIn legs root stem fringe d b)).input) ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
          (g.renameAll (tag1Merge M hostIn legs root stem fringe d b)).hostOut = [(T.L.host,false)] := by
  intro g hg
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨_,-,-,-,keepC,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨X',Sf,phX'⟩ := T.sweep_physNodes (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have sh := T.sweep_slidShapes (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St g hg
  have KM := T.tag1Merge_word M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  -- the nodes of the slid leaf are other nodes at the end of the sweep
  have vX' : ∀ v ∈ FringeLeaf.nodes T g, v ∈ X' := by
    intro v hv
    have h₁ : v ∈ (T.physOf X).map (renameNode (sweepTrackName (M.shore (M.face d)) b
        (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (tag1SideX M legs root stem fringe d b))) ++
        (tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) ++
        (tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) := by
      rcases List.mem_append.mp hg with hg | hg
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩))
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)
    have h₂ := phX'.symm.subset ((T.sweepPhysX_perm _ b _ 8 _ _ _ _ (T.physOf X)).symm.subset h₁)
    exact (List.mem_filter.mp h₂).1
  -- its ribbons are carried by the closing and the merges with their words
  have carriedP : ∀ v ∈ FringeLeaf.nodes T g, ∀ p ∈ v.2, ∀ e, p.1 = e →
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m) (tag1Merge M hostIn legs root stem fringe d b e) =
        macroWord (T.sweep (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (T.tag1Prepare M hostIn legs root stem fringe d b m)
          (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
          (passIn (fringe d) (hostIn d) (hostName (M.name d)))) e := by
    intro v hv p hp e pe
    have vin := vX' v hv
    have eIn := Sf.xName T v vin p hp
    have eOut := Sf.xPorts T v vin p hp
    rw [pe] at eIn eOut
    have kC := keepC e eIn (fun h => eOut (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h <;> rw [h] <;>
        simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]))
    exact (KM e kC.1).2.trans kC.2
  have carried : ∀ e ∈ g.input :: (linkLegs g.leg g.links ++ chainYs g.links),
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m) (tag1Merge M hostIn legs root stem fringe d b e) =
        macroWord (T.sweep (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (T.tag1Prepare M hostIn legs root stem fringe d b m)
          (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
          (passIn (fringe d) (hostIn d) (hostName (M.name d)))) e := fun e he => by
    obtain ⟨v,hv,p,hp,pe⟩ := T.leaf_port_of_mem g e he
    exact carriedP v hv p hp e pe
  obtain ⟨-,⟨vo,hvo,po,hpo,eo⟩⟩ := T.leaf_hostPorts g
  refine ⟨sh.1.renameAll T _ carried,?_,(carriedP vo hvo po hpo _ eo).trans sh.2.2.2⟩
  show PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
    (tag1Merge M hostIn legs root stem fringe d b g.input))
  rw [carried g.input List.mem_cons_self]
  exact sh.2.1

/-- **The fringe leaves after the black bigon move keep their structure** (Section 14). -/
theorem tag1_leaves (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringeBigon M hostIn legs root stem fringe d b k,
      f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
        (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d b m) f.input, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m) f.input) := by
  intro k hk f hf
  obtain ⟨-,oB,od,oe⟩ := blackBigon_survivor W.coloured bb step hk
  have shaped : T.LeafShape (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)) f ∧
      PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m) f.input) := by
    have hf' : f ∈ tag1Fringe M hostIn legs root stem fringe d b (srcBigon M d k) := hf
    unfold tag1Fringe at hf'
    rcases List.mem_append.mp hf' with hf' | hf'
    · rcases List.mem_append.mp hf' with hf' | hf'
      · split_ifs at hf' with h₁
        · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
          have h := T.tag1_slidShape M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry g
            (List.mem_append_right _ hg)
          exact ⟨h.1,h.2.1⟩
        · exact absurd hf' List.not_mem_nil
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
        obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := W.leaves _ oB g hg
        have same := T.tag1_leafWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP _ oB
          od oe g hg
        refine ⟨LeafShape.renameAll T ⟨l₁,l₂,l₃,l₄⟩ _ same,?_⟩
        show PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
          (tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b g.input)))
        rw [same g.input List.mem_cons_self]
        exact l₅
    · split_ifs at hf' with h₂
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
        have h := T.tag1_slidShape M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry g
          (List.mem_append_left _ hg)
        exact ⟨h.1,h.2.1⟩
      · exact absurd hf' List.not_mem_nil
  obtain ⟨⟨s₁,s₂,s₃,s₄⟩,s₅⟩ := shaped
  exact ⟨s₁,s₂,s₃,s₄,s₅⟩

end ReplayTable

end SymPlGH.Record.Direct
