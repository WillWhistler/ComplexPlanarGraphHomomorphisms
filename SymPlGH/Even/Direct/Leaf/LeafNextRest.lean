module

public import SymPlGH.Even.Direct.Leaf.LeafNextKeep
public import SymPlGH.Even.Direct.Bigon.BigonSlidEnd

/-!
# The material away from the black leaf petal keeps its words

See Section 14. The stem of a black dart other than `d`, `e` and `ay`
(`tag2_restWord`), the fringe leaves of a black dart other than `d` and `e` (`tag2_leafWord`, `tag2_leafHostOut`) and
the host ribbon written by the corner of a black dart other than `d`, `e` and `ay` (`tag2_hostRestWord`) keep their
names and their words through the black leaf petal: their nodes are other nodes of the sweep
(`tag2Prepare_restPhys`), the ribbons are none of the ribbons that the preparation rewrites (`shape_separation`), and
the renaming along the sweep fixes them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A port below the base of a node of the material away from the black leaf petal keeps its word through the
writer** when the preparation keeps it (Lemma 14.9): the node is among the other nodes of the sweep and the renaming
along the sweep fixes the port. -/
theorem tag2_restPortWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (v : MacroVertex) (hv : v ∈ blackLeafRest T M hostIn legs [] root stem fringe d) (p : ℕ × Bool) (hp : p ∈ v.2)
    (h₈ : macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 = macroWord m p.1) :
    p.1 ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) p.1 = macroWord m p.1 := by
  have hry := W.tag2_hry bl hub
  have restIn : v ∈ m.2.2 := by
    have L := (blackLeaf_layout T m hostIn legs physical old root stem fringe W d bl hub).2
    rw [T.blackLeafRest_old] at L
    refine L.symm.subset ?_
    simp only [List.mem_cons,List.mem_append,hv,true_or,or_true]
  have lt : p.1 < b := hb _ (W.wf.ports v restIn p hp)
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have rp := T.tag2Prepare_restPhys M m hostIn legs physical old root stem fringe W d bl hub b hb hry oldNP X St
  have vPrep : v ∈ T.tag2PrepRest M hostIn legs root stem fringe d b := by
    unfold tag2PrepRest
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv))
  have vX : v ∈ X := (List.mem_filter.mp (rp.symm.subset vPrep)).1
  have k := T.tag2WriteHub_keepX M m hostIn legs physical old root stem fringe W d bl hub b hb mates X St v vX p hp
    (tag2_rename_below M fringe hostIn legs root stem d b _ lt)
    (fun h => by have := sweepName_ge b 0 4; omega) (fun h => by have := sweepName_ge b 1 2; omega)
  exact ⟨k.1,k.2.trans h₈⟩

/-- **The stem of a dart away from the black leaf petal keeps its words** (Lemma 14.9): for a black dart other than
`d`, `e` and `ay`, every leg and every `Y` ribbon of its stem is a ribbon of the written drawing with the word it had in
the state. -/
theorem tag2_restWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) (oay : o ≠ M.rot (M.rot (M.face d))) :
    ∀ x ∈ linkLegs (root o) (stem o) ++ chainYs (stem o),
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x = macroWord m x := by
  intro x hx
  obtain ⟨-,inB,-,vde,-,-,-,-,-,only⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have xIn : x ∈ m.2.1.map Prod.fst := (W.stem_in oB).1 x hx
  -- the ribbons of the stem of `o` are in the slot `(0,o)` or old ribbons of `o`
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ shapeSlots M := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (0,o) → x ∉ shapePiece M root stem fringe (k,j) := by
    intro k j hk hj ne hxk
    rcases List.mem_append.mp hx with h | h
    · exact slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 0 o (by omega) oB) ne hxk h
    · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩)
        (List.mem_flatMap.mpr ⟨o,oB,List.mem_append_left _ h⟩)
  have legApart : ∀ j, j ∈ M.blackDarts → j ≠ o → x ∉ linkLegs (root j) (stem j) := fun j hj hjo h =>
    apart 0 j (by omega) hj (fun e => hjo (congrArg Prod.snd e)) h
  have hostApart : ∀ j, j ∈ M.blackDarts → x ≠ hostName (M.name j) := fun j hj e =>
    apart 1 j (by omega) hj (fun h => by simp at h) (by
      show x ∈ hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut
      rw [e]; exact List.mem_cons_self)
  have nPath : x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hostApart d dB h
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (fun e => by simp at e) (by
          show x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut
          exact List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (fun e => by simp at e) h
  have vod : M.vertex o ≠ M.vertex d := by
    intro h
    have : o ∈ M.blackDarts.filter fun i => M.vertex i = M.vertex d := List.mem_filter.mpr ⟨oB,by simpa using h⟩
    rw [only] at this
    exact od (List.mem_singleton.mp this)
  have nY : x ∉ chainYs (stem d) := by
    intro hY
    rcases List.mem_append.mp hx with h | h
    · exact sepG x (List.mem_flatMap.mpr ⟨(0,o),slotIn 0 o (by omega) oB,h⟩)
        (List.mem_flatMap.mpr ⟨d,dB,List.mem_append_left _ hY⟩)
    · exact W.stemsApart o oB d dB vod x (by simpa [chainYs] using h) (by simpa [chainYs] using hY)
  have k₈ := T.tag2Prepare_keepWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates x xIn nPath
    (legApart d dB (Ne.symm od)) nY (legApart _ eB (Ne.symm oe)) (legApart _ ayB (Ne.symm oay))
  -- the node of the stem of `o` that reads `x` is in the material away from the move
  have oNot : decide (o ∉ [d,M.face d,M.rot (M.rot (M.face d))]) = true := by simp [od,oe,oay]
  obtain ⟨v,hv,p,hp,px⟩ : ∃ v ∈ blackLeafRest T M hostIn legs [] root stem fringe d, ∃ p ∈ v.2, p.1 = x := by
    by_cases hs : stem o = []
    · have hx' : x = root o := by
        rw [hs] at hx; simpa [linkLegs,chainYs] using hx
      have hend := W.ends o oB
      rw [hs] at hend
      have hv : M.cornerOf T.L hostIn o ∈ blackLeafRest T M hostIn legs [] root stem fringe d := by
        unfold blackLeafRest
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,oNot⟩)))))
      refine ⟨_,hv,(legName (M.name o),false),by simp [LiveMap.cornerOf,cornerNode],?_⟩
      rw [hx']; exact hend.symm
    · have hp : x ∈ portList (linkNodes (T.strip (M.shore o)) (root o) (stem o)) := by
        rcases List.mem_append.mp hx with h | h
        · exact linkLegs_mem_portList _ _ _ hs x h
        · exact chainYs_mem_portList _ _ _ x h
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      have hv' : v ∈ blackLeafRest T M hostIn legs [] root stem fringe d := by
        unfold blackLeafRest
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨o,List.mem_filter.mpr ⟨oB,oNot⟩,List.mem_append_left _ hv⟩))
      exact ⟨v,hv',p,hp',rfl⟩
  have r := T.tag2_restPortWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP v hv p hp
    (by rw [px]; exact k₈.2)
  rw [px] at r
  exact r

/-- The nodes of a fringe leaf of a black dart other than `d` and `e` lie in the material away from the black leaf
petal. -/
theorem tag2_leafRest (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d)
    (f : FringeLeaf) (hf : f ∈ fringe o) :
    ∀ v ∈ FringeLeaf.nodes T f, v ∈ blackLeafRest T M hostIn legs [] root stem fringe d := by
  intro v hv
  unfold blackLeafRest
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · rw [h₂] at hf
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨f,hf,hv⟩))))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o,List.mem_filter.mpr ⟨oB,by
      simp [od,oe,h₂]⟩,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩)⟩))

/-- **The ribbons of a fringe leaf of a dart other than `d` and `e` keep their words** through the black leaf petal
(Lemma 14.9): its input, the legs of its chain, the `Y` ribbons of its strips and its outgoing host
ribbon are ribbons of
the written drawing with the words they had in the state. -/
theorem tag2_leafWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) :
    ∀ f ∈ fringe o, ∀ x ∈ f.hostOut :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links),
      x ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) x = macroWord m x := by
  intro f hf x hx
  obtain ⟨-,inB,-,-,-,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have xR : x ∈ leafRibbons f := by
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  have xIn : x ∈ m.2.1.map Prod.fst := W.fringe_names oB x (List.mem_flatMap.mpr ⟨f,hf,xR⟩)
  -- the ribbons of the leaf are in the slots `(1,o)`, `(2,o)` or old ribbons of `o`
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ shapeSlots M := fun k j hk hj => mem_shapeSlots M k j hk hj
  have oldOf : ∀ y ∈ leafOld f, y ∈ M.blackDarts.flatMap (shapeOld stem fringe) := fun y hy =>
    List.mem_flatMap.mpr ⟨o,oB,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have apart : ∀ k j, k < 3 → j ∈ M.blackDarts → j ≠ o → x ∉ shapePiece M root stem fringe (k,j) := by
    intro k j hk hj ne hxk
    rcases List.mem_cons.mp hx with h | h
    · rw [h] at hxk
      exact slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 1 o (by omega) oB) (fun e => ne (congrArg Prod.snd e))
        hxk (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    rcases List.mem_cons.mp h with h | h
    · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩) (oldOf x (by rw [h]; exact List.mem_cons_self))
    · rcases List.mem_append.mp h with h | h
      · exact slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 2 o (by omega) oB) (fun e => ne (congrArg Prod.snd e))
          hxk (List.mem_flatMap.mpr ⟨f,hf,h⟩)
      · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩) (oldOf x (List.mem_cons_of_mem _ h))
  have legSlot : x ∉ (M.blackDarts.flatMap fun j => linkLegs (root j) (stem j)) := by
    intro h
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hx with h' | h'
    · rw [h'] at h
      exact slot_apart _ _ ndG (slotIn 0 j (by omega) hj) (slotIn 1 o (by omega) oB) (by simp) h
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    rcases List.mem_cons.mp h' with h' | h'
    · exact sepG x (List.mem_flatMap.mpr ⟨(0,j),slotIn 0 j (by omega) hj,h⟩)
        (oldOf x (by rw [h']; exact List.mem_cons_self))
    · rcases List.mem_append.mp h' with h' | h'
      · exact slot_apart _ _ ndG (slotIn 0 j (by omega) hj) (slotIn 2 o (by omega) oB) (by simp) h
          (List.mem_flatMap.mpr ⟨f,hf,h'⟩)
      · exact sepG x (List.mem_flatMap.mpr ⟨(0,j),slotIn 0 j (by omega) hj,h⟩) (oldOf x (List.mem_cons_of_mem _ h'))
  have legApart : ∀ j, j ∈ M.blackDarts → x ∉ linkLegs (root j) (stem j) := fun j hj h =>
    legSlot (List.mem_flatMap.mpr ⟨j,hj,h⟩)
  have nPath : x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact apart 1 d (by omega) dB (Ne.symm od) (by
        show x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut
        rw [h]; exact List.mem_cons_self)
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (Ne.symm od) (List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (Ne.symm od) h
  have nY : x ∉ chainYs (stem d) := by
    intro hY
    rcases List.mem_cons.mp hx with h | h
    · rw [h] at hY
      exact sepG _ (List.mem_flatMap.mpr ⟨(1,o),slotIn 1 o (by omega) oB,List.mem_cons_of_mem _
        (List.mem_map_of_mem hf)⟩) (List.mem_flatMap.mpr ⟨d,dB,List.mem_append_left _ hY⟩)
    rcases List.mem_cons.mp h with h | h
    · exact W.stemOld d dB o oB f hf x (by simpa [chainYs] using hY) (by rw [h]; exact List.mem_cons_self)
    · rcases List.mem_append.mp h with h | h
      · exact sepG x (List.mem_flatMap.mpr ⟨(2,o),slotIn 2 o (by omega) oB,List.mem_flatMap.mpr ⟨f,hf,h⟩⟩)
          (List.mem_flatMap.mpr ⟨d,dB,List.mem_append_left _ hY⟩)
      · exact W.stemOld d dB o oB f hf x (by simpa [chainYs] using hY)
          (List.mem_cons_of_mem _ (by simpa [chainYs] using h))
  have k₈ := T.tag2Prepare_keepWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates x xIn nPath
    (legApart d dB) nY (legApart _ eB) (legApart _ ayB)
  -- the node of the leaf reading `x` is in the material away from the move
  obtain ⟨v,hv,p,hp,px⟩ : ∃ v ∈ FringeLeaf.nodes T f, ∃ p ∈ v.2, p.1 = x := by
    rcases List.mem_cons.mp hx with h | h
    · obtain ⟨-,⟨v,hv,p,hp,e⟩⟩ := T.leaf_hostPorts f
      exact ⟨v,hv,p,hp,e.trans h.symm⟩
    · exact T.leaf_port_of_mem f x h
  have r := T.tag2_restPortWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP v
    (T.tag2_leafRest M hostIn legs root stem fringe d o oB od oe f hf v hv) p hp (by rw [px]; exact k₈.2)
  rw [px] at r
  exact r

/-- **The host ribbon written by the corner of a dart away from the black leaf petal keeps its word** (Lemma 14.9). -/
theorem tag2_hostRestWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d) (oay : o ≠ M.rot (M.rot (M.face d))) :
    hostName (M.name o) ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) (hostName (M.name o)) =
        macroWord m (hostName (M.name o)) := by
  obtain ⟨-,inB,-,-,-,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set x := hostName (M.name o) with hx
  have xIn : x ∈ m.2.1.map Prod.fst := (W.names_of_black T oB).2
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ shapeSlots M := fun k j hk hj => mem_shapeSlots M k j hk hj
  have xS : x ∈ shapePiece M root stem fringe (1,o) := List.mem_cons_self
  have apart : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (1,o) → x ∉ shapePiece M root stem fringe (k,j) :=
    fun k j hk hj ne hxk => slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 1 o (by omega) oB) ne hxk xS
  have legApart : ∀ j, j ∈ M.blackDarts → x ∉ linkLegs (root j) (stem j) := fun j hj h =>
    apart 0 j (by omega) hj (by simp) h
  have nPath : x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact apart 1 d (by omega) dB (fun e => od (congrArg Prod.snd e).symm) (by
        show x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut
        rw [h]; exact List.mem_cons_self)
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (fun e => od (congrArg Prod.snd e).symm) (List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (by simp) h
  have nY : x ∉ chainYs (stem d) := fun hY =>
    sepG x (List.mem_flatMap.mpr ⟨(1,o),slotIn 1 o (by omega) oB,xS⟩)
      (List.mem_flatMap.mpr ⟨d,dB,List.mem_append_left _ hY⟩)
  have k₈ := T.tag2Prepare_keepWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates x xIn nPath
    (legApart d dB) nY (legApart _ eB) (legApart _ ayB)
  have oNot : decide (o ∉ [d,M.face d,M.rot (M.rot (M.face d))]) = true := by simp [od,oe,oay]
  have hv : M.cornerOf T.L hostIn o ∈ blackLeafRest T M hostIn legs [] root stem fringe d := by
    unfold blackLeafRest
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,oNot⟩)))))
  exact T.tag2_restPortWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP _ hv
    (x,false) (by simp [LiveMap.cornerOf,cornerNode,hx]) k₈.2

end ReplayTable

end SymPlGH.Record.Direct
