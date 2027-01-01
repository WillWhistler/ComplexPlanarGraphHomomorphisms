module

public import SymPlGH.Even.Direct.Bigon.BigonNextLeaves

/-!
# The host ribbons after the black bigon move

See Section 14. After the black bigon move the host ribbon out of the corner
of
every black dart and out of every fringe leaf reads the host word (`tag1_hostWord`, `tag1_hostOutWord`). The ribbons out
of
the two bare corners are the host ribbons out of the endpoints of the sweep; the others, and those out of the leaves
that the sweep does not slide, are ports of other nodes of the sweep, carried with their words.

* `tag1Merge_low`: the two merges fix the names below the base.
* `tag1_slotKeep`: a ribbon of the physical material of a dart other than `d` keeps its word through the preparation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The two merges of the black bigon move fix the names below the base.** -/
theorem tag1Merge_low (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (x : ℕ) (hx : x < b) :
    tag1Merge M hostIn legs root stem fringe d b x = x := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbx := hb _ (W.names_of_black T bxB).2
  have img := sweepTrackName_bin_image (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (fun k' hk' h => by
      have h' : sweepName b 0 4 = sweepName b k' 1 := h
      have := (sweepName_injective b h').1; omega)
    (fun k' hk' h => by
      have h' : hostName (M.name (M.rotBefore (M.pair (M.face d)))) = sweepName b k' 1 := h
      have := sweepName_ge b k' 1; omega)
    (fun h => by
      have h' : sweepName b 0 4 = hostName (M.name (M.rotBefore (M.pair (M.face d)))) := h
      have := sweepName_ge b 0 4; omega)
  refine tag1Merge_fix M hostIn legs root stem fringe d b x (fun h => by have := sweepName_ge b 0 3; omega) fun h => ?_
  have h' : x = sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (tag1SideY M legs root stem d b).bin := h
  rcases img with e | ⟨k',-,-,e⟩
  · rw [e] at h'
    have h'' : x = sweepName b 0 4 := h'
    have := sweepName_ge b 0 4; omega
  · rw [e] at h'
    have := sweepName_ge b k' 1; omega

/-- **A ribbon of the physical material of a dart other than `d` keeps its word through the preparation** (Lemma 14.9):
a host ribbon of the path of such a dart, a leg of one of its leaves or an old ribbon is none of the ribbons the
preparation rewrites. -/
theorem tag1_slotKeep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (x : ℕ) (xIn : x ∈ m.2.1.map Prod.fst)
    (hx : x ∈ shapePiece M root stem fringe (1,o) ∨ x ∈ shapePiece M root stem fringe (2,o) ∨
      x ∈ M.blackDarts.flatMap (shapeOld stem fringe)) :
    x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ shapeSlots M := fun k j hk hj => mem_shapeSlots M k j hk hj
  -- the ribbon lies in no slot of `d` and in no slot of a stem
  have apart : ∀ k j, k < 3 → j ∈ M.blackDarts → (k = 0 ∨ j = d) → x ∉ shapePiece M root stem fringe (k,j) := by
    intro k j hk hj hkj hxk
    rcases hx with h | h | h
    · refine slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 1 o (by omega) oB) (fun e => ?_) hxk h
      rcases hkj with h₀ | h₀
      · rw [h₀] at e; simp at e
      · rw [h₀] at e; exact od (congrArg Prod.snd e).symm
    · refine slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 2 o (by omega) oB) (fun e => ?_) hxk h
      rcases hkj with h₀ | h₀
      · rw [h₀] at e; simp at e
      · rw [h₀] at e; exact od (congrArg Prod.snd e).symm
    · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩) h
  have legApart : ∀ j, j ∈ M.blackDarts → x ∉ linkLegs (root j) (stem j) := fun j hj h =>
    apart 0 j (by omega) hj (Or.inl rfl) h
  have nPath : x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact apart 1 d (by omega) dB (Or.inr rfl) (by rw [h]; exact List.mem_cons_self)
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (Or.inr rfl) (List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (Or.inr rfl) h
  exact T.tag1Prepare_keepWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry x xIn nPath
    (legApart d dB) (legApart _ bxB) (legApart _ eB) (legApart _ ayB)

/-- **The host ribbons out of the corners after the black bigon move read the host word** (Lemma 14.9). -/
theorem tag1_hostWord (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, macroWord (T.tag1Write M hostIn legs root stem fringe d b m) (hostName (M'.name k)) =
      [(T.L.host,false)] := by
  intro k hk
  obtain ⟨klt,oB,od,oe⟩ := blackBigon_survivor W.coloured bb step hk
  rw [step.name k klt]
  generalize (dartCrosswalk M.count (M.bigonErased d)).getD k 0 = o at oB od oe ⊢
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have KM := T.tag1Merge_word M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨X',Sf,-,-,keepC,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨-, -, -, -, ubout, -, -, -, -, vbout⟩ := sweepEnd_fixed (M.shore (M.face d)) b
      (tag1Interval M hostIn fringe d b).length
    8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨⟨vIn',vOut,vW⟩,⟨uIn',uOut,uW⟩⟩ := Sf.corner_hosts T
  by_cases h₁ : o = M.rotBefore (M.pair (M.face d))
  · subst h₁
    rw [vbout] at vIn' vOut vW
    have kC := keepC _ vIn' vOut
    have km := KM _ kC.1
    rw [T.tag1Merge_low M m hostIn legs physical old root stem fringe W d bb b hb
      (tag1SideX M legs root stem fringe d b).bout (hb _ (W.names_of_black T bxB).2)] at km
    exact km.2.trans (kC.2.trans vW)
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · subst h₂
    rw [ubout] at uIn' uOut uW
    have kC := keepC _ uIn' uOut
    have km := KM _ kC.1
    rw [T.tag1Merge_low M m hostIn legs physical old root stem fringe W d bb b hb
      (tag1SideY M legs root stem d b).bout (hb _ (W.names_of_black T ayB).2)] at km
    exact km.2.trans (kC.2.trans uW)
  · -- the corner of `o` is among the other nodes of the sweep
    have rp := T.tag1Prepare_restPhys M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP X St
    have vRest : M.cornerOf T.L hostIn o ∈ blackBigonRest T M hostIn legs [] root stem fringe d := by
      unfold blackBigonRest
      dsimp only
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,by simp [od,oe,h₁,h₂]⟩)))))
    have vPrep : M.cornerOf T.L hostIn o ∈ T.tag1PrepRest M hostIn legs root stem fringe d b := by
      unfold tag1PrepRest
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ vRest))))
    have vX : M.cornerOf T.L hostIn o ∈ X := (List.mem_filter.mp (rp.symm.subset vPrep)).1
    obtain ⟨p,hp,pe⟩ : ∃ p ∈ (M.cornerOf T.L hostIn o).2, p.1 = hostName (M.name o) :=
      ⟨(hostName (M.name o),false),by simp [LiveMap.cornerOf,cornerNode],rfl⟩
    have kT := T.tag1Write_trackWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St _ vX
      p hp
    rw [pe] at kT
    have xIn := (W.names_of_black T oB).2
    obtain ⟨ndG,-⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
      W.ends W.copyLegs W.paths
    have nbx : hostName (M.name o) ≠ hostName (M.name (M.rotBefore (M.pair (M.face d)))) := fun e =>
      slot_apart _ _ ndG (mem_shapeSlots M 1 o (by omega) oB) (mem_shapeSlots M 1 _ (by omega) bxB)
        (fun e' => h₁ (congrArg Prod.snd e')) (List.mem_cons_self) (by rw [e]; exact List.mem_cons_self)
    rw [tag1Rename_fix M hostIn legs root stem fringe d b _ (hb _ xIn) nbx] at kT
    have k₈ := T.tag1_slotKeep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry o oB od _ xIn
      (Or.inl List.mem_cons_self)
    exact kT.2.trans (k₈.2.trans (W.hostWord o oB))

/-- **The host ribbons out of the fringe leaves after the black bigon move read the host word** (Lemma 14.9). -/
theorem tag1_hostOutWord (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m) f.hostOut = [(T.L.host,false)] := by
  intro k hk f hf
  obtain ⟨-,oB,od,oe⟩ := blackBigon_survivor W.coloured bb step hk
  have hf' : f ∈ tag1Fringe M hostIn legs root stem fringe d b (srcBigon M d k) := hf
  unfold tag1Fringe at hf'
  rcases List.mem_append.mp hf' with hf' | hf'
  · rcases List.mem_append.mp hf' with hf' | hf'
    · split_ifs at hf' with h₁
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
        exact (T.tag1_slidShape M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry g
          (List.mem_append_right _ hg)).2.2
      · exact absurd hf' List.not_mem_nil
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      -- the corner of the leaf is among the other nodes of the sweep
      obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
      have rp := T.tag1Prepare_restPhys M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP X St
      obtain ⟨-,⟨v,hv,p,hp,pe⟩⟩ := T.leaf_hostPorts g
      have vRest : v ∈ blackBigonRest T M hostIn legs [] root stem fringe d := by
        unfold blackBigonRest
        dsimp only
        by_cases h₁ : srcBigon M d k = M.rotBefore (M.pair (M.face d))
        · rw [h₁] at hg
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))))
        by_cases h₂ : srcBigon M d k = M.rot (M.rot (M.face d))
        · rw [h₂] at hg
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))))
        · have out : srcBigon M d k ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))] := by
            intro hm
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
            rcases hm with h | h | h | h
            · exact od h
            · exact oe h
            · exact h₁ h
            · exact h₂ h
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨oB,
            decide_eq_true out⟩,List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)⟩))
      have vPrep : v ∈ T.tag1PrepRest M hostIn legs root stem fringe d b := by
        unfold tag1PrepRest
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ vRest))))
      have vX : v ∈ X := (List.mem_filter.mp (rp.symm.subset vPrep)).1
      have kT := T.tag1Write_trackWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St v vX
        p hp
      rw [pe] at kT
      have xIn : g.hostOut ∈ m.2.1.map Prod.fst :=
        W.fringe_names oB _ (List.mem_flatMap.mpr ⟨g,hg,List.mem_cons_self⟩)
      have k₈ := T.tag1_slotKeep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry _ oB od _ xIn
        (Or.inl (List.mem_cons_of_mem _ (List.mem_map_of_mem hg)))
      exact kT.2.trans (k₈.2.trans (W.hostOutWord _ oB g hg))
  · split_ifs at hf' with h₂
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
      exact (T.tag1_slidShape M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry g
        (List.mem_append_left _ hg)).2.2
    · exact absurd hf' List.not_mem_nil

end ReplayTable

end SymPlGH.Record.Direct
