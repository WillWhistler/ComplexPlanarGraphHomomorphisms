module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAChains

/-!
# The words of the fringe leaves after the degree-two move of case A

See Section 14. A passed leaf after the move is a fringe leaf of `dx`
or `dz` with its old ribbons renamed into the slot of the pass and its host ribbons moved (`shiftedA_mem`). Every
fringe leaf after the move carries its strand letter on its legs and old words based at the source one on its old
ribbons (`tag0_leaves_a`); the host ribbons of the corners and of the fringe leaves carry the host word
(`tag0_host_word_a`, `tag0_host_out_word_a`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A passed leaf after the move of case A** is a fringe leaf of `dx` or `dz` with its old ribbons renamed into the
slot of the pass; its outgoing host ribbon is that of the leaf or the host ribbon of `dx`. -/
theorem shiftedA_mem {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (f' : FringeLeaf) (hf' : f' ∈ shiftedA M hostIn stem fringe d b) :
    ∃ j, (j = M.pair (M.rot (M.degreeTwoBlack d)) ∨ j = M.degreeTwoBlack d) ∧ ∃ f ∈ fringe j,
      f'.shore = f.shore ∧ f'.decoder = f.decoder ∧ f'.leg = f.leg ∧
      f'.links = f.links.map (fun l => (tag0Rename M hostIn stem fringe d b l.1,tag0Rename M hostIn stem fringe d b l.2.1,l.2.2.1,l.2.2.2)) ∧
      f'.input = tag0Rename M hostIn stem fringe d b f.input ∧
      (f'.hostOut = hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))) ∨ f'.hostOut = f.hostOut) := by
  unfold shiftedA at hf'
  split_ifs at hf' with hp
  · exact absurd hf' List.not_mem_nil
  obtain ⟨f₁,hf₁,x,y,rfl,hy⟩ := mem_shiftPath _ _ _ _ hf'
  obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf₁
  rw [tag0PathA_eq T M m hostIn legs physical old root stem fringe W d z] at hf₀
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hf₀
  rcases List.mem_append.mp hf with h | h
  · exact ⟨_,Or.inl rfl,f,h,rfl,rfl,rfl,rfl,rfl,hy⟩
  · exact ⟨_,Or.inr rfl,f,h,rfl,rfl,rfl,rfl,rfl,hy⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fringe leaves after the move of case A carry their words.** -/
theorem tag0_leaves_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringeA M hostIn stem fringe d b k, f.decoder ∈ T.decoders f.shore ∧
      (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m)) T.oldLetters T.letterPath
        (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) f.input, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) f.input) := by
  intro k hk f' hf'
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-,-,-,-⟩ := D
  have e₁ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dxB h₁
  have e₂ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dx'B h₂
  obtain ⟨-,oB,-,-⟩ := tagB_survivor W.coloured z step hk
  have nm := (T.physA_names M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step k hk).2.1
    f' hf'
  have nm' : ∀ e ∈ leafRibbons f', e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst :=
    fun e he => nm e (List.mem_cons_of_mem _ he)
  have low := T.low_word_a M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb
  obtain ⟨-,-,-,hσ⟩ := T.high_word_a M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb
  have oldsEq := tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z
  have legsIn : ∀ e ∈ linkLegs f'.leg f'.links, e ∈ leafRibbons f' := fun e he => by
    simp only [leafRibbons,List.mem_cons,List.mem_append]; exact Or.inr (Or.inr (Or.inl he))
  have ysIn : ∀ l ∈ f'.links, l.1 ∈ leafRibbons f' ∧ l.2.1 ∈ leafRibbons f' := fun l hl => by
    simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
    exact ⟨Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩)),Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩))⟩
  have inputIn : f'.input ∈ leafRibbons f' := by simp [leafRibbons]
  unfold fringeA at hf'
  rcases List.mem_append.mp hf' with hf | hf
  · -- a leaf kept from the dart before the cut
    have keep : ∀ e ∈ leafRibbons f', macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e = macroWord m e :=
      fun e he => (low e (nm' e he) (hb e ((W.stem_in oB).2 f' hf e he))).2
    obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := W.leaves _ oB f' hf
    refine ⟨l₁,l₂,⟨fun e he => by rw [keep e (legsIn e he)]; exact l₃.1 e he,fun l hl => ?_⟩,
      by rw [keep _ inputIn]; exact l₄,by rw [keep _ inputIn]; exact l₅⟩
    rw [keep _ (ysIn l hl).1,keep _ (ysIn l hl).2]
    exact l₃.2 l hl
  · split_ifs at hf with hface
    swap
    · exact absurd hf List.not_mem_nil
    obtain ⟨j,hj,f,hfj,sh,dec,leg,links,input,-⟩ := shiftedA_mem T M m hostIn legs physical old root stem fringe W d z b f' hf
    have jB : j ∈ M.blackDarts := by rcases hj with rfl | rfl; exacts [dxB,dzB]
    obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := W.leaves _ jB f hfj
    have oldIn : ∀ e ∈ leafOld f, e ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld := by
      intro e he
      rw [oldsEq]
      refine List.mem_flatMap.mpr ⟨f,?_,he⟩
      rcases hj with rfl | rfl
      · exact List.mem_append_left _ hfj
      · exact List.mem_append_right _ hfj
    have fIn : ∀ e ∈ leafRibbons f, e ∈ m.2.1.map Prod.fst := (W.stem_in jB).2 f hfj
    have legRen : linkLegs f.leg (f.links.map fun l => (tag0Rename M hostIn stem fringe d b l.1,tag0Rename M hostIn stem fringe d b l.2.1,l.2.2.1,l.2.2.2)) =
        linkLegs f.leg f.links := linkLegs_rename (tag0Rename M hostIn stem fringe d b) f.leg f.links
    -- the legs keep their words
    have legW : ∀ e ∈ linkLegs f.leg f.links,
        macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) e = macroWord m e := by
      intro e he
      have he' : e ∈ linkLegs f'.leg f'.links := by rw [leg,links,legRen]; exact he
      refine (low e (nm' e (legsIn e he')) (hb e (fIn e ?_))).2
      simp only [leafRibbons,List.mem_cons,List.mem_append]; exact Or.inr (Or.inr (Or.inl he))
    -- the renamed old ribbons carry the words of the old ones
    have oldW : ∀ e ∈ leafOld f, tag0Rename M hostIn stem fringe d b e ∈ leafRibbons f' →
        macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) (tag0Rename M hostIn stem fringe d b e) = macroWord m e :=
      fun e he hr => hσ e (oldIn e he) (nm' _ hr)
    have linkOld : ∀ l ∈ f.links, l.1 ∈ leafOld f ∧ l.2.1 ∈ leafOld f := fun l hl => by
      simp only [leafOld,List.mem_cons,List.mem_flatMap]
      exact ⟨Or.inr ⟨l,hl,by simp⟩,Or.inr ⟨l,hl,by simp⟩⟩
    have inputW : macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) f'.input = macroWord m f.input := by
      rw [input]; exact oldW _ List.mem_cons_self (input ▸ inputIn)
    refine ⟨sh ▸ dec ▸ l₁,?_,⟨fun e he => ?_,fun l hl => ?_⟩,by rw [inputW]; exact l₄,by rw [inputW]; exact l₅⟩
    · rw [links]; intro l hl
      obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
      exact l₂ l₀ hl₀
    · rw [leg,links,legRen] at he
      rw [legW e he,sh]; exact l₃.1 e he
    · have hl' := hl
      rw [links] at hl
      obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
      obtain ⟨r₁,r₂⟩ := ysIn _ hl'
      obtain ⟨o₁,o₂⟩ := linkOld l₀ hl₀
      simp only at r₁ r₂ ⊢
      rw [oldW _ o₁ r₁,oldW _ o₂ r₂]
      exact l₃.2 l₀ hl₀

/-- **The host ribbons of the corners after the move of case A carry the host word.** -/
theorem tag0_host_word_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) (hostName (M'.name k)) =
      [(T.L.host,false)] := by
  intro k hk
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-,-,-,-⟩ := D
  have e₁ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dxB h₁
  have e₂ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dx'B h₂
  obtain ⟨klt,oB,-,-⟩ := tagB_survivor W.coloured z step hk
  have nm := (T.physA_names M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step k hk).2.2.2
  rw [step.name k klt] at nm ⊢
  rw [(T.low_word_a M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb _ nm
    (hb _ (W.names_of_black T oB).2)).2]
  exact W.hostWord _ oB

/-- **The outgoing host ribbons of the fringe leaves after the move of case A carry the host word.** -/
theorem tag0_host_out_word_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringeA M hostIn stem fringe d b k,
      macroWord (T.tag0WriteASwept M hostIn legs root stem fringe d b m) f.hostOut = [(T.L.host,false)] := by
  intro k hk f' hf'
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-,-,-,-⟩ := D
  have e₁ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dxB h₁
  have e₂ := erase_root_ne_nil T M m hostIn legs physical old root stem fringe W _ dx'B h₂
  obtain ⟨-,oB,-,-⟩ := tagB_survivor W.coloured z step hk
  have nm := (T.physA_names M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step k hk).2.1
    f' hf' f'.hostOut (List.mem_cons_of_mem _ (by simp [leafRibbons]))
  have low := T.low_word_a M m hostIn legs physical old root stem fringe W d z e₁ e₂ b hb _ nm
  unfold fringeA at hf'
  rcases List.mem_append.mp hf' with hf | hf
  · rw [(low (hb _ ((W.stem_in oB).2 f' hf _ (by simp [leafRibbons])))).2]
    exact W.hostOutWord _ oB f' hf
  · split_ifs at hf with hface
    swap
    · exact absurd hf List.not_mem_nil
    obtain ⟨j,hj,f,hfj,-,-,-,-,-,ho⟩ := shiftedA_mem T M m hostIn legs physical old root stem fringe W d z b f' hf
    have jB : j ∈ M.blackDarts := by rcases hj with rfl | rfl; exacts [dxB,dzB]
    rcases ho with ho | ho
    · rw [ho] at low ⊢
      rw [(low (hb _ (W.names_of_black T dxB).2)).2]
      exact W.hostWord _ dxB
    · rw [ho] at low ⊢
      rw [(low (hb _ ((W.stem_in jB).2 f hfj _ (by simp [leafRibbons])))).2]
      exact W.hostOutWord _ jB f hfj

end ReplayTable

end SymPlGH.Record.Direct
