module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextALeaves
public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRotA

/-!
# The separation of the ribbons after the degree-two move of case A

See Section 14. A `Y` ribbon of a stem after the move is a `Y` ribbon
of the stem before the cut or a bundle or middle of a clearing (`clearPrefix_ys`); an old ribbon of a fringe leaf
after the move is one of a fringe leaf before the cut or a renamed old ribbon in the slot of the pass
(`shiftedA_olds`), and the renamed ones are distinct (`shiftedA_nodup`). Old names lie below the base of the move and
the created ones at or above it, in distinct slots; hence the four separation clauses of the written data
(`tag0_separate_a`), and the drawing of the move writes the live map after the cut (`tag0WriteASwept_written`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Distinct blocks of a duplicate-free concatenation share no entry. -/
theorem flatMap_nodup_apart {α β : Type} (f : α → List β) : ∀ l : List α, (l.flatMap f).Nodup →
    ∀ a ∈ l, ∀ c ∈ l, a ≠ c → ∀ x ∈ f a, x ∉ f c
  | [], _, _, ha, _, _, _, _, _, _ => absurd ha List.not_mem_nil
  | y :: l, h, a, ha, c, hc, ne, x, hx, hx' => by
      rw [List.flatMap_cons] at h
      obtain ⟨-,h₂,h₃⟩ := List.nodup_append.mp h
      rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hc with ec | hc'
      · exact ne (ea.trans ec.symm)
      · subst ea; exact h₃ x hx x (List.mem_flatMap.mpr ⟨c,hc',hx'⟩) rfl
      · subst ec; exact h₃ x hx' x (List.mem_flatMap.mpr ⟨a,ha',hx⟩) rfl
      · exact flatMap_nodup_apart f l h₂ a ha' c hc' ne x hx hx'

/-- A concatenation of duplicate-free blocks over a duplicate-free list, distinct blocks sharing no entry, is
duplicate-free. -/
theorem flatMap_nodup_of {α β : Type} (f : α → List β) : ∀ l : List α, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
    (∀ a ∈ l, ∀ c ∈ l, a ≠ c → ∀ x ∈ f a, x ∉ f c) → (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | y :: l, nd, h₁, h₂ => by
      rw [List.flatMap_cons]
      have nd' := List.nodup_cons.mp nd
      refine List.nodup_append.mpr ⟨h₁ y List.mem_cons_self,flatMap_nodup_of f l nd'.2
        (fun a ha => h₁ a (List.mem_cons_of_mem _ ha))
        (fun a ha c hc ne => h₂ a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc) ne),fun x hx x' hx' e => ?_⟩
      subst e
      obtain ⟨c,hc,hx'⟩ := List.mem_flatMap.mp hx'
      exact h₂ y List.mem_cons_self c (List.mem_cons_of_mem _ hc) (fun e => nd'.1 (e ▸ hc)) x hx hx'

/-- **The `Y` ribbons of a stem with a moved strip of a clearing**: those of the stem, and names of the clearing in
its slot; they are distinct when those of the stem are distinct and below the base. -/
theorem clearPrefix_ys (b K' : ℕ) (os : List ℕ) (r : ℕ) (hr : r ∈ os) (rest : List StripLink) :
    (∀ y ∈ chainYs (((clearLinks (sweepName b K' 0) (revChain (clearChain b K' os 0))).lookup r).toList ++ rest),
      y ∈ chainYs rest ∨ ∃ j, y = sweepName b K' j) ∧
    ((chainYs rest).Nodup → (∀ y ∈ chainYs rest, y < b) →
      (chainYs (((clearLinks (sweepName b K' 0) (revChain (clearChain b K' os 0))).lookup r).toList ++ rest)).Nodup) := by
  have ro : r ∈ (revChain (clearChain b K' os 0)).map (·.1) := by
    rw [revChain_fst,List.mem_reverse,clearChain_fst]; exact hr
  obtain ⟨⟨y₁,y₂,n,f⟩,hl,-,-,m₁,m₂,-,ne⟩ := clearLinks_lookup (sweepName b K' 0) _ _ ro
  obtain ⟨nd,fr⟩ := clearChain_fresh b K' os 0
  rw [revChain_out] at m₁ m₂ ne
  have outs : ∀ y ∈ (clearChain b K' os 0).map (·.2.2), ∃ j, 0 < j ∧ y = sweepName b K' j :=
    fun y hy => fr y (List.mem_append_right _ hy)
  have slot : ∀ y ∈ sweepName b K' 0 :: (clearChain b K' os 0).map (·.2.2), ∃ j, y = sweepName b K' j := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨0,h⟩
    · obtain ⟨j,-,hj⟩ := outs y h; exact ⟨j,hj⟩
  have nd' : (sweepName b K' 0 :: (clearChain b K' os 0).map (·.2.2)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,nd.of_append_right⟩
    obtain ⟨j,jp,hj⟩ := outs _ h
    have := (sweepName_injective b hj).2
    omega
  have y₁₂ := ne nd'
  simp only at m₁ m₂ y₁₂
  rw [hl]
  have cy : chainYs ([(y₁,y₂,n,f)] ++ rest) = y₁ :: y₂ :: chainYs rest := by simp [chainYs]
  simp only [Option.toList_some]
  rw [cy]
  refine ⟨fun y hy => ?_,fun ndr lt => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inr (slot _ m₁)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inr (slot _ (List.mem_cons_of_mem _ m₂))
    · exact Or.inl hy
  · have off : ∀ y ∈ sweepName b K' 0 :: (clearChain b K' os 0).map (·.2.2), y ∉ chainYs rest := by
      intro y hy hr
      obtain ⟨j,rfl⟩ := slot y hy
      have := lt _ hr
      have := sweepName_ge b K' j
      omega
    refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_cons.mpr ⟨off _ (List.mem_cons_of_mem _ m₂),ndr⟩⟩
    rcases List.mem_cons.mp h with h | h
    · exact y₁₂ h
    · exact off _ m₁ h

/-- **The old ribbons of the passed leaves after the move of case A** are renamed into the slot of the pass. -/
theorem shiftedA_olds {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ) :
    ∀ f' ∈ shiftedA M hostIn stem fringe d b, ∀ e ∈ leafOld f', ∃ e', e = tag0Rename M hostIn stem fringe d b e' := by
  intro f' hf' e he
  obtain ⟨-,-,f,-,-,-,-,links,input,-⟩ := shiftedA_mem T M m hostIn legs physical old root stem fringe W d z b f' hf'
  unfold leafOld at he
  rw [input,links] at he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_,rfl⟩
  obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp he
  obtain ⟨l₀,-,rfl⟩ := List.mem_map.mp hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
  rcases hel with rfl | rfl
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- **The old ribbons of the passed leaves after the move of case A are distinct.** -/
theorem shiftedA_nodup {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ) :
    ((shiftedA M hostIn stem fringe d b).flatMap leafOld).Nodup := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,-,-⟩ := D
  have dxz : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.degreeTwoBlack d := fun e => vzx (by rw [e])
  unfold shiftedA
  split_ifs with hp
  · exact List.nodup_nil
  rw [leafOld_shift,leafOld_rename,tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z,
    List.flatMap_append]
  refine List.Nodup.map (fun a c h => tag0Rename_injective M hostIn stem fringe d b h) ?_
  have L : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
  refine List.nodup_append.mpr ⟨(List.nodup_flatMap.mp L).1 _ dxB,(List.nodup_flatMap.mp L).1 _ dzB,
    fun x hx x' hx' e => ?_⟩
  subst e
  exact flatMap_nodup_apart _ _ L _ dxB _ dzB dxz x hx hx'

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The separation of the ribbons after the move of case A**: the `Y` ribbons of the stems are apart from the old
ribbons of the fringe leaves, distinct along a stem and apart between stems at distinct vertices; the old ribbons of
the fringe leaves are distinct. -/
theorem tag0_separate_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, ∀ f ∈ fringeA M hostIn stem fringe d b j,
      ∀ y ∈ (stemA M hostIn legs root stem fringe d b i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]) ∧
    (∀ i ∈ M'.blackDarts, ((stemA M hostIn legs root stem fringe d b i).flatMap fun l => [l.1,l.2.1]).Nodup) ∧
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M'.vertex i ≠ M'.vertex j →
      ∀ y ∈ (stemA M hostIn legs root stem fringe d b i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ (stemA M hostIn legs root stem fringe d b j).flatMap fun l => [l.1,l.2.1]) ∧
    (M'.blackDarts.flatMap fun i =>
      (fringeA M hostIn stem fringe d b i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-,-,vxx',-⟩ := D
  obtain ⟨p,-,-,-,-,pUniq⟩ := tagB_before col z
  have surv := tagB_survivors col z step
  have ndS : (M'.blackDarts.map (srcA M d)).Nodup := by
    show (M'.blackDarts.map fun k => (dartCrosswalk M.count (M.vertexErased d)).getD k 0).Nodup
    rw [surv]; exact M.blackDarts_nodup.filter _
  have inj : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, srcA M d i = srcA M d j → i = j :=
    fun i hi j hj h => List.inj_on_of_nodup_map ndS hi hj h
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have vert : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M.vertex (srcA M d i) = M.vertex (srcA M d j) →
      M'.vertex i = M'.vertex j := by
    intro i hi j hj v
    obtain ⟨il,-⟩ := tagB_survivor col z step hi
    obtain ⟨jl,-⟩ := tagB_survivor col z step hj
    have c : M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD i 0) =
        M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD j 0) := by
      unfold cutClass; unfold srcA at v; rw [v]
    have := (cut_vertex col col' z step (step.getD_mem i il) (step.getD_mem j jl)).mpr c
    rwa [step.idxOf_getD nd i il,step.idxOf_getD nd j jl] at this
  -- the roots at a neighbour are old legs of its clearing chain
  have rootIn : ∀ k ∈ M'.blackDarts, ∀ j ∈ M.blackDarts, M.vertex (srcA M d k) = M.vertex j → srcA M d k ≠ j →
      root (srcA M d k) ∈ (rotateAt (root j) (legs (M.vertex j))).tail := by
    intro k hk j hj hv hn
    obtain ⟨-,oB,-,-⟩ := tagB_survivor col z step hk
    have p := W.copyLegs (M.vertex j) (col.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1)
    have q := (rotateAt_tail_perm (p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,by simp⟩)))).trans
      (erase_roots _ _ root j (List.mem_filter.mpr ⟨hj,by simp⟩) p)
    exact q.symm.subset (List.mem_map_of_mem ((List.mem_erase_of_ne hn).mpr (List.mem_filter.mpr ⟨oB,by simp [hv]⟩)))
  have oldY : ∀ k ∈ M'.blackDarts, ∀ y ∈ chainYs (stem (srcA M d k)), y < b := fun k hk y hy =>
    hb y ((W.stem_in (tagB_survivor col z step hk).2.1).1 y (List.mem_append_right _ hy))
  -- the `Y` ribbons of a stem after the move
  have ysAll : ∀ k ∈ M'.blackDarts,
      (∀ y ∈ chainYs (stemA M hostIn legs root stem fringe d b k), y ∈ chainYs (stem (srcA M d k)) ∨
        (M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ ∃ j, y = sweepName b 2 j) ∨
        (M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ ∃ j, y = sweepName b 3 j)) ∧
      (chainYs (stemA M hostIn legs root stem fringe d b k)).Nodup := by
    intro k hk
    obtain ⟨-,oB,-,ox⟩ := tagB_survivor col z step hk
    have ndOld : (chainYs (stem (srcA M d k))).Nodup := W.stemYs _ oB
    by_cases c₀ : srcA M d k = M.face (M.degreeTwoBlack d)
    · rw [stemA_dx' M hostIn legs root stem fringe d b k c₀]
      exact ⟨fun y hy => absurd hy List.not_mem_nil,List.nodup_nil⟩
    by_cases c₁ : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
        stemXA M hostIn stem fringe d b ≠ []
    · rw [stemA_x M hostIn legs root stem fringe d b k c₀ c₁]
      obtain ⟨P₁,P₂⟩ := clearPrefix_ys b 2 _ _ (rootIn k hk _ dxB c₁.1 ox) (stem (srcA M d k))
      exact ⟨fun y hy => (P₁ y hy).imp_right fun h => Or.inl ⟨c₁.1,h⟩,P₂ ndOld (oldY k hk)⟩
    by_cases c₂ : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ []
    · rw [stemA_x' M hostIn legs root stem fringe d b k c₀ c₁ c₂]
      obtain ⟨P₁,P₂⟩ := clearPrefix_ys b 3 _ _ (rootIn k hk _ dx'B c₂.1 c₀) (stem (srcA M d k))
      exact ⟨fun y hy => (P₁ y hy).imp_right fun h => Or.inr ⟨c₂.1,h⟩,P₂ ndOld (oldY k hk)⟩
    rw [stemA_else M hostIn legs root stem fringe d b k c₀ c₁ c₂]
    exact ⟨fun y hy => Or.inl hy,ndOld⟩
  -- the old ribbons of the fringe leaves after the move
  have leafCase : ∀ k, ∀ f ∈ fringeA M hostIn stem fringe d b k, f ∈ fringe (srcA M d k) ∨
      (f ∈ shiftedA M hostIn stem fringe d b ∧ M.face (srcA M d k) = M.pair (M.rot (M.degreeTwoBlack d))) := by
    intro k f hf
    unfold fringeA at hf
    rcases List.mem_append.mp hf with h | h
    · exact Or.inl h
    · split_ifs at h with hface
      · exact Or.inr ⟨h,hface⟩
      · exact absurd h List.not_mem_nil
  have oldLeaf : ∀ k ∈ M'.blackDarts, ∀ f ∈ fringe (srcA M d k), ∀ e ∈ leafOld f, e < b := fun k hk f hf e he =>
    hb e ((W.stem_in (tagB_survivor col z step hk).2.1).2 f hf e (leafOld_mem_ribbons f e he))
  have shOld := shiftedA_olds T M m hostIn legs physical old root stem fringe W d z b
  have ge : ∀ k j y, y = sweepName b k j → b ≤ y := fun k j y h => h ▸ sweepName_ge b k j
  have slotNe : ∀ {k j k' j'}, k ≠ k' → sweepName b k j ≠ sweepName b k' j' := fun ne h =>
    ne (sweepName_injective b h).1
  refine ⟨?_,fun i hi => (ysAll i hi).2,?_,?_⟩
  · intro i hi j hj f hf y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ leafOld f at hy'
    obtain ⟨-,oBi,-,-⟩ := tagB_survivor col z step hi
    obtain ⟨-,oBj,-,-⟩ := tagB_survivor col z step hj
    rcases (ysAll i hi).1 y hy with ho | ⟨-,ji,hji⟩ | ⟨-,ji,hji⟩ <;>
      rcases leafCase j f hf with hf' | ⟨hf',-⟩
    · exact W.stemOld _ oBi _ oBj f hf' y ho hy'
    · obtain ⟨e',he'⟩ := shOld f hf' y hy'
      have := oldY i hi y ho; have := ge _ _ _ he'; omega
    · have := oldLeaf j hj f hf' y hy'; have := ge _ _ _ hji; omega
    · obtain ⟨e',he'⟩ := shOld f hf' y hy'
      exact slotNe (by decide : (2 : ℕ) ≠ 0) (hji.symm.trans he')
    · have := oldLeaf j hj f hf' y hy'; have := ge _ _ _ hji; omega
    · obtain ⟨e',he'⟩ := shOld f hf' y hy'
      exact slotNe (by decide : (3 : ℕ) ≠ 0) (hji.symm.trans he')
  · intro i hi j hj vne y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ chainYs _ at hy'
    obtain ⟨-,oBi,-,-⟩ := tagB_survivor col z step hi
    obtain ⟨-,oBj,-,-⟩ := tagB_survivor col z step hj
    have vsrc : M.vertex (srcA M d i) ≠ M.vertex (srcA M d j) := fun v => vne (vert i hi j hj v)
    rcases (ysAll i hi).1 y hy with ho | ⟨vi,ji,hji⟩ | ⟨vi,ji,hji⟩ <;>
      rcases (ysAll j hj).1 y hy' with ho' | ⟨vj,jj,hjj⟩ | ⟨vj,jj,hjj⟩
    · exact W.stemsApart _ oBi _ oBj vsrc y ho ho'
    · have := oldY i hi y ho; have := ge _ _ _ hjj; omega
    · have := oldY i hi y ho; have := ge _ _ _ hjj; omega
    · have := oldY j hj y ho'; have := ge _ _ _ hji; omega
    · exact vsrc (vi.trans vj.symm)
    · exact slotNe (by decide : (2 : ℕ) ≠ 3) (hji.symm.trans hjj)
    · have := oldY j hj y ho'; have := ge _ _ _ hji; omega
    · exact slotNe (by decide : (3 : ℕ) ≠ 2) (hji.symm.trans hjj)
    · exact vsrc (vi.trans vj.symm)
  · change (M'.blackDarts.flatMap fun i => (fringeA M hostIn stem fringe d b i).flatMap leafOld).Nodup
    have L : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have shNd := shiftedA_nodup T M m hostIn legs physical old root stem fringe W d z b
    have split : ∀ k, (fringeA M hostIn stem fringe d b k).flatMap leafOld =
        (fringe (srcA M d k)).flatMap leafOld ++ (if M.face (srcA M d k) = M.pair (M.rot (M.degreeTwoBlack d)) then
          (shiftedA M hostIn stem fringe d b).flatMap leafOld else []) := by
      intro k; unfold fringeA; rw [List.flatMap_append]; split_ifs <;> simp
    have inI : ∀ k x, x ∈ (if M.face (srcA M d k) = M.pair (M.rot (M.degreeTwoBlack d)) then
        (shiftedA M hostIn stem fringe d b).flatMap leafOld else []) →
        M.face (srcA M d k) = M.pair (M.rot (M.degreeTwoBlack d)) ∧ ∃ e', x = tag0Rename M hostIn stem fringe d b e' := by
      intro k x hx
      split_ifs at hx with hface
      · obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hx
        exact ⟨hface,shOld f hf x hxf⟩
      · exact absurd hx List.not_mem_nil
    have oldA : ∀ k ∈ M'.blackDarts, ∀ x ∈ (fringe (srcA M d k)).flatMap leafOld, x < b := by
      intro k hk x hx
      obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hx
      exact oldLeaf k hk f hf x hxf
    refine flatMap_nodup_of _ _ M'.blackDarts_nodup (fun k hk => ?_) (fun i hi j hj ne x hx hx' => ?_)
    · obtain ⟨-,oB,-,-⟩ := tagB_survivor col z step hk
      rw [split]
      refine List.nodup_append.mpr ⟨(List.nodup_flatMap.mp L).1 _ oB,?_,fun x hx x' hx' e => ?_⟩
      · split_ifs
        · exact shNd
        · exact List.nodup_nil
      · subst e
        obtain ⟨-,e',he'⟩ := inI k x hx'
        have := oldA k hk x hx; have := ge _ _ _ he'; omega
    · obtain ⟨-,oBi,-,-⟩ := tagB_survivor col z step hi
      obtain ⟨-,oBj,-,-⟩ := tagB_survivor col z step hj
      rw [split] at hx hx'
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact flatMap_nodup_apart _ _ L _ oBi _ oBj (fun e => ne (inj i hi j hj e)) x hx hx'
      · obtain ⟨-,e',he'⟩ := inI j x hx'
        have := oldA i hi x hx; have := ge _ _ _ he'; omega
      · obtain ⟨-,e',he'⟩ := inI i x hx
        have := oldA j hj x hx'; have := ge _ _ _ he'; omega
      · obtain ⟨fi,-⟩ := inI i x hx
        obtain ⟨fj,-⟩ := inI j x hx'
        exact ne (inj i hi j hj ((pUniq _ oBi fi).trans (pUniq _ oBj fj).symm))

/-- **The state after a degree-two move of case A** (Section 14): the drawing written by `tag0WriteASwept`
writes the live map after the cut. The survivor `dx'` keeps the leg of its corner on the fused COPY node with an empty
stem; the dart before `dx` receives the passed leaves; every dart at `x` or `x'` receives a moved strip of the
clearing of its vertex; every other survivor keeps its material. -/
theorem tag0WriteASwept_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag0WriteASwept M hostIn legs root stem fringe d b m) (hostInA M hostIn stem fringe d)
      (legsA M hostIn legs root stem fringe d b) (T.physicalA M M' hostIn legs root stem fringe d b)
      (T.oldA M hostIn legs root stem fringe old d b m) (rootA M hostIn legs root stem fringe d b)
      (stemA M hostIn legs root stem fringe d b) (fringeA M hostIn stem fringe d b) := by
  obtain ⟨sO,sY,sA,sL⟩ := T.tag0_separate_a M M' m hostIn legs physical old root stem fringe W d z b hb col' step
  exact { wf := (T.tag0WriteASwept_value M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb).2
          coloured := col'
          shored := sh'
          nodes := T.tag0WriteASwept_layout M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step
          phys := List.Perm.refl _
          ends := T.ends_a M M' m hostIn legs physical old root stem fringe W d z b step
          copyLegs := T.copy_legs_a M M' m hostIn legs physical old root stem fringe W d z b col' step
          copy_rot := copyRotA W.coloured col' z step hostIn stem fringe b W.copy_rot
            (fun i hi j hj e => W.root_inj hi hj e)
          paths := T.paths_a M M' m hostIn legs physical old root stem fringe W d z b step
          chains := T.tag0_chains_a M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step
          leaves := T.tag0_leaves_a M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step
          hostWord := T.tag0_host_word_a M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col' step
          hostOutWord := T.tag0_host_out_word_a M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col'
            step
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL }

end ReplayTable

end SymPlGH.Record.Direct
