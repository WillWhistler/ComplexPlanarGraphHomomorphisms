module

public import SymPlGH.Even.Direct.Leaf.LeafPetalPrepare

/-!
# The state of the sweep after the preparation of the black leaf petal

See Lemma 14.9. On a written state at a black leaf petal `d`, `e = face d`, with a
hub of degree at least three, the drawing `tag2Prepare` holds a state of the sweep of the black leaf petal at the step
`8` (`tag2Prepare_state`): the hub first, the leaf as the endpoint of degree two, the interval of the fringe leaves of
`e` followed by the leaves of `d` moved by the pass, and its value is that of the written state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words kept through the preparation of the leaf and the hub** (Lemma 14.9): a ribbon after the pass that is no
inner leg and no merged wire of the stem of the leaf, no leg of the stems at the hub and not the auxiliary leg of the
hub keeps its word to the prepared drawing. -/
theorem tag2Prepare_keep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    ∀ x ∈ m₄.2.1.map Prod.fst, x ∉ (linkLegs (root d) La).dropLast → x ∉ (chainPairs La).map Prod.snd →
      x ∉ linkLegs (root e) (stem e) ++ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
        linkLegs (root ay) (stem ay) →
      x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x = macroWord m₄ x := by
  intro e ay sd m₂ m₃ σ m₄ La x hx h₁ h₂ h₃
  obtain ⟨-,-,-,keep₅,-,-,-,-⟩ :=
    T.tag2_leafStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,-,-,keep₈,-,-,-,-,-,-,-,-,-,-⟩ :=
    T.tag2_yStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have k₅ := keep₅ x hx h₁ h₂
  have k₈ := keep₈ x k₅.1 h₃
  exact ⟨k₈.1,k₈.2.trans k₅.2⟩

set_option maxHeartbeats 800000 in
/-- **The state of the sweep after the preparation of the black leaf petal** (Lemma 14.9): on a written state at a black
leaf petal with a hub of degree at least three, the prepared drawing has the value of the state and holds a state of
the sweep of the black leaf petal at the step `8`. -/
theorem tag2Prepare_state (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag2Prepare M hostIn legs root stem fringe d b m) ∧
    ∃ X, T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X := by
  have P := T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Ls := T.tag2_leafStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Ys := T.tag2_yStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Kf := T.tag2Prepare_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at P Ls Ys Kf
  obtain ⟨nd3,inB,vby,vde,fe,se',sby,vx,vy,only⟩ :=
    blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hse : (!M.shore (M.face d)) = M.shore d := by rw [se']; simp
  obtain ⟨val₄,wf₄,⟨Z₄,n₄⟩,keep₄,names₄,-,win₄,leaves₄,-,-,uw₄,he₄,-⟩ := P
  obtain ⟨val₅,wf₅,⟨Z₅,n₅⟩,keep₅,fresh₅,words₅,-,-⟩ := Ls
  obtain ⟨val₈,wf₈,⟨Z,n₈⟩,keep₈,fresh₈,words₈,wy₈,old₈,based₈,othJ,othNd,emp₈,len₈,-⟩ := Ys
  have py₂ : (legs (M.vertex (M.face d))).Perm
      (root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) := by
    have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [hry] at p
    exact p
  obtain ⟨-,ndM,ysOut,oldOut,ysNd,ndOld,ysOld,-⟩ := blackLeaf_separation T m hostIn legs physical old root stem
    fringe W d bl (M.rot (M.rot (M.face d))) byB vby hub (tag1OthersY M legs root d) py₂
  have disj : ∀ {L A B : List ℕ}, L.Nodup → (∀ v, A.count v + B.count v ≤ L.count v) → ∀ x ∈ A, x ∉ B :=
    fun nd h x hA hB => List.disjoint_of_nodup_append (nodup_of_count_le nd fun v => by
      rw [List.count_append]; exact h v) hA hB
  have below : ∀ x ∈ m.2.1.map Prod.fst, x < b := hb
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  -- the inner legs and the merged wires of the stem of the leaf
  have legsLa : ∀ x ∈ linkLegs (root d) La, x ∈ linkLegs (root d) (stem d) ∨ x = sweepName b 0 0 := fun x hx =>
    mem_linkLegs_passLinks hx
  have sndLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    rw [hLa] at hl
    unfold passLinks at hl
    split_ifs at hl with hfd
    · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Or.inr rfl
  set SL := linkLegs (root d) (stem d) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
    linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) with hSL
  set master := linkLegs (root d) (stem d) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
    linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ++ tag1OthersY M legs root d ++
    (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
    (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) ++
    [hostName (M.name (M.rot (M.rot (M.face d))))] ++
    ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++
    ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links) with hmaster
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d (by simp)
  -- the old ribbons keep their words through the preparation
  have old_keep : ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) → x ∉ SL →
      x ∉ chainYs (stem d) →
      x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
    intro x hx h0 hS hY
    have k := keep₄ x hx h0
    have lt := below x hx
    have k' := Kf x k.1 (fun h => by
      rcases legsLa x (List.dropLast_subset _ h) with h | h
      · exact hS (by simp only [hSL,List.mem_append,h,true_or])
      · exact notS x lt 0 0 h) (fun h => by
      rcases sndLa x h with h | h
      · exact hY h
      · exact notS x lt 0 2 h) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact hS (by simp only [hSL,List.mem_append,h,true_or,or_true])
      · rcases List.mem_cons.mp h with h | h
        · exact notS x lt 5 _ h
        · exact hS (by simp only [hSL,List.mem_append,h,true_or,or_true]))
    exact ⟨k'.1,k'.2.trans k.2⟩
  -- the stem legs are old
  have legsBelow : ∀ i ∈ [d,M.face d,M.rot (M.rot (M.face d))], ∀ x ∈ linkLegs (root i) (stem i), x < b :=
    fun i hi x hx => below x (W.stemNames (inB i hi) x (List.mem_append_left _ hx))
  have ne5 : ∀ k j, k ≠ 5 → sweepName b k j ≠ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) :=
    fun k j hk h => hk (sweepName_injective b h).1
  -- the new ribbons are not stem legs at the hub
  have newOutY : ∀ x, b ≤ x → x ≠ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) →
      x ∉ linkLegs (root (M.face d)) (stem (M.face d)) ++ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
    intro x hx h51 h
    rcases List.mem_append.mp h with h | h
    · have := legsBelow _ (by simp) x h; omega
    · rcases List.mem_cons.mp h with h | h
      · exact h51 h
      · have := legsBelow _ (by simp) x h; omega
  -- the new ribbons are not inner legs or merged wires at the leaf
  have newOutL : ∀ j, j ≠ 0 → j ≠ 2 → sweepName b 0 j ∉ (linkLegs (root d) La).dropLast ∧
      sweepName b 0 j ∉ (chainPairs La).map Prod.snd := by
    intro j h0 h2
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rcases legsLa _ (List.dropLast_subset _ h) with h | h
      · have := legsBelow d (by simp) _ h; have := sweepName_ge b 0 j; omega
      · exact h0 (sweepName_injective b h).2
    · rcases sndLa _ h with h | h
      · have := below _ (W.stemNames dB _ (List.mem_append_right _ h)); have := sweepName_ge b 0 j; omega
      · exact h2 (sweepName_injective b h).2
  -- the host ribbons of black darts are old
  have hostNameIn : ∀ i ∈ M.blackDarts, hostName (M.name i) ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  -- membership in the stem legs and the passed path, through the master list
  have notPD : ∀ x, (∀ v, [x].count v + (hostName (M.name d) ::
      ((fringe d).map FringeLeaf.hostOut ++ (fringe d).flatMap fun f => linkLegs f.leg f.links)).count v ≤
        master.count v) → x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro x h hx
    refine disj ndM h x List.mem_cons_self ?_
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (pathInternal_mem (fringe d) hx))
  have notSL : ∀ x, (∀ v, [x].count v + SL.count v ≤ master.count v) → x ∉ SL := fun x h =>
    disj ndM h x List.mem_cons_self
  have cnt : ∀ (v : ℕ) (L : List ℕ) (x : ℕ), x ∈ L → [x].count v ≤ L.count v := fun v L x hx => by
    by_cases h : x = v
    · subst h; simp only [List.count_singleton_self]; exact List.count_pos_iff.mpr hx
    · simp [List.count_singleton,h]
  have masterY : ∀ x ∈ master, x ∉ chainYs (stem d) := fun x hx hY => ysOutD x hY hx
  have viaM : ∀ (L : List ℕ) (x : ℕ), x ∈ L → (∀ v, L.count v + SL.count v ≤ master.count v) → x ∉ SL :=
    fun L x hx h => disj ndM h x hx
  have inMaster : ∀ (L : List ℕ) (x : ℕ), x ∈ L → (∀ v, L.count v ≤ master.count v) → x ∈ master :=
    fun L x hx h => List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hx) (h x))
  have pdOld : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x < b ∧ x ∉ SL ∧ x ∉ chainYs (stem d) := by
    intro x hx
    have mem : x ∈ hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
        (fringe d).flatMap fun f => linkLegs f.leg f.links) := by
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (pathInternal_mem (fringe d) hx))
    refine ⟨?_,viaM _ _ mem (fun v => by
        simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega),
      masterY x (inMaster _ _ mem (fun v => by
        simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega))⟩
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact below _ (hostNameIn _ dB)
    · exact below _ (W.fringe_names dB x ((pathInternal_sublist _).subset hx))
  -- the host ribbon written by the last corner of the face of `d`
  have heMem : hostIn (M.face d) ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
    rw [← hostPath_ins (fringe d) _ _ (W.paths d dB)]; simp
  have hdMem : hostIn d ∈ hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut := by
    have pe := W.paths _ eB
    rw [fe] at pe
    rw [← hostPath_ins _ _ _ pe]; simp
  -- the ribbons of the fringe leaves of `e`
  have eRib : ∀ f ∈ fringe (M.face d), ∀ x ∈ leafRibbons f,
      x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
    intro f hf x hx
    have xm := W.fringe_names eB x (List.mem_flatMap.mpr ⟨f,hf,hx⟩)
    have cls : x ∈ (fringe (M.face d)).map FringeLeaf.hostOut ++
        ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links) ∨
        x ∈ (fringe d).flatMap leafOld ++ (fringe (M.face d)).flatMap leafOld := by
      simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
      rcases hx with h | h | h | h
      · exact Or.inl (List.mem_append_left _ (h ▸ List.mem_map_of_mem hf))
      · exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafOld,h]⟩))
      · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,h⟩))
      · exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafOld,h]⟩))
    rcases cls with h | h
    · refine old_keep x xm (notPD x (fun v => ?_)) (viaM _ _ h (fun v => by
        simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
        (masterY x (inMaster _ _ h (fun v => by
          simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega)))
      have c := cnt v _ x h
      simp only [hmaster,List.count_append,List.count_cons,List.count_nil] at c ⊢; omega
    · have out := oldOut x h
      refine old_keep x xm (fun hP => out ?_) (fun hS => out ?_) (fun hY => ysOld d (by simp) x hY h)
      · rcases List.mem_cons.mp hP with hP | hP
        · rw [hP]; simp [hmaster]
        · rcases pathInternal_mem (fringe d) hP with hP | hP <;> simp [hmaster,hP]
      · simp only [hSL,List.mem_append] at hS
        simp only [hmaster,List.mem_append]
        tauto
  -- the ribbons of the moved leaves of `d`
  have dRib : ∀ g ∈ shiftPath (hostIn d) (hostName (M.name d))
      ((fringe d).map (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld)))), ∀ x ∈ leafRibbons g,
      x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x =
          macroWord (T.passOpt (T.permCopy (T.insertHostCopy (m.extendWords [.empty])
            (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
            (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
            (legs (M.vertex (M.face d))) (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))) (M.shore d)
            (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (linkEnd (root d) (stem d))
                (hostIn d) (hostIn (M.face d))
            (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length) x := by
    intro g hg x hx
    have hfd : fringe d ≠ [] := fun h => by simp [h,shiftPath] at hg
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T g x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    have vIn := n₄.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))))))))
    have mem := wf₄.ports v vIn p hp'
    have perm := shift_ribbons_perm (passName b 0 5 ((fringe d).flatMap leafOld))
        (hostName (M.name d)) (hostIn d) (fringe d) hfd
    have hx' := perm.subset (List.mem_flatMap.mpr ⟨g,hg,hx⟩)
    rcases List.mem_cons.mp hx' with h | h
    · have o := pdOld p.1 (by rw [h]; exact List.mem_cons_self)
      exact Kf _ mem (fun h' => by
        rcases legsLa _ (List.dropLast_subset _ h') with h' | h'
        · exact o.2.1 (by simp only [hSL,List.mem_append,h',true_or])
        · exact notS _ o.1 0 0 h') (fun h' => by
        rcases sndLa _ h' with h' | h'
        · exact o.2.2 h'
        · exact notS _ o.1 0 2 h') (fun h' => by
        rcases List.mem_append.mp h' with h' | h'
        · exact o.2.1 (by simp only [hSL,List.mem_append,h',true_or,or_true])
        · rcases List.mem_cons.mp h' with h' | h'
          · exact notS _ o.1 5 _ h'
          · exact o.2.1 (by simp only [hSL,List.mem_append,h',true_or,or_true]))
    · rcases List.mem_append.mp h with h | h
      · have o := pdOld p.1 (List.mem_cons_of_mem _ h)
        exact Kf _ mem (fun h' => by
          rcases legsLa _ (List.dropLast_subset _ h') with h' | h'
          · exact o.2.1 (by simp only [hSL,List.mem_append,h',true_or])
          · exact notS _ o.1 0 0 h') (fun h' => by
          rcases sndLa _ h' with h' | h'
          · exact o.2.2 h'
          · exact notS _ o.1 0 2 h') (fun h' => by
          rcases List.mem_append.mp h' with h' | h'
          · exact o.2.1 (by simp only [hSL,List.mem_append,h',true_or,or_true])
          · rcases List.mem_cons.mp h' with h' | h'
            · exact notS _ o.1 5 _ h'
            · exact o.2.1 (by simp only [hSL,List.mem_append,h',true_or,or_true]))
      · obtain ⟨y,-,hy⟩ := List.mem_map.mp h
        rw [← hy] at mem ⊢
        obtain ⟨n1,n2⟩ := newOutL (5 + ((fringe d).flatMap leafOld).idxOf y) (by omega) (by omega)
        exact Kf _ mem n1 n2 (newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega)))
  -- the names of the state: the old ones below the base, the new ones of the steps 0, 1 and 6
  have bigNd : (master ++ ((fringe d).flatMap leafOld ++ (fringe (M.face d)).flatMap leafOld)).Nodup :=
    List.nodup_append.mpr ⟨ndM,ndOld,fun a ha c hc h => oldOut c hc (h ▸ ha)⟩
  have splitE := fun v => (leafRibbons_split (fringe (M.face d))).count_eq v
  have cLby := fun v => cnt v _ _ (linkEnd_mem (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))
  have cLe := fun v => cnt v _ _ (linkEnd_mem (root (M.face d)) (stem (M.face d)))
  have cLd := fun v => cnt v _ _ (linkEnd_mem (root d) (stem d))
  have pairNd : ∀ (P : List (ℕ × ℕ)), P.Nodup → (P.map fun q => sweepName b q.1 q.2).Nodup := fun P nd =>
    nd.map fun q q' h => Prod.ext (sweepName_injective b h).1 (sweepName_injective b h).2
  have sideList : coreNames (tag1SideY M legs root stem d b) (graftNames (leafSide (root d) La b 1))
      (hostIn (M.face d)) ++ (hostName (M.name (M.face d)) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons) =
      [sweepName b 6 1,linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.face d)) (stem (M.face d)),sweepName b 6 0,sweepName b 6 2,sweepName b 0 4,
        hostName (M.name (M.rot (M.rot (M.face d)))),sweepName b 1 0,linkEnd (root d) La,sweepName b 1 1,
        sweepName b 1 2,hostIn (M.face d)] ++
            (hostName (M.name (M.face d)) :: ((fringe (M.face d)).flatMap leafRibbons ++
          (shiftPath (hostIn d) (hostName (M.name d))
            ((fringe d).map (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld))))).flatMap leafRibbons)) := by
    simp only [coreNames,graftNames,tag1SideY,leafSide,tag1Interval,List.flatMap_append]; rfl
  have names8 : (coreNames (tag1SideY M legs root stem d b) (graftNames (leafSide (root d) La b 1))
      (hostIn (M.face d)) ++ (hostName (M.name (M.face d)) ::
          (tag1Interval M hostIn fringe d b).flatMap leafRibbons)).Nodup ∧
      ∀ x ∈ coreNames (tag1SideY M legs root stem d b) (graftNames (leafSide (root d) La b 1)) (hostIn (M.face d)) ++
        (hostName (M.name (M.face d)) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons),
        x < b ∨ ∃ k j, x = sweepName b k j ∧ ((k = 6 ∧ j ≤ 2) ∨ k = 1 ∨ k = 0) := by
    rw [sideList]
    by_cases hfd : fringe d = []
    · have hie : hostIn (M.face d) = hostName (M.name d) := by
        have p := W.paths d dB; rw [hfd] at p; exact p
      have hℓ : linkEnd (root d) La = linkEnd (root d) (stem d) := by
        rw [hLa]; simp only [passLinks,hfd,↓reduceIte]
      simp only [hfd,List.map_nil,shiftPath,List.flatMap_nil,List.append_nil,hie,hℓ]
      set OLD := [linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.face d)) (stem (M.face d)),hostName (M.name (M.rot (M.rot (M.face d)))),
        linkEnd (root d) (stem d),hostName (M.name d),hostName (M.name (M.face d))] ++
        (fringe (M.face d)).flatMap leafRibbons with hOLD
      set NEW := ([(6,1),(6,0),(6,2),(0,4),(1,0),(1,1),(1,2)] : List (ℕ × ℕ)).map
        fun q => sweepName b q.1 q.2 with hNEW
      have ndO : OLD.Nodup := nodup_of_count_le bigNd fun v => by
        have := splitE v; have := cLby v; have := cLe v; have := cLd v
        simp only [hOLD,hmaster,List.count_append,List.count_cons,List.count_nil] at *; omega
      have ndN : NEW.Nodup := pairNd _ (by simp [Prod.ext_iff])
      have oldB : ∀ x ∈ OLD, x < b := by
        intro x hx
        simp only [hOLD,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with (h | h | h | h | h | h) | h
        all_goals first
          | (rw [h]; exact below _ (W.stemNames (inB _ (by simp)) _ (List.mem_append_left _ (linkEnd_mem _ _))))
          | (rw [h]; exact below _ (hostNameIn _ (inB _ (by simp))))
          | exact below _ (W.fringe_names eB _ h)
      have newB : ∀ x ∈ NEW, b ≤ x := by
        intro x hx; obtain ⟨q,-,rfl⟩ := List.mem_map.mp hx; exact sweepName_ge _ _ _
      have ndON : (OLD ++ NEW).Nodup := List.nodup_append.mpr ⟨ndO,ndN,fun a ha c hc h => by
        have := oldB a ha; have := newB c hc; omega⟩
      have perm : ([sweepName b 6 1,linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
          linkEnd (root (M.face d)) (stem (M.face d)),sweepName b 6 0,sweepName b 6 2,sweepName b 0 4,
          hostName (M.name (M.rot (M.rot (M.face d)))),sweepName b 1 0,linkEnd (root d) (stem d),sweepName b 1 1,
          sweepName b 1 2,hostName (M.name d)] ++
          (hostName (M.name (M.face d)) :: (fringe (M.face d)).flatMap leafRibbons)).Perm (OLD ++ NEW) := by
        rw [List.perm_iff_count]; intro v
        simp only [hOLD,hNEW,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil]; omega
      refine ⟨perm.nodup_iff.mpr ndON,fun x hx => ?_⟩
      rcases List.mem_append.mp (perm.subset hx) with h | h
      · exact Or.inl (oldB x h)
      · right
        simp only [hNEW,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h <;> exact ⟨_,_,h,by omega⟩
    · have hℓ : linkEnd (root d) La = sweepName b 0 0 := by
        rw [hLa]; simp only [passLinks,hfd,↓reduceIte,linkEnd_append_single]
      rw [hℓ]
      have lp := leafRibbons_perm (fringe d) (hostName (M.name d)) hfd
      rw [pathFinish_of_hostPath (fringe d) _ _ (W.paths d dB)] at lp
      have lpc := fun v => lp.count_eq v
      have sp := shift_ribbons_perm (passName b 0 5 ((fringe d).flatMap leafOld))
          (hostName (M.name d)) (hostIn d) (fringe d) hfd
      have spc := fun v => sp.count_eq v
      have splitD := fun v => (leafRibbons_split (fringe d)).count_eq v
      have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
      set OLD := [linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.face d)) (stem (M.face d)),hostName (M.name (M.rot (M.rot (M.face d)))),
        hostIn (M.face d),hostName (M.name (M.face d))] ++
        (fringe (M.face d)).flatMap leafRibbons ++ (hostName (M.name d) :: pathInternal (fringe d)) with hOLD
      set NP : List (ℕ × ℕ) := [(6,1),(6,0),(6,2),(0,4),(1,0),(0,0),(1,1),(1,2)] ++
        ((fringe d).flatMap leafOld).map (fun y => (0,5 + ((fringe d).flatMap leafOld).idxOf y)) with hNP
      set NEW := NP.map fun q => sweepName b q.1 q.2 with hNEW
      have newEq : NEW = [sweepName b 6 1,sweepName b 6 0,sweepName b 6 2,sweepName b 0 4,
          sweepName b 1 0,sweepName b 0 0,sweepName b 1 1,sweepName b 1 2] ++
          ((fringe d).flatMap leafOld).map (passName b 0 5 ((fringe d).flatMap leafOld)) := by
        simp [hNEW,hNP,List.map_map,Function.comp_def,passName]
      have ndO : OLD.Nodup := nodup_of_count_le bigNd fun v => by
        have := splitE v; have := splitD v; have := lpc v; have := cLby v; have := cLe v
        simp only [hOLD,hmaster,List.count_append,List.count_cons,List.count_nil] at *; omega
      have ndN : NEW.Nodup := by
        refine pairNd _ (List.nodup_append.mpr ⟨by simp [Prod.ext_iff],
          olds_d.map_on fun a ha c _ h => (List.idxOf_inj ha).mp (Nat.add_left_cancel (congrArg Prod.snd h)),?_⟩)
        intro a ha c hc h
        subst h
        obtain ⟨y,-,rfl⟩ := List.mem_map.mp hc
        have key : ∀ q ∈ ([(6,1),(6,0),(6,2),(0,4),(1,0),(0,0),(1,1),(1,2)] : List (ℕ × ℕ)), q.1 ≠ 0 ∨ q.2 < 5 := by
          intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rcases key _ ha with h | h
        · exact h rfl
        · exact (Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_right 5 _) h)).elim
      have oldB : ∀ x ∈ OLD, x < b := by
        intro x hx
        simp only [hOLD,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with ((h | h | h | h | h) | h) | h | h
        all_goals first
          | (rw [h]; exact below _ (W.stemNames (inB _ (by simp)) _ (List.mem_append_left _ (linkEnd_mem _ _))))
          | (rw [h]; exact below _ (hostNameIn _ (inB _ (by simp))))
          | (rw [h]; exact below _ (hostInIn _ eB))
          | exact below _ (W.fringe_names eB _ h)
          | exact below _ (W.fringe_names dB _ ((pathInternal_sublist _).subset h))
      have newB : ∀ x ∈ NEW, b ≤ x := by
        intro x hx; obtain ⟨q,-,rfl⟩ := List.mem_map.mp hx; exact sweepName_ge _ _ _
      have ndON : (OLD ++ NEW).Nodup := List.nodup_append.mpr ⟨ndO,ndN,fun a ha c hc h => by
        have := oldB a ha; have := newB c hc; omega⟩
      have perm : ([sweepName b 6 1,linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
          linkEnd (root (M.face d)) (stem (M.face d)),sweepName b 6 0,sweepName b 6 2,sweepName b 0 4,
          hostName (M.name (M.rot (M.rot (M.face d)))),sweepName b 1 0,sweepName b 0 0,sweepName b 1 1,
          sweepName b 1 2,hostIn (M.face d)] ++
          (hostName (M.name (M.face d)) :: ((fringe (M.face d)).flatMap leafRibbons ++
            (shiftPath (hostIn d) (hostName (M.name d))
              ((fringe d).map (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld))))).flatMap leafRibbons))).Perm
          (OLD ++ NEW) := by
        rw [newEq,List.perm_iff_count]; intro v
        have := spc v
        simp only [hOLD,List.count_append,List.count_cons,List.count_nil] at *; omega
      refine ⟨perm.nodup_iff.mpr ndON,fun x hx => ?_⟩
      rcases List.mem_append.mp (perm.subset hx) with h | h
      · exact Or.inl (oldB x h)
      · right
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        refine ⟨q.1,q.2,rfl,?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with h | h | h | h | h | h | h | h <;> rw [h] <;> simp
        · obtain ⟨y,-,rfl⟩ := List.mem_map.mp hq; simp
  -- the words of the leaf
  have hn₅ := n₅
  have gIn : ∀ x ∈ graftNames (leafSide (root d) La b 1), x ∈
      (T.leafPrepare (T.passOpt (T.permCopy (T.insertHostCopy (m.extendWords [.empty])
        (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
        (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
        (legs (M.vertex (M.face d))) (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))) (M.shore d)
        (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (linkEnd (root d) (stem d))
            (hostIn d) (hostIn (M.face d))
        (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length) (M.shore d) (root d)
        La b 1 m.1.length).2.1.map Prod.fst := by
    intro x hx
    have port_in : x ∈ portList (T.graftSideNodes (M.shore d) (leafSide (root d) La b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d))) (hostIn (M.face d))) := by
      rw [T.portList_graftSideNodes]
      simp only [graftNames,List.mem_cons,List.not_mem_nil,or_false] at hx
      simp only [List.mem_cons,List.mem_append]
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    exact Macro.portList_mem _ wf₅ ((List.sublist_append_left _ _).subperm.trans hn₅.symm.subperm) port_in
  have gKeep : ∀ x ∈ graftNames (leafSide (root d) La b 1),
      macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x = macroWord (T.leafPrepare (T.passOpt
        (T.permCopy (T.insertHostCopy (m.extendWords [.empty])
        (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
        (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
        (legs (M.vertex (M.face d))) (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))) (M.shore d)
        (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (linkEnd (root d) (stem d))
            (hostIn d) (hostIn (M.face d))
        (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length) (M.shore d) (root d)
        La b 1 m.1.length) x := by
    intro x hx
    refine (keep₈ x (gIn x hx) ?_).2
    simp only [graftNames,leafSide,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact newOutY _ (sweepName_ge _ _ _) (ne5 1 _ (by omega))
    · by_cases hfd : fringe d = []
      · have hℓ : linkEnd (root d) La = linkEnd (root d) (stem d) := by
          rw [hLa]; simp only [passLinks,hfd,↓reduceIte]
        rw [hℓ]
        have lt := legsBelow d (by simp) _ (linkEnd_mem _ _)
        intro h
        rcases List.mem_append.mp h with h | h
        · exact disj ndM (A := linkLegs (root d) (stem d)) (B := linkLegs (root (M.face d)) (stem (M.face d)))
            (fun v => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega)
            _ (linkEnd_mem _ _) h
        · rcases List.mem_cons.mp h with h | h
          · exact notS _ lt 5 _ h
          · exact disj ndM (A := linkLegs (root d) (stem d))
              (B := linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))
              (fun v => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega)
              _ (linkEnd_mem _ _) h
      · have hℓ : linkEnd (root d) La = sweepName b 0 0 := by
          rw [hLa]; simp only [passLinks,hfd,↓reduceIte,linkEnd_append_single]
        rw [hℓ]
        exact newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega))
    · exact newOutY _ (sweepName_ge _ _ _) (ne5 1 _ (by omega))
    · exact newOutY _ (sweepName_ge _ _ _) (ne5 1 _ (by omega))
  refine ⟨val₄.trans (val₅.trans val₈),Z,⟨wf₈,?_,?_,?_,?_,?_,?_,?_,?_,fun x hx => (fresh₈ x hx).imp_right
    fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩,⟨emp₈,len₈⟩,
    T.graftSide_vports _ _ _ _,T.graftSide_vnames _ _ _ _⟩,?_,fun o ho => absurd ho List.not_mem_nil⟩
  · -- the nodes
    refine (show (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2.Perm _ from n₈).trans ?_
    simp only [sideNodes,tag1SideY,tag1Interval,hse,List.flatMap_append,LiveMap.cornerOf,LiveMap.cornerLabel_eq]
    rw [W.ends _ eB,W.ends _ byB]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  · -- the host path
    simp only [tag1Interval]
    have pe := W.paths _ eB
    rw [fe] at pe
    by_cases hfd : fringe d = []
    · simp only [hfd,List.map_nil,shiftPath,List.append_nil,passIn,↓reduceIte]; exact pe
    · simp only [passIn,hfd,↓reduceIte]
      refine hostPath_append _ _ _ _ _ pe (hostPath_shift _ _ (hostName (M.name d)) (hostIn (M.face d)) _
        (by simpa using hfd) (hostPath_rename _ _ _ _ (W.paths d dB)))
  · -- the words of the hub
    simp only [SideWords,tag1SideY]
    obtain ⟨u2in,u2w⟩ := uw₄
    obtain ⟨n1,n2⟩ := newOutL 4 (by omega) (by omega)
    have ku := Kf _ u2in n1 n2 (newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega)))
    have kb := old_keep _ (hostNameIn _ byB)
      (notPD _ (fun v => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
      (notSL _ (fun v => by simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
      (masterY _ (by simp [hmaster]))
    refine ⟨words₈ _ (by simp),words₈ _ (by simp),words₈ _ (by simp),wy₈,old₈,based₈,?_,?_⟩
    · rw [ku.2]; exact u2w
    · rw [kb.2]; exact W.hostWord _ byB
  · -- the host ribbons of the face
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h <;> rw [h]
    · have mem : hostIn (M.face d) ∈ _ := wf₄.ports _ (n₄.symm.subset (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))) (hostIn (M.face d),false) (by simp [cornerNode])
      have lt := below _ (hostInIn _ eB)
      have nS := viaM _ _ heMem (fun v => by
        simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega)
      have nY := masterY _ (inMaster _ _ heMem (fun v => by
        simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
      rw [(Kf _ mem (fun h' => by
        rcases legsLa _ (List.dropLast_subset _ h') with h' | h'
        · exact nS (by simp only [hSL,List.mem_append,h',true_or])
        · exact notS _ lt 0 0 h') (fun h' => by
        rcases sndLa _ h' with h' | h'
        · exact nY h'
        · exact notS _ lt 0 2 h') (fun h' => by
        rcases List.mem_append.mp h' with h' | h'
        · exact nS (by simp only [hSL,List.mem_append,h',true_or,or_true])
        · rcases List.mem_cons.mp h' with h' | h'
          · exact notS _ lt 5 _ h'
          · exact nS (by simp only [hSL,List.mem_append,h',true_or,or_true]))).2]
      exact he₄
    · have kb := old_keep _ (hostNameIn _ eB)
        (notPD _ (fun v => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
        (notSL _ (fun v => by simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
        (masterY _ (by simp [hmaster]))
      rw [kb.2]; exact W.hostWord _ eB
    · have mem : passIn (fringe d) (hostIn d) (hostName (M.name d)) ∈ _ := wf₄.ports _ (n₄.symm.subset
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))
        (passIn (fringe d) (hostIn d) (hostName (M.name d)),false) (by simp [cornerNode])
      have ex : passIn (fringe d) (hostIn d) (hostName (M.name d)) < b ∧
          passIn (fringe d) (hostIn d) (hostName (M.name d)) ∉ SL ∧
          passIn (fringe d) (hostIn d) (hostName (M.name d)) ∉ chainYs (stem d) := by
        by_cases hfd : fringe d = []
        · simp only [passIn,hfd,↓reduceIte]
          exact ⟨below _ (hostInIn _ dB),viaM _ _ hdMem (fun v => by
            simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega),
            masterY _ (inMaster _ _ hdMem (fun v => by
              simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega))⟩
        · simp only [passIn,hfd,↓reduceIte]
          exact ⟨below _ (hostNameIn _ dB),notSL _ (fun v => by
            simp only [hSL,hmaster,List.count_append,List.count_cons,List.count_nil]; omega),
            masterY _ (by simp [hmaster])⟩
      rw [(Kf _ mem (fun h' => by
        rcases legsLa _ (List.dropLast_subset _ h') with h' | h'
        · exact ex.2.1 (by simp only [hSL,List.mem_append,h',true_or])
        · exact notS _ ex.1 0 0 h') (fun h' => by
        rcases sndLa _ h' with h' | h'
        · exact ex.2.2 h'
        · exact notS _ ex.1 0 2 h') (fun h' => by
        rcases List.mem_append.mp h' with h' | h'
        · exact ex.2.1 (by simp only [hSL,List.mem_append,h',true_or,or_true])
        · rcases List.mem_cons.mp h' with h' | h'
          · exact notS _ ex.1 5 _ h'
          · exact ex.2.1 (by simp only [hSL,List.mem_append,h',true_or,or_true]))).2]
      exact win₄
  · -- the host ribbons after the leaves
    simp only [tag1Interval]
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · rw [(eRib f hf f.hostOut (by simp [leafRibbons])).2]; exact W.hostOutWord _ eB f hf
    · rw [(dRib f hf f.hostOut (by simp [leafRibbons])).2]; exact (leaves₄ f hf).1
  · -- the leaves
    simp only [tag1Interval]
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨mem,fl,ch,oi,ba⟩ := W.leaves _ eB f hf
      exact ⟨LeafShape.congr T ⟨mem,fl,ch,oi⟩ (fun x hx => (eRib f hf x hx).2),
        by rw [(eRib f hf f.input (by simp [leafRibbons])).2]; exact ba⟩
    · obtain ⟨-,sh,ba⟩ := leaves₄ f hf
      exact ⟨LeafShape.congr T sh (fun x hx => (dRib f hf x hx).2),
        by rw [(dRib f hf f.input (by simp [leafRibbons])).2]; exact ba⟩
  · exact names8.1
  · intro o ho hx
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨j',hj',e'⟩ := othJ o ho
      rcases names8.2 o hx with h | ⟨k,j,e,h⟩
      · rw [e'] at h; have := sweepName_ge b 6 j'; omega
      · rw [e'] at e
        have := sweepName_injective b e; omega
    · exact absurd ho List.not_mem_nil
  · -- the words of the leaf
    obtain ⟨wℓ,wn,wy,wo,wb⟩ := words₅
    rw [hse]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [gKeep _ (by simp [graftNames])]; exact wℓ
    · rw [gKeep _ (by simp [graftNames])]; exact wn
    · rw [gKeep _ (by simp [graftNames]),gKeep _ (by simp [graftNames])]; exact wy
    · rw [gKeep _ (by simp [graftNames])]; exact wo
    · rw [gKeep _ (by simp [graftNames])]; exact wb

end ReplayTable

end SymPlGH.Record.Direct
