module

public import SymPlGH.Even.Direct.Bigon.BigonPrepareY

/-!
# The state of the sweep after the preparation of the black bigon move

See Lemma 14.9. On a written state at a black bigon `d`, `e = face d`, the drawing
`tag1Prepare` holds a state of the sweep at the step `8` (`tag1Prepare_state`): the endpoint at `y` (shore of `e`)
first, the endpoint at `x` second, the interval of the fringe leaves of `e` followed by the leaves of `d` moved by the
pass, and its value is that of the written state.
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

/-- **The words kept through the preparation** (Lemma 14.9): a ribbon after the pass that is no leg of the four stems
and none of the two auxiliary legs keeps its word to the prepared drawing. -/
theorem tag1Prepare_keep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    ∀ x ∈ m₄.2.1.map Prod.fst, x ∉ linkLegs (root d) (stem d) ++ sweepName b 2 1 :: linkLegs (root bx) (stem bx) →
      x ∉ linkLegs (root e) (stem e) ++ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
        linkLegs (root ay) (stem ay) →
      x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord m₄ x := by
  intro e bx ay sd m₁ m₂ m₃ σ m₄ x hx h₁ h₂
  obtain ⟨-,-,-,keep₆,-,-,-,-,-,-,-,-,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,keep₈,-,-,-,-,-,-,-,-,-⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have k₆ := keep₆ x hx h₁
  have k₈ := keep₈ x k₆.1 h₂
  exact ⟨k₈.1,k₈.2.trans k₆.2⟩

set_option maxHeartbeats 1600000 in
/-- **The state of the sweep after the preparation** (Lemma 14.9): on a written state at a black bigon, the prepared
drawing has the value of the state and holds a state of the sweep at the step `8`. -/
theorem tag1Prepare_state (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag1Prepare M hostIn legs root stem fringe d b m) ∧
    ∃ X, T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X := by
  have P := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Xs := T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Ys := T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Kf := T.tag1Prepare_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at P Xs Ys Kf
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se',sbx,sby,vx,vy⟩ :=
    blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hse : (!M.shore (M.face d)) = M.shore d := by rw [se']; simp
  obtain ⟨-,wf₄,⟨Z₄,n₄⟩,keep₄,names₄,-,win₄,leaves₄,-,-,uw₄,he₄,-⟩ := P
  obtain ⟨-,wf₆,⟨Z₆,n₆⟩,keep₆,-,words₆,wy₆,old₆,based₆,othxJ,othxNd,-,-,-⟩ := Xs
  obtain ⟨val₈,wf₈,⟨Z,n₈⟩,keep₈,fresh₈,words₈,wy₈,old₈,based₈,othJ,othNd,emp₈,len₈,-⟩ := Ys
  obtain ⟨-,-,aye,-,-⟩ := bb.afterFace W.coloured W.shored
  obtain ⟨px₂,py₂⟩ := tag1_legsPerm M legs root d hrx hry
  obtain ⟨-,ndM,ysOut,oldOut,ysNd,ndOld,ysOld,-⟩ := blackBigon_separation T m hostIn legs physical old root stem
    fringe W d bb (M.rot (M.rot (M.face d))) byB vby aye (tag1OthersX M legs root d) (tag1OthersY M legs root d) px₂ py₂
  have disj : ∀ {L A B : List ℕ}, L.Nodup → (∀ v, A.count v + B.count v ≤ L.count v) → ∀ x ∈ A, x ∉ B :=
    fun nd h x hA hB => List.disjoint_of_nodup_append (nodup_of_count_le nd fun v => by
      rw [List.count_append]; exact h v) hA hB
  have below : ∀ x ∈ m.2.1.map Prod.fst, x < b := hb
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  -- the old ribbons keep their words through the preparation
  have old_keep : ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
        (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) →
      x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
    intro x hx h0 hS
    have k := keep₄ x hx h0
    have lt := below x hx
    have k' := Kf x k.1 (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact hS (by simp only [List.mem_append]; tauto)
      · rcases List.mem_cons.mp h with h | h
        · exact notS x lt 2 1 h
        · exact hS (by simp only [List.mem_append]; tauto)) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact hS (by simp only [List.mem_append]; tauto)
      · rcases List.mem_cons.mp h with h | h
        · exact notS x lt 5 _ h
        · exact hS (by simp only [List.mem_append]; tauto))
    exact ⟨k'.1,k'.2.trans k.2⟩
  -- the stem legs are old
  have legsBelow : ∀ i ∈ [d,M.face d,M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))],
      ∀ x ∈ linkLegs (root i) (stem i), x < b := fun i hi x hx =>
    below x (W.stemNames (inB i hi) x (List.mem_append_left _ hx))
  -- the new ribbons are not stem legs
  have newOutX : ∀ x, b ≤ x → x ≠ sweepName b 2 1 → x ∉ linkLegs (root d) (stem d) ++ sweepName b 2 1 ::
      linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) := by
    intro x hx h21 h
    rcases List.mem_append.mp h with h | h
    · have := legsBelow d (by simp) x h; omega
    · rcases List.mem_cons.mp h with h | h
      · exact h21 h
      · have := legsBelow _ (by simp) x h; omega
  have newOutY : ∀ x, b ≤ x → x ≠ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) →
      x ∉ linkLegs (root (M.face d)) (stem (M.face d)) ++ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
    intro x hx h51 h
    rcases List.mem_append.mp h with h | h
    · have := legsBelow _ (by simp) x h; omega
    · rcases List.mem_cons.mp h with h | h
      · exact h51 h
      · have := legsBelow _ (by simp) x h; omega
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
  have notPD : ∀ {L : List ℕ}, L.Nodup → ∀ x, (∀ v, [x].count v + (hostName (M.name d) ::
      ((fringe d).map FringeLeaf.hostOut ++ (fringe d).flatMap fun f => linkLegs f.leg f.links)).count v ≤ L.count v) →
      x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro L nd x h hx
    refine disj nd h x List.mem_cons_self ?_
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (pathInternal_mem (fringe d) hx))
  have notSL : ∀ {L : List ℕ}, L.Nodup → ∀ x, (∀ v, [x].count v + (linkLegs (root d) (stem d) ++
      linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ++
      linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d))))).count v ≤ L.count v) →
      x ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := fun nd x h =>
    disj nd h x List.mem_cons_self
  have cnt : ∀ (v : ℕ) (L : List ℕ) (x : ℕ), x ∈ L → [x].count v ≤ L.count v := fun v L x hx => by
    by_cases h : x = v
    · subst h; simp only [List.count_singleton_self]; exact List.count_pos_iff.mpr hx
    · simp [List.count_singleton,h]
  have outX : ∀ x, x < b → x ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) →
      x ∉ linkLegs (root d) (stem d) ++ sweepName b 2 1 ::
        linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) := by
    intro x lt hS h
    rcases List.mem_append.mp h with h | h
    · exact hS (by simp only [List.mem_append]; tauto)
    · rcases List.mem_cons.mp h with h | h
      · exact notS x lt 2 1 h
      · exact hS (by simp only [List.mem_append]; tauto)
  have outY : ∀ x, x < b → x ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) →
      x ∉ linkLegs (root (M.face d)) (stem (M.face d)) ++
        sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
          linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
    intro x lt hS h
    rcases List.mem_append.mp h with h | h
    · exact hS (by simp only [List.mem_append]; tauto)
    · rcases List.mem_cons.mp h with h | h
      · exact notS x lt 5 _ h
      · exact hS (by simp only [List.mem_append]; tauto)
  have ne25 : ∀ k j, k ≠ 2 → sweepName b k j ≠ sweepName b 2 1 := fun k j hk h => hk (sweepName_injective b h).1
  have ne5 : ∀ k j, k ≠ 5 → sweepName b k j ≠ sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) :=
    fun k j hk h => hk (sweepName_injective b h).1
  have legsApartY : ∀ x ∈ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d)))), x ∉ linkLegs (root (M.face d)) (stem (M.face d)) ++
        sweepName b 5 (2 * (tag1OthersY M legs root d).length + 1) ::
          linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
    intro x hx h
    have lt : x < b := by
      rcases List.mem_append.mp hx with hx | hx
      · exact legsBelow d (by simp) x hx
      · exact legsBelow _ (by simp) x hx
    have dj := disj ndM (A := linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d))))) (B := linkLegs (root (M.face d)) (stem (M.face d)) ++
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))
      (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega) x hx
    rcases List.mem_append.mp h with h | h
    · exact dj (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact notS x lt 5 _ h
      · exact dj (List.mem_append_right _ h)
  -- the host ribbon written by the last corner of the face of `d`
  have heMem : hostIn (M.face d) ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
    rw [← hostPath_ins (fringe d) _ _ (W.paths d dB)]; simp
  have hdMem : hostIn d ∈ hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut := by
    have pe := W.paths _ eB
    rw [fe] at pe
    rw [← hostPath_ins _ _ _ pe]; simp
  have viaM : ∀ (L : List ℕ) (x : ℕ), x ∈ L → (∀ v, L.count v + (linkLegs (root d) (stem d) ++
      linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ++
      linkLegs (root (M.face d)) (stem (M.face d)) ++ linkLegs (root (M.rot (M.rot (M.face d))))
        (stem (M.rot (M.rot (M.face d))))).count v ≤ (linkLegs (root d) (stem d) ++
      linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ++
      linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ++
      tag1OthersX M legs root d ++ tag1OthersY M legs root d ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) ++
      [hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostName (M.name (M.rot (M.rot (M.face d))))] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++
      ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links)).count v) →
      x ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
        (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) :=
    fun L x hx h => disj ndM h x hx
  have pdOld : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x < b ∧ x ∉ linkLegs (root d) (stem d) ++
      linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ++
      linkLegs (root (M.face d)) (stem (M.face d)) ++ linkLegs (root (M.rot (M.rot (M.face d))))
        (stem (M.rot (M.rot (M.face d)))) := by
    intro x hx
    have mem : x ∈ hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
        (fringe d).flatMap fun f => linkLegs f.leg f.links) := by
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (pathInternal_mem (fringe d) hx))
    refine ⟨?_,viaM _ _ mem (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega)⟩
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact below _ (hostNameIn _ dB)
    · exact below _ (W.fringe_names dB x ((pathInternal_sublist _).subset hx))
  -- the ribbons of the fringe leaves of `e`
  have eRib : ∀ f ∈ fringe (M.face d), ∀ x ∈ leafRibbons f,
      x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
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
    · refine old_keep x xm (notPD ndM x (fun v => ?_)) (viaM _ _ h (fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil]; omega))
      have c := cnt v _ x h
      simp only [List.count_append,List.count_cons,List.count_nil] at c ⊢; omega
    · have out := oldOut x h
      refine old_keep x xm (fun hP => out ?_) (fun hS => out ?_)
      · rcases List.mem_cons.mp hP with hP | hP
        · rw [hP]; simp
        · rcases pathInternal_mem (fringe d) hP with hP | hP <;> simp [hP]
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hS))))))
  set D₄ := T.passOpt (T.permCopy (T.permCopy (T.insertHostCopy (T.insertHostCopy (m.extendWords [.empty])
    (T.L.corner (M.shore d)) (legName (M.name (M.rotBefore (M.pair (M.face d)))))
    (hostIn (M.rotBefore (M.pair (M.face d)))) (hostName (M.name (M.rotBefore (M.pair (M.face d)))))
    (sweepName b 0 3)) (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
    (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
    (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d)))) (legs (M.vertex (M.face d)))
    (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))) (M.shore d)
    (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
    (linkEnd (root d) (stem d)) (hostIn d) (hostIn (M.face d)) (hostName (M.name d)) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2) m.1.length with hD₄
  -- the ribbons of the moved leaves of `d`
  have dRib : ∀ g ∈ shiftPath (hostIn d) (hostName (M.name d))
      ((fringe d).map (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld)))), ∀ x ∈ leafRibbons g,
      x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord D₄ x := by
    intro g hg x hx
    have hfd : fringe d ≠ [] := fun h => by simp [h,shiftPath] at hg
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T g x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    have vIn := n₄.symm.subset (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))))))))))
    have mem := wf₄.ports v vIn p hp'
    have perm := shift_ribbons_perm (passName b 0 5 ((fringe d).flatMap leafOld)) (hostName (M.name d)) (hostIn d)
      (fringe d) hfd
    have hx' := perm.subset (List.mem_flatMap.mpr ⟨g,hg,hx⟩)
    rcases List.mem_cons.mp hx' with h | h
    · have o := pdOld p.1 (by rw [h]; exact List.mem_cons_self)
      exact Kf _ mem (outX _ o.1 o.2) (outY _ o.1 o.2)
    · rcases List.mem_append.mp h with h | h
      · have o := pdOld p.1 (List.mem_cons_of_mem _ h)
        exact Kf _ mem (outX _ o.1 o.2) (outY _ o.1 o.2)
      · obtain ⟨y,-,hy⟩ := List.mem_map.mp h
        rw [← hy] at mem ⊢
        exact Kf _ mem (newOutX _ (sweepName_ge _ _ _) (ne25 0 _ (by omega)))
          (newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega)))
  -- the names of the state: the old ones below the base, the new ones of the steps 0, 3 and 6
  have bigNd : (linkLegs (root d) (stem d) ++
      linkLegs (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))) ++
      linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ++
      tag1OthersX M legs root d ++ tag1OthersY M legs root d ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) ++
      [hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostName (M.name (M.rot (M.rot (M.face d))))] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++
      ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links) ++
      ((fringe d).flatMap leafOld ++ (fringe (M.face d)).flatMap leafOld)).Nodup :=
    List.nodup_append.mpr ⟨ndM,ndOld,fun a ha c hc h => oldOut c hc (h ▸ ha)⟩
  have splitE := fun v => (leafRibbons_split (fringe (M.face d))).count_eq v
  have splitD := fun v => (leafRibbons_split (fringe d)).count_eq v
  have cLby := fun v => cnt v _ _ (linkEnd_mem (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))))
  have cLe := fun v => cnt v _ _ (linkEnd_mem (root (M.face d)) (stem (M.face d)))
  have cLbx := fun v => cnt v _ _ (linkEnd_mem (root (M.rotBefore (M.pair (M.face d))))
    (stem (M.rotBefore (M.pair (M.face d)))))
  have cLd := fun v => cnt v _ _ (linkEnd_mem (root d) (stem d))
  have pairNd : ∀ (P : List (ℕ × ℕ)), P.Nodup → (P.map fun q => sweepName b q.1 q.2).Nodup := fun P nd =>
    nd.map fun q q' h => Prod.ext (sweepName_injective b h).1 (sweepName_injective b h).2
  have sideList : sideNames (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (hostIn (M.face d)) ++ (hostName (M.name (M.face d)) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons) =
      [sweepName b 6 1,linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.face d)) (stem (M.face d)),sweepName b 6 0,sweepName b 6 2,sweepName b 0 4,
        hostName (M.name (M.rot (M.rot (M.face d)))),
        sweepName b 3 (2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length + 1),
        linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))),
        linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
        sweepName b 3 (2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length),
        sweepName b 3 (2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length + 2),
        sweepName b 0 3,hostName (M.name (M.rotBefore (M.pair (M.face d)))),
        hostIn (M.face d)] ++ (hostName (M.name (M.face d)) :: ((fringe (M.face d)).flatMap leafRibbons ++
          (shiftPath (hostIn d) (hostName (M.name d))
            ((fringe d).map (renameLeaf (passName b 0 5 ((fringe d).flatMap leafOld))))).flatMap leafRibbons)) := by
    simp only [tag1Interval,List.flatMap_append]; rfl
  have names8 : (sideNames (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
      (hostIn (M.face d)) ++
        (hostName (M.name (M.face d)) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons)).Nodup ∧
      ∀ x ∈ sideNames (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d)) ++
        (hostName (M.name (M.face d)) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons),
        x < b ∨ ∃ k j, x = sweepName b k j ∧ ((k = 6 ∧ j ≤ 2) ∨
          (k = 3 ∧ 2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length ≤ j ∧
            j ≤ 2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length + 2) ∨
          k = 0) := by
    rw [sideList]
    generalize ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length = R
    by_cases hfd : fringe d = []
    · have hie : hostIn (M.face d) = hostName (M.name d) := by
        have p := W.paths d dB; rw [hfd] at p; exact p
      simp only [hfd,List.map_nil,shiftPath,List.flatMap_nil,List.append_nil,passLinks,↓reduceIte,hie]
      set OLD := [linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.face d)) (stem (M.face d)),hostName (M.name (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))),
        linkEnd (root d) (stem d),hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostName (M.name d),
        hostName (M.name (M.face d))] ++ (fringe (M.face d)).flatMap leafRibbons with hOLD
      set NEW := ([(6,1),(6,0),(6,2),(0,4),(3,2 * R + 1),(3,2 * R),(3,2 * R + 2),(0,3)] :
        List (ℕ × ℕ)).map fun q => sweepName b q.1 q.2 with hNEW
      have ndO : OLD.Nodup := nodup_of_count_le bigNd fun v => by
        have := splitE v; have := cLby v; have := cLe v; have := cLbx v; have := cLd v
        simp only [hOLD,List.count_append,List.count_cons,List.count_nil] at *; omega
      have ndN : NEW.Nodup := pairNd _ (by simp [Prod.ext_iff])
      have oldB : ∀ x ∈ OLD, x < b := by
        intro x hx
        simp only [hOLD,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with (h | h | h | h | h | h | h | h) | h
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
          hostName (M.name (M.rot (M.rot (M.face d)))),sweepName b 3 (2 * R + 1),
          linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))),
          linkEnd (root d) (stem d),sweepName b 3 (2 * R),sweepName b 3 (2 * R + 2),sweepName b 0 3,
          hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostName (M.name d)] ++
          (hostName (M.name (M.face d)) :: (fringe (M.face d)).flatMap leafRibbons)).Perm (OLD ++ NEW) := by
        rw [List.perm_iff_count]; intro v
        simp only [hOLD,hNEW,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil]; omega
      refine ⟨perm.nodup_iff.mpr ndON,fun x hx => ?_⟩
      rcases List.mem_append.mp (perm.subset hx) with h | h
      · exact Or.inl (oldB x h)
      · right
        simp only [hNEW,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h | h <;> exact ⟨_,_,h,by omega⟩
    · have hℓ : linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) =
          sweepName b 0 0 := by simp only [passLinks,hfd,↓reduceIte,linkEnd_append_single]
      rw [hℓ]
      have lp := leafRibbons_perm (fringe d) (hostName (M.name d)) hfd
      rw [pathFinish_of_hostPath (fringe d) _ _ (W.paths d dB)] at lp
      have lpc := fun v => lp.count_eq v
      have sp := shift_ribbons_perm (passName b 0 5 ((fringe d).flatMap leafOld)) (hostName (M.name d)) (hostIn d)
        (fringe d) hfd
      have spc := fun v => sp.count_eq v
      have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
      set OLD := [linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.face d)) (stem (M.face d)),hostName (M.name (M.rot (M.rot (M.face d)))),
        linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))),
        hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostIn (M.face d),hostName (M.name (M.face d))] ++
        (fringe (M.face d)).flatMap leafRibbons ++ (hostName (M.name d) :: pathInternal (fringe d)) with hOLD
      set NP : List (ℕ × ℕ) := [(6,1),(6,0),(6,2),(0,4),(3,2 * R + 1),(0,0),(3,2 * R),(3,2 * R + 2),
        (0,3)] ++ ((fringe d).flatMap leafOld).map (fun y => (0,5 + ((fringe d).flatMap leafOld).idxOf y)) with hNP
      set NEW := NP.map fun q => sweepName b q.1 q.2 with hNEW
      have newEq : NEW = [sweepName b 6 1,sweepName b 6 0,sweepName b 6 2,sweepName b 0 4,
          sweepName b 3 (2 * R + 1),sweepName b 0 0,sweepName b 3 (2 * R),sweepName b 3 (2 * R + 2),
          sweepName b 0 3] ++ ((fringe d).flatMap leafOld).map (passName b 0 5 ((fringe d).flatMap leafOld)) := by
        simp [hNEW,hNP,List.map_map,Function.comp_def,passName]
      have ndO : OLD.Nodup := nodup_of_count_le bigNd fun v => by
        have := splitE v; have := splitD v; have := lpc v; have := cLby v; have := cLe v; have := cLbx v
        simp only [hOLD,List.count_append,List.count_cons,List.count_nil] at *; omega
      have ndN : NEW.Nodup := by
        refine pairNd _ (List.nodup_append.mpr ⟨by simp [Prod.ext_iff],
          olds_d.map_on fun a ha c _ h => (List.idxOf_inj ha).mp (Nat.add_left_cancel (congrArg Prod.snd h)),?_⟩)
        intro a ha c hc h
        subst h
        obtain ⟨y,-,rfl⟩ := List.mem_map.mp hc
        have key : ∀ q ∈ ([(6,1),(6,0),(6,2),(0,4),(3,2 * R + 1),(0,0),(3,2 * R),(3,2 * R + 2),(0,3)] :
            List (ℕ × ℕ)), q.1 ≠ 0 ∨ q.2 < 5 := by
          intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rcases key _ ha with h | h
        · exact h rfl
        · exact (Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_right 5 _) h)).elim
      have oldB : ∀ x ∈ OLD, x < b := by
        intro x hx
        simp only [hOLD,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with ((h | h | h | h | h | h | h) | h) | h | h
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
          hostName (M.name (M.rot (M.rot (M.face d)))),sweepName b 3 (2 * R + 1),
          linkEnd (root (M.rotBefore (M.pair (M.face d)))) (stem (M.rotBefore (M.pair (M.face d)))),
          sweepName b 0 0,sweepName b 3 (2 * R),sweepName b 3 (2 * R + 2),sweepName b 0 3,
          hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostIn (M.face d)] ++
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
          rcases hq with h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp
        · obtain ⟨y,-,rfl⟩ := List.mem_map.mp hq; simp
  refine ⟨val₈,Z,wf₈,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun x hx => (fresh₈ x hx).imp_right
    fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩,emp₈,len₈⟩
  · -- the nodes
    refine (show (T.tag1Prepare M hostIn legs root stem fringe d b m).2.2.Perm _ from n₈).trans ?_
    simp only [sideNodes,sideNodesV,tag1SideX,tag1SideY,tag1Interval,hse,List.flatMap_append,LiveMap.cornerOf,
      LiveMap.cornerLabel_eq]
    rw [W.ends _ eB,W.ends _ byB,W.ends _ bxB]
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
  · -- the words of the endpoint at `y`
    simp only [SideWords,tag1SideY]
    obtain ⟨u2in,u2w⟩ := uw₄ (sweepName b 0 4) (by simp)
    have ku := Kf _ u2in (newOutX _ (sweepName_ge _ _ _) (ne25 0 _ (by omega)))
      (newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega)))
    have kb := old_keep _ (hostNameIn _ byB)
      (notPD ndM _ (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega))
      (notSL ndM _ (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega))
    refine ⟨words₈ _ (by simp),words₈ _ (by simp),words₈ _ (by simp),wy₈,old₈,based₈,?_,?_⟩
    · rw [ku.2]; exact u2w
    · rw [kb.2]; exact W.hostWord _ byB
  · -- the words of the endpoint at `x`
    simp only [SideWords,tag1SideX,hse]
    have hC := n₆.symm.subset (List.mem_append_left _ List.mem_cons_self)
    have hS := n₆.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have k8 := fun x hx hY => (keep₈ x hx hY).2
    have nN := k8 _ (wf₆.ports _ hC (sweepName b 3
      (2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length + 1),false)
        (by simp [copyNode])) (newOutY _ (sweepName_ge _ _ _) (ne5 3 _ (by omega)))
    have n1 := k8 _ (wf₆.ports _ hS (sweepName b 3
      (2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length),false)
        (by simp [stripNode])) (newOutY _ (sweepName_ge _ _ _) (ne5 3 _ (by omega)))
    have n2 := k8 _ (wf₆.ports _ hS (sweepName b 3
      (2 * ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length + 2),true)
        (by simp [stripNode])) (newOutY _ (sweepName_ge _ _ _) (ne5 3 _ (by omega)))
    have nbx := k8 _ (wf₆.ports _ hC (linkEnd (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d)))),false) (by simp [copyNode]))
        (legsApartY _ (List.mem_append_right _ (linkEnd_mem _ _)))
    have nℓ := k8 _ (wf₆.ports _ hS (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)),false) (by simp [stripNode])) (by
        by_cases hfd : fringe d = []
        · have e1 : passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) = stem d := by
            simp [passLinks,hfd]
          rw [e1]; exact legsApartY _ (List.mem_append_left _ (linkEnd_mem _ _))
        · have e1 : linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
              (sweepName b 0 2)) = sweepName b 0 0 := by
            simp only [passLinks,hfd,↓reduceIte,linkEnd_append_single]
          rw [e1]; exact newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega)))
    obtain ⟨u1in,u1w⟩ := uw₄ (sweepName b 0 3) (by simp)
    have ku := Kf _ u1in (newOutX _ (sweepName_ge _ _ _) (ne25 0 _ (by omega)))
      (newOutY _ (sweepName_ge _ _ _) (ne5 0 _ (by omega)))
    have kb := old_keep _ (hostNameIn _ bxB)
      (notPD ndM _ (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega))
      (notSL ndM _ (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega))
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact nℓ.trans (words₆ _ (by simp))
    · exact nN.trans (words₆ _ (by simp))
    · exact nbx.trans (words₆ _ (by simp))
    · exact n2.trans (wy₆.trans n1.symm)
    · have h := old₆; rw [← n1] at h; exact h
    · have h := based₆; rw [← n1] at h; exact h
    · rw [ku.2]; exact u1w
    · rw [kb.2]; exact W.hostWord _ bxB
  · -- the host ribbons of the face
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h | h | h <;> rw [h]
    · have mem : hostIn (M.face d) ∈ _ := wf₄.ports _ (n₄.symm.subset (List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))) (hostIn (M.face d),false)
        (by simp [LiveMap.cornerOf,cornerNode])
      have lt := below _ (hostInIn _ eB)
      have nS := viaM _ _ heMem (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega)
      rw [(Kf _ mem (outX _ lt nS) (outY _ lt nS)).2]; exact he₄
    · have kb := old_keep _ (hostNameIn _ eB)
        (notPD ndM _ (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega))
        (notSL ndM _ (fun v => by simp only [List.count_append,List.count_cons,List.count_nil]; omega))
      rw [kb.2]; exact W.hostWord _ eB
    · have mem : passIn (fringe d) (hostIn d) (hostName (M.name d)) ∈ _ := wf₄.ports _ (n₄.symm.subset
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
        (passIn (fringe d) (hostIn d) (hostName (M.name d)),false) (by simp [cornerNode])
      have ex : passIn (fringe d) (hostIn d) (hostName (M.name d)) < b ∧ passIn (fringe d) (hostIn d)
          (hostName (M.name d)) ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
          (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
          linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
        by_cases hfd : fringe d = []
        · simp only [passIn,hfd,↓reduceIte]
          exact ⟨below _ (hostInIn _ dB),viaM _ _ hdMem (fun v => by
            simp only [List.count_append,List.count_cons,List.count_nil]; omega)⟩
        · simp only [passIn,hfd,↓reduceIte]
          exact ⟨below _ (hostNameIn _ dB),notSL ndM _ (fun v => by
            simp only [List.count_append,List.count_cons,List.count_nil]; omega)⟩
      rw [(Kf _ mem (outX _ ex.1 ex.2) (outY _ ex.1 ex.2)).2]; exact win₄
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
    · -- the other legs at `x` are names of the step 3 apart from the strip of `x`
      obtain ⟨j',e'⟩ := othxJ o ho
      rcases names8.2 o hx with h | ⟨k,j,e,h⟩
      · rw [e'] at h; have := sweepName_ge b 3 j'; omega
      · rw [e'] at e
        obtain ⟨k3,jj⟩ := sweepName_injective b e
        rw [← k3,← jj] at h
        generalize ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse.length = R at h othxNd
        rcases h with h | h | h
        · omega
        · simp only [List.nodup_cons,List.mem_cons,not_or] at othxNd
          rw [e'] at ho
          rcases (by omega : j' = 2 * R ∨ j' = 2 * R + 1 ∨ j' = 2 * R + 2) with hj | hj | hj <;> rw [hj] at ho
          · exact othxNd.1.2.2 ho
          · exact othxNd.2.1.2 ho
          · exact othxNd.2.2.1 ho
        · omega

/-- **The preparation of the black bigon move keeps the route typing** (Section 14). -/
theorem tag1Prepare_typed (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (R : RouteTyping) (P : T.PhysicalOne R) :
    TypedStep T R m (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,t₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,t₆,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,t₈,-⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  exact (t₄ R P).trans T ((t₆ R P).trans T (t₈ R P))

/-- **The preparation of the black bigon move writes junctions on old words** (Lemmas 14.9 and 14.23): the pass and the
preparations of both endpoints. -/
theorem tag1Prepare_oldSteps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    T.OldSteps m.1 m.1.length (fun x => x) m (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,o₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,o₆,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,o₈,-⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  exact o₄.trans T (o₆.trans T o₈)

/-- **The preparation of the black bigon move keeps the two ends of the old ribbons** (for Lemma 14.13): the pass
and the preparations of both endpoints. -/
theorem tag1Prepare_opposite (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,p₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,p₆,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,p₈,-⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  exact p₈ (p₆ (p₄ opp))

set_option maxHeartbeats 1600000 in
/-- **The replay of the preparation of the black bigon move** (Section 14): labelled words that reproduce the
ribbons of old letters of the written drawing, and are empty on the names above the base, reproduce those of the
prepared drawing after the events of the pass and of the preparations of both endpoints, and stay empty on the names of
the steps from `7` on. -/
theorem tag1Prepare_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let se := M.shore e
    let osx := tag1OthersX M legs root d
    let osy := tag1OthersY M legs root d
    let m₃ := T.permCopy (T.permCopy (T.insertHostCopy (T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd)
      (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) (sweepName b 0 3)) (T.L.corner se)
      (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4)) (legs (M.vertex d))
      (rotateAt (root d) (legs (M.vertex d)))) (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 m.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 m.1.length
    let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
    let P := (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
        (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0) (sweepName b 1 1) (sweepName b 1 2)
        m.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx]) ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
      clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
        ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) ++
      clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2)
        m.1.length (root ay :: osy)) b 5 (root ay :: osy) ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
      clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
        ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay)
    ReplaysOn T.oldLetters (T.tag1Prepare M hostIn legs root stem fringe d b m) (replayRecord L P) ∧
      ∀ k j, 7 ≤ k → replayRecord L P (sweepName b k j) = [] := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,rp₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,rp₆,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,rp₈,-⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  -- the names of a step other than those of the pass, of the preparation at `x` and of the preparation at `y`
  have n₄ : ∀ k j, 1 < k ∨ (k = 1 ∧ j < 3) → (∀ j', sweepName b k j ≠ sweepName b 0 j') ∧
      ∀ j', sweepName b k j ≠ sweepName b 1 (3 + j') := fun k j h =>
    ⟨fun j' e => by have := (sweepName_injective b e).1; omega,fun j' e => by
      have := sweepName_injective b e
      omega⟩
  have n₆ : ∀ k j, 3 < k → ∀ k' j', 2 ≤ k' → k' ≤ 3 → sweepName b k j ≠ sweepName b k' j' :=
    fun k j h k' j' _ h₂ e => by
      have := (sweepName_injective b e).1
      omega
  have n₈ : ∀ k j, 6 < k → ∀ k' j', 5 ≤ k' → k' ≤ 6 → sweepName b k j ≠ sweepName b k' j' :=
    fun k j h k' j' _ h₂ e => by
      have := (sweepName_injective b e).1
      omega
  obtain ⟨r₄,off₄⟩ := rp₄ L rep emptyL
  obtain ⟨r₆,off₆⟩ := rp₆ _ r₄
    (by rw [off₄ _ (n₄ 1 1 (Or.inr ⟨rfl,by omega⟩)).1 (n₄ 1 1 (Or.inr ⟨rfl,by omega⟩)).2]; exact emptyL _ _)
    (by rw [off₄ _ (n₄ 1 2 (Or.inr ⟨rfl,by omega⟩)).1 (n₄ 1 2 (Or.inr ⟨rfl,by omega⟩)).2]; exact emptyL _ _)
    fun k j h => by rw [off₄ _ (n₄ k j (Or.inl h)).1 (n₄ k j (Or.inl h)).2]; exact emptyL _ _
  obtain ⟨r₈,off₈⟩ := rp₈ _ r₆
    (by
      rw [off₆ _ (n₆ 4 1 (by omega)),off₄ _ (n₄ 4 1 (Or.inl (by omega))).1 (n₄ 4 1 (Or.inl (by omega))).2]
      exact emptyL _ _)
    (by
      rw [off₆ _ (n₆ 4 2 (by omega)),off₄ _ (n₄ 4 2 (Or.inl (by omega))).1 (n₄ 4 2 (Or.inl (by omega))).2]
      exact emptyL _ _)
    fun k j h => by
      rw [off₆ _ (n₆ k j (by omega)),off₄ _ (n₄ k j (Or.inl (by omega))).1 (n₄ k j (Or.inl (by omega))).2]
      exact emptyL _ _
  dsimp only
  refine ⟨?_,fun k j hk => ?_⟩
  · unfold tag1Prepare
    simp only [replayRecord_append] at r₈ ⊢
    exact r₈
  have h := off₈ (sweepName b k j) (n₈ k j (by omega))
  rw [off₆ _ (n₆ k j (by omega)),off₄ _ (n₄ k j (Or.inl (by omega))).1 (n₄ k j (Or.inl (by omega))).2,emptyL] at h
  simpa only [replayRecord_append] using h

/-- **The preparation and the sweep of the black bigon move keep the route typing** (Section 14). -/
theorem tag1Sweep_typed (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (R : RouteTyping) (P : T.PhysicalOne R) :
    TypedStep T R m (T.sweep (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (T.tag1Prepare M hostIn legs root stem fringe d b m)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))) := by
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  exact (T.tag1Prepare_typed M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry R P).trans T
    (T.sweep_typed R P _ b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St)

end ReplayTable

end SymPlGH.Record.Direct
