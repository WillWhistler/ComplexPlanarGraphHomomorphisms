module

public import SymPlGH.Even.Direct.Bigon.BigonPrepareX

/-!
# The preparation of the endpoint `y` of the black bigon move on a written state

See Lemma 14.9. After the pass and the preparation at `x`, the strip on the empty
word and the two clearings at the endpoint `y` of the bigon. The inputs of the preparation on the drawing after the
preparation at `x` (`ReplayTable.tag1_yInputs`); the facts of the stage, read from them (`ReplayTable.tag1_yStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The inputs of the preparation at `y`** (Lemma 14.9): on the drawing after the preparation at `x`, the COPY node at
`y` sits with the stems of `e` and `ay`; the other legs at `y` and the legs and wires of the two stems are distinct, the
two stems keep their chain words and the other legs their strand letters. -/
theorem tag1_yInputs (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    let se := M.shore e
    let osx := tag1OthersX M legs root d
    let osy := tag1OthersY M legs root d
    let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 m.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    (∃ Y, m₆.2.2.Perm ((copyNode T.L (root e :: root ay :: osy) :: linkNodes (T.strip se) (root e) (stem e)) ++
      (linkNodes (T.strip se) (root ay) (stem ay) ++ Y))) ∧
    (osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay)).Nodup ∧
    (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ chainYs (stem ay)).Nodup ∧
    ChainWords (macroWord m₆) T.oldLetters T.letterPath (T.L.strand se) (root e) (stem e) ∧
    ChainWords (macroWord m₆) T.oldLetters T.letterPath (T.L.strand se) (root ay) (stem ay) ∧
    (∀ o ∈ osy, macroWord m₆ o = [(T.L.strand se,false)]) := by
  intro e bx ay sd se osx osy m₁ m₂ m₃ σ m₄ La m₅ restx m₆
  obtain ⟨-,-,-,keep₄,-⟩ := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,⟨Z₆,n₆⟩,keep₆,-⟩ := T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,inB,-,vby,-,-,-,-,sby,-,vy⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨-,-,aye,-,-⟩ := bb.afterFace W.coloured W.shored
  obtain ⟨px₂,py₂⟩ := tag1_legsPerm M legs root d hrx hry
  have mem4 : ∀ i ∈ [d,e,bx,ay], i ∈ M.blackDarts := inB
  obtain ⟨-,ndM,ysOut,-,ysNd,-,-,-⟩ := blackBigon_separation T m hostIn legs physical old root stem fringe W d bb ay
    (mem4 ay (by simp)) vby aye osx osy px₂ py₂
  have eB := mem4 e (by simp)
  have byB := mem4 ay (by simp)
  have say : M.shore ay = M.shore e := sby
  have osyIn : ∀ x ∈ osy, x ∈ legs (M.vertex e) := fun x hx =>
    py₂.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  have m2 : e ∈ [d,M.rotBefore (M.pair (M.face d)),M.face d,M.rot (M.rot (M.face d))] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have m3 : ay ∈ [d,M.rotBefore (M.pair (M.face d)),M.face d,M.rot (M.rot (M.face d))] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set master := linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx) ++ linkLegs (root e) (stem e) ++
    linkLegs (root ay) (stem ay) ++ osx ++ osy ++ (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
    (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name bx),hostName (M.name ay)] ++
    ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have ysOutE : ∀ y ∈ chainYs (stem e), y ∉ master := ysOut e m2
  have ysOutBy : ∀ y ∈ chainYs (stem ay), y ∉ master := ysOut ay m3
  have cntA : ∀ x, (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay)).count x ≤ master.count x :=
    fun x => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have ndL₁ : (osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay)).Nodup :=
    nodup_of_count_le (nodup_inside_outside ndM cntA (ysNd e m2) ysOutE) fun x => by
      simp only [List.count_append]; omega
  have ndL₂ : (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ chainYs (stem ay)).Nodup :=
    nodup_inside_outside ndM cntA (ysNd ay m3) ysOutBy
  -- the ribbons at `y` keep their words through the pass and the preparation at `x`
  set PD := hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
    (fringe d).flatMap fun f => linkLegs f.leg f.links) ++ (linkLegs (root d) (stem d) ++
      linkLegs (root bx) (stem bx)) with hPD
  have cntX : ∀ x, ((osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay)) ++ PD).count x ≤
      master.count x := fun x => by
    simp only [hPD,hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have ndX := nodup_of_count_le ndM cntX
  have PDm : ∀ x ∈ PD, x ∈ master := fun x hx => by
    have c := cntX x
    have : 1 ≤ PD.count x := one_le_count hx
    rw [List.count_append] at c
    exact List.count_pos_iff.mp (by omega)
  have yNames : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∈ m.2.1.map Prod.fst := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact W.copy_leg_names vy x (osyIn x hx)
    · exact W.stemNames eB x (List.mem_append_left _ hx)
    · exact W.stemNames eB x (List.mem_append_right _ hx)
    · exact W.stemNames byB x (List.mem_append_left _ hx)
    · exact W.stemNames byB x (List.mem_append_right _ hx)
  have notPD : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∉ PD := by
    intro x hx hP
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact List.disjoint_of_nodup_append ndX (by simp [hx]) hP
    · exact List.disjoint_of_nodup_append ndX (by simp [hx]) hP
    · exact ysOutE x hx (PDm x hP)
    · exact List.disjoint_of_nodup_append ndX (by simp [hx]) hP
    · exact ysOutBy x hx (PDm x hP)
  have keepY : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m x := by
    intro x hx
    have xm := yNames x hx
    have np := notPD x hx
    have k₄ := keep₄ x xm (fun h => np (by
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (pathInternal_mem (fringe d) h |>.elim
          (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h)))))
    have k₆ := keep₆ x k₄.1 (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact np (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h)))
      · rcases List.mem_cons.mp h with h | h
        · have := hb x xm; have := sweepName_ge b 2 1; omega
        · exact np (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))))
    exact ⟨k₆.1,k₆.2.trans k₄.2⟩
  have mOs : ∀ x ∈ osy, x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have mLe : ∀ x ∈ linkLegs (root e) (stem e), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have mYe : ∀ x ∈ chainYs (stem e), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have mLb : ∀ x ∈ linkLegs (root ay) (stem ay), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have mYb : ∀ x ∈ chainYs (stem ay), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h => List.mem_append_right _ h
  have cwA : ChainWords (macroWord m₆) T.oldLetters T.letterPath (T.L.strand se) (root e) (stem e) := by
    have c := W.chains e eB
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [(keepY x (mLe x hx)).2]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem e) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem e) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [(keepY _ (mYe _ y₁)).2,(keepY _ (mYe _ y₂)).2]; exact c.2 l hl
  have cwB : ChainWords (macroWord m₆) T.oldLetters T.letterPath (T.L.strand se) (root ay) (stem ay) := by
    have c := W.chains ay byB
    rw [say] at c
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [(keepY x (mLb x hx)).2]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem ay) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem ay) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [(keepY _ (mYb _ y₂)).2,(keepY _ (mYb _ y₁)).2]; exact c.2 l hl
  refine ⟨⟨_, perm_bringFront _ _ _ _ _ n₆⟩, ndL₁, ndL₂, cwA, cwB, fun o ho => ?_⟩
  rw [(keepY o (mOs o ho)).2]
  exact W.copy_leg_word eB o (osyIn o ho)

/-- **The preparation of both endpoints** (Lemma 14.9): after the pass and the preparation at `x`, the strip on the
empty word and the two clearings at `y`; the COPY node at `y` lists a new leg, the leg of the bare corner and other new
legs, and both corners of the face carry one strip. -/
theorem tag1_yStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    let se := M.shore e
    let osx := tag1OthersX M legs root d
    let osy := tag1OthersY M legs root d
    let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 m.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    let othx := ((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse
    let nX := sweepName b 3 (2 * restx.length + 1)
    let y₁X := sweepName b 3 (2 * restx.length)
    let y₂X := sweepName b 3 (2 * restx.length + 2)
    let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 m.1.length
    let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
    let fy := sweepName b 5 (2 * osy.length + 1)
    let m₈ := T.sideBY m₇ se (linkEnd (root e) (stem e)) fy resty
      ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 m.1.length
    let othy := ((clearChain b 6 resty.reverse 2).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m₈ ∧ m₈.WellFormed ∧
    (∃ Z, m₈.2.2.Perm ([copyNode T.L (sweepName b 6 1 :: linkEnd (root ay) (stem ay) :: othy),
      stripNode (T.strip se) (linkEnd (root e) (stem e)) (sweepName b 6 0) (sweepName b 6 2) (sweepName b 6 1)] ++
      ([copyNode T.L (nX :: (othx ++ [linkEnd (root bx) (stem bx)])),
        stripNode (T.strip sd) (linkEnd (root d) La) y₁X y₂X nX] ++
        (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (legName (M.name bx)) (sweepName b 0 3)
          (hostName (M.name bx)) :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
            (sweepName b 0 4) (hostName (M.name ay)) ::
          cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
            ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z))))) ∧
    (∀ x ∈ m₆.2.1.map Prod.fst, x ∉ linkLegs (root e) (stem e) ++ fy :: linkLegs (root ay) (stem ay) →
      x ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ x = macroWord m₆ x) ∧
    (∀ x ∈ m₈.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 7 ∧ x = sweepName b k' j) ∧
    (∀ x ∈ sweepName b 6 1 :: linkEnd (root ay) (stem ay) :: linkEnd (root e) (stem e) :: othy,
      macroWord m₈ x = [(T.L.strand se,false)]) ∧
    macroWord m₈ (sweepName b 6 2) = macroWord m₈ (sweepName b 6 0) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 6 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 6 0)) ∧
    (∀ x ∈ othy, ∃ j, 2 < j ∧ x = sweepName b 6 j) ∧ othy.Nodup ∧
    m₈.1.word m.1.length = [] ∧ m.1.length < m₈.1.length ∧
    (∀ x ∈ resty, x ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ x = [(T.L.strand se,false)]) ∧
    (∀ y ∈ sweepName b 5 0 :: (clearChain b 5 (root ay :: osy).reverse 0).map (·.2.2),
      y ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ y = macroWord m₈ (sweepName b 5 0)) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 5 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 5 0)) ∧
    (∀ y ∈ sweepName b 6 0 :: (clearChain b 6 (resty ++ [linkEnd (root e) (stem e)]).reverse 0).map (·.2.2),
      y ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ y = macroWord m₈ (sweepName b 6 0)) ∧
    (∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m₆ m₈) ∧
    T.OldSteps m.1 m.1.length (fun x => x) m₆ m₈ ∧
    (OldOpposite T.oldLetters m₆ → OldOpposite T.oldLetters m₈) ∧
    (∀ lab : ℕ → LabelledWord, ReplaysOn T.oldLetters m₆ lab → lab (sweepName b 4 1) = [] →
      lab (sweepName b 4 2) = [] → (∀ k' j, 4 < k' → lab (sweepName b k' j) = []) →
      ReplaysOn T.oldLetters m₈ (replayRecord lab (clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0)
        (sweepName b 4 1) (sweepName b 4 2) m.1.length (root ay :: osy)) b 5 (root ay :: osy)
          ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
        clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
          ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay))) ∧
      ∀ x, (∀ k' j, 5 ≤ k' → k' ≤ 6 → x ≠ sweepName b k' j) →
        replayRecord lab (clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0)
          (sweepName b 4 1) (sweepName b 4 2) m.1.length (root ay :: osy)) b 5 (root ay :: osy)
            ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
          clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
            ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay)) x =
          lab x) ∧
    (m₆.toMap.IsPlanar → m₈.toMap.IsPlanar) ∧ (T.OldBased m₆ → T.OldBased m₈) := by
  intro e bx ay sd se osx osy m₁ m₂ m₃ σ m₄ La fd vIn m₅ restx m₆ othx nX y₁X y₂X m₇ resty fy m₈ othy
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,os₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨val₆,wf₆,⟨Z₆,n₆⟩,-,fresh₆,-,-,-,-,-,-,emp₆,len₆,-,-,-,-,-,-,-,-,os₆,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,ndL₁,ndL₂,cwA,cwB,wO⟩ :=
    T.tag1_yInputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have hn₆ : m₆.2.2.Perm ((copyNode T.L (root e :: root ay :: osy) :: linkNodes (T.strip se) (root e) (stem e)) ++
      (linkNodes (T.strip se) (root ay) (stem ay) ++
        ([copyNode T.L (nX :: (othx ++ [linkEnd (root bx) (stem bx)])),
          stripNode (T.strip sd) (linkEnd (root d) La) y₁X y₂X nX] ++
        (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (legName (M.name bx)) (sweepName b 0 3)
          (hostName (M.name bx)) :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
            (sweepName b 0 4) (hostName (M.name ay)) ::
          cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
            ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z₆))))) :=
    perm_bringFront _ _ _ _ _ n₆
  obtain ⟨v₈,wf₈,⟨J₈,n₈⟩,keep₈,fresh₈,words₈,wy₈,old₈,based₈,othJ,othNd,emp₈,len₈,ty₈⟩ :=
    T.sidesY_spec m₆ wf₆ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₆ ndL₁ ndL₂ cwA cwB wO
      fresh₆ emp₆ len₆ mates
  obtain ⟨wr₈,wA₈,oA₈,pA₈,wB₈,-,-⟩ :=
    T.sidesY_words m₆ wf₆ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₆ ndL₁ ndL₂ cwA cwB wO
      fresh₆ emp₆ len₆ mates
  have os₈ := T.sidesY_oldSteps m.1 m₆ (os₆.pre T (os₄.pre T ⟨[],(List.append_nil _).symm⟩)) wf₆ se (root e)
    (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₆ ndL₁ ndL₂ cwA cwB wO fresh₆ emp₆ len₆ mates
  refine ⟨val₆.trans v₈,wf₈,⟨Z₆ ++ J₈,n₈.trans ?_⟩,fun x hx hR => keep₈ x hx fun h => hR ?_,fresh₈,words₈,wy₈,old₈,
    based₈,othJ,othNd,emp₈,len₈,wr₈,wA₈,oA₈,pA₈,wB₈,ty₈,os₈,fun o₆ => T.sidesY_opposite m₆ wf₆ se (root e) (root ay)
      osy (stem e) (stem ay) _ b 4 m.1.length hn₆ ndL₁ ndL₂ cwA cwB wO fresh₆ emp₆ len₆ mates o₆,
    fun lab rep f₁ f₂ emptyL => T.sidesY_replays m₆ wf₆ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length
      hn₆ ndL₁ ndL₂ cwA cwB wO fresh₆ emp₆ len₆ mates lab rep f₁ f₂ emptyL,
    fun planar => T.sidesY_isPlanar m₆ wf₆ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₆ ndL₁
      ndL₂ cwA cwB wO fresh₆ emp₆ len₆ mates planar,
    fun based => T.sidesY_based m₆ wf₆ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₆ ndL₁
      ndL₂ cwA cwB wO fresh₆ emp₆ len₆ mates based⟩
  · have hothy : othy = ((clearChain b 6 resty.reverse 2).map (·.2.1)).reverse := rfl
    have hresty : resty = ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse := rfl
    simp only [show (4:ℕ) + 2 = 6 from rfl,show (4:ℕ) + 1 = 5 from rfl,List.append_assoc,hothy,hresty]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (List.dropLast_subset _ h)
    · exact List.mem_append_right _ h

end ReplayTable

end SymPlGH.Record.Direct
