module

public import SymPlGH.Even.Direct.Bigon.BigonPreparePass

/-!
# The preparation of the endpoint `x` of the black bigon move on a written state

See Lemma 14.9. After the pass, the strip on the empty word and the two clearings
at the endpoint `x` of the bigon. The inputs of the preparation on the drawing after the pass
(`ReplayTable.tag1_xInputs`); the facts of the stage, read from them (`ReplayTable.tag1_xStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The inputs of the preparation at `x`** (Lemma 14.9): on the drawing after the pass, the other legs at `x`, the
legs and wires of the stem of `d` and the legs of the stem of `bx` are distinct, and so are the other legs, the legs
of both stems and the wires of the stem of `bx`; the stem of `bx` keeps its chain words and the other legs their
strand letters. -/
theorem tag1_xInputs (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    let osx := tag1OthersX M legs root d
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
    (osx ++ linkLegs (root d) La ++ chainYs La ++ linkLegs (root bx) (stem bx)).Nodup ∧
    (osx ++ linkLegs (root d) La ++ linkLegs (root bx) (stem bx) ++ chainYs (stem bx)).Nodup ∧
    ChainWords (macroWord m₄) T.oldLetters T.letterPath (T.L.strand sd) (root bx) (stem bx) ∧
    (∀ o ∈ osx, macroWord m₄ o = [(T.L.strand sd,false)]) := by
  intro e bx ay sd osx m₁ m₂ m₃ σ m₄ La
  set osy := tag1OthersY M legs root d with hosy
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  obtain ⟨-,-,-,keep₄,-⟩ := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,inB,-,vby,-,-,-,sbx,-,vx,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨-,-,aye,-,-⟩ := bb.afterFace W.coloured W.shored
  obtain ⟨px₂,py₂⟩ := tag1_legsPerm M legs root d hrx hry
  have mem4 : ∀ i ∈ [d,e,bx,ay], i ∈ M.blackDarts := inB
  obtain ⟨-,ndM,ysOut,-,ysNd,-,-,-⟩ := blackBigon_separation T m hostIn legs physical old root stem fringe W d bb ay
    (mem4 ay (by simp)) vby aye osx osy px₂ py₂
  have dB := mem4 d (by simp)
  have bxB := mem4 bx (by simp)
  have sbx' : M.shore bx = M.shore d := sbx
  have osxIn : ∀ x ∈ osx, x ∈ legs (M.vertex d) := fun x hx =>
    px₂.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  set master := linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx) ++ linkLegs (root e) (stem e) ++
    linkLegs (root ay) (stem ay) ++ osx ++ osy ++ (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
    (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name bx),hostName (M.name ay)] ++
    ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have m1 : bx ∈ [d,M.rotBefore (M.pair (M.face d)),M.face d,M.rot (M.rot (M.face d))] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have m0 : d ∈ [d,M.rotBefore (M.pair (M.face d)),M.face d,M.rot (M.rot (M.face d))] := List.mem_cons_self
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d m0
  have ysOutBx : ∀ y ∈ chainYs (stem bx), y ∉ master := ysOut bx m1
  have ysNdD := ysNd d m0
  have ysNdBx := ysNd bx m1
  -- the old names are below the base
  have oldBelow : ∀ x ∈ osx ++ linkLegs (root d) (stem d) ++ chainYs (stem d) ++ linkLegs (root bx) (stem bx) ++
      chainYs (stem bx), x < b := by
    intro x hx
    refine hb x ?_
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact W.copy_leg_names vx x (osxIn x hx)
    · exact W.stemNames dB x (List.mem_append_left _ hx)
    · exact W.stemNames dB x (List.mem_append_right _ hx)
    · exact W.stemNames bxB x (List.mem_append_left _ hx)
    · exact W.stemNames bxB x (List.mem_append_right _ hx)
  have newGe : ∀ j, b ≤ sweepName b 0 j := fun j => sweepName_ge b 0 j
  -- the legs and wires of the stem of `d` after the pass
  set G : List ℕ := if fringe d = [] then [] else [sweepName b 0 0] with hG
  set Bs : List ℕ := if fringe d = [] then [] else [sweepName b 0 1,sweepName b 0 2] with hBs
  have legsLa : linkLegs (root d) La = linkLegs (root d) (stem d) ++ G := linkLegs_passLinks _ _ _ _ _ _
  have ysLa : chainYs La = chainYs (stem d) ++ Bs := chainYs_passLinks_eq _ _ _ _ _
  have ndN : (G ++ Bs).Nodup := by
    rw [hG,hBs]; split_ifs
    · simp
    · simp only [List.singleton_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true]
      refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective b h).2 <;> omega
  have newN : ∀ x ∈ G ++ Bs, b ≤ x := by
    intro x hx
    rw [hG,hBs] at hx; split_ifs at hx
    · simp at hx
    · simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h | h | h <;> rw [h] <;> exact newGe _
  have cntA : ∀ x, (osx ++ linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx)).count x ≤ master.count x :=
    fun x => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have baseD := nodup_inside_outside ndM cntA ysNdD ysOutD
  have baseBx := nodup_inside_outside ndM cntA ysNdBx ysOutBx
  have bigD : ((osx ++ linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx) ++ chainYs (stem d)) ++
      (G ++ Bs)).Nodup := List.nodup_append.mpr ⟨baseD,ndN,fun a ha c hc h => by
    subst h
    have := newN a hc
    have := oldBelow a (by simp only [List.mem_append] at ha ⊢; tauto)
    omega⟩
  have bigBx : ((osx ++ linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx) ++ chainYs (stem bx)) ++
      (G ++ Bs)).Nodup := List.nodup_append.mpr ⟨baseBx,ndN,fun a ha c hc h => by
    subst h
    have := newN a hc
    have := oldBelow a (by simp only [List.mem_append] at ha ⊢; tauto)
    omega⟩
  have ndL₁ : (osx ++ linkLegs (root d) La ++ chainYs La ++ linkLegs (root bx) (stem bx)).Nodup := by
    rw [legsLa,ysLa]
    exact nodup_of_count_le bigD fun x => by simp only [List.count_append]; omega
  have ndL₂ : (osx ++ linkLegs (root d) La ++ linkLegs (root bx) (stem bx) ++ chainYs (stem bx)).Nodup := by
    rw [legsLa]
    exact nodup_of_count_le bigBx fun x => by simp only [List.count_append]; omega
  -- the ribbons at `x` are outside the passed path
  set PD := hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
    (fringe d).flatMap fun f => linkLegs f.leg f.links) with hPD
  have cntX : ∀ x, ((osx ++ linkLegs (root bx) (stem bx)) ++ PD).count x ≤ master.count x := fun x => by
    simp only [hPD,hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have ndX := nodup_of_count_le ndM cntX
  have inPD : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ PD := by
    intro x hP
    rcases List.mem_cons.mp hP with h | h
    · rw [h]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
      exact pathInternal_mem (fringe d) h
  have PDm : ∀ x ∈ PD, x ∈ master := fun x hx => by
    have c := cntX x
    have : 1 ≤ PD.count x := one_le_count hx
    rw [List.count_append] at c
    exact List.count_pos_iff.mp (by omega)
  have outPath : ∀ x ∈ osx ++ linkLegs (root bx) (stem bx) ++ chainYs (stem bx),
      x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro x hx hP
    rcases List.mem_append.mp hx with hx | hx
    · exact List.disjoint_of_nodup_append ndX hx (inPD x hP)
    · exact ysOutBx x hx (PDm x (inPD x hP))
  have keepX : ∀ x ∈ osx ++ linkLegs (root bx) (stem bx) ++ chainYs (stem bx), macroWord m₄ x = macroWord m x := by
    intro x hx
    refine (keep₄ x ?_ (outPath x hx)).2
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact W.copy_leg_names vx x (osxIn x hx)
    · exact W.stemNames bxB x (List.mem_append_left _ hx)
    · exact W.stemNames bxB x (List.mem_append_right _ hx)
  have cwB : ChainWords (macroWord m₄) T.oldLetters T.letterPath (T.L.strand sd) (root bx) (stem bx) := by
    have c := W.chains bx bxB
    rw [sbx'] at c
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [keepX x (List.mem_append_left _ (List.mem_append_right _ hx))]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem bx) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem bx) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [keepX _ (List.mem_append_right _ y₁),keepX _ (List.mem_append_right _ y₂)]; exact c.2 l hl
  refine ⟨ndL₁, ndL₂, cwB, fun o ho => ?_⟩
  rw [keepX o (List.mem_append_left _ (List.mem_append_left _ ho))]
  exact W.copy_leg_word dB o (osxIn o ho)

/-- **The preparation of the endpoint of `d`** (Lemma 14.9): after the pass, the strip on the empty word and the two
clearings at `x`, the COPY node at `x` lists the new leg, other new legs and the leg of the corner `bx`, the corner of
`d` carries one strip, the last of the chain, whose wires read the concatenated word of the cleared chain; the rest is
as after the pass. -/
theorem tag1_xStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    macroDenote T.alphabet m = macroDenote T.alphabet m₆ ∧ m₆.WellFormed ∧
    (∃ Z, m₆.2.2.Perm ([copyNode T.L (nX :: (othx ++ [linkEnd (root bx) (stem bx)])),
      stripNode (T.strip sd) (linkEnd (root d) La) y₁X y₂X nX] ++
      (copyNode T.L (root e :: root ay :: osy) ::
        (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (legName (M.name bx)) (sweepName b 0 3)
            (hostName (M.name bx)) :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
              ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z)))))) ∧
    (∀ x ∈ m₄.2.1.map Prod.fst, x ∉ linkLegs (root d) (stem d) ++ sweepName b 2 1 :: linkLegs (root bx) (stem bx) →
      x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m₄ x) ∧
    (∀ x ∈ m₆.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 4 ∧ x = sweepName b k' j) ∧
    (∀ x ∈ nX :: linkEnd (root bx) (stem bx) :: linkEnd (root d) La :: othx,
      macroWord m₆ x = [(T.L.strand sd,false)]) ∧
    macroWord m₆ y₂X = macroWord m₆ y₁X ∧
    (∀ a ∈ macroWord m₆ y₁X, a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₆ y₁X) ∧
    (∀ x ∈ othx, ∃ j, x = sweepName b 3 j) ∧ (y₁X :: nX :: y₂X :: othx).Nodup ∧
    m₆.1.word m.1.length = [] ∧ m.1.length < m₆.1.length ∧
    (∀ x ∈ restx, x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = [(T.L.strand sd,false)]) ∧
    (∀ y ∈ sweepName b 2 0 :: (clearChain b 2 (osx ++ [root bx]).reverse 0).map (·.2.2),
      y ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ y = macroWord m₆ (sweepName b 2 0)) ∧
    (∀ a ∈ macroWord m₆ (sweepName b 2 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₆ (sweepName b 2 0)) ∧
    (∀ y ∈ sweepName b 3 0 :: (clearChain b 3 (linkEnd (root d) La :: restx).reverse 0).map (·.2.2),
      y ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ y = macroWord m₆ (sweepName b 3 0)) ∧
    (∀ a ∈ macroWord m₆ (sweepName b 3 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₆ (sweepName b 3 0)) ∧
    (∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m₄ m₆) ∧
    T.OldSteps m.1 m.1.length (fun x => x) m₄ m₆ ∧
    (OldOpposite T.oldLetters m₄ → OldOpposite T.oldLetters m₆) ∧
    (∀ lab : ℕ → LabelledWord, ReplaysOn T.oldLetters m₄ lab → lab (sweepName b 1 1) = [] →
      lab (sweepName b 1 2) = [] → (∀ k' j, 1 < k' → lab (sweepName b k' j) = []) →
      ReplaysOn T.oldLetters m₆ (replayRecord lab (clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0)
        (sweepName b 1 1) (sweepName b 1 2) m.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx])
          ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
        clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
          ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx))) ∧
      ∀ x, (∀ k' j, 2 ≤ k' → k' ≤ 3 → x ≠ sweepName b k' j) →
        replayRecord lab (clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0)
          (sweepName b 1 1) (sweepName b 1 2) m.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx])
            ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
          clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
            ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx)) x = lab x) ∧
    (m₄.toMap.IsPlanar → m₆.toMap.IsPlanar) ∧ (T.OldBased m₄ → T.OldBased m₆) := by
  intro e bx ay sd osx osy m₁ m₂ m₃ σ m₄ La fd vIn m₅ restx m₆ othx nX y₁X y₂X
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have hbx : bx = M.rotBefore (M.pair (M.face d)) := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have hosy : osy = tag1OthersY M legs root d := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  have hσ : σ = passName b 0 5 ((fringe d).flatMap leafOld) := rfl
  have hosx : osx = tag1OthersX M legs root d := rfl
  have hrestx : restx = ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse := rfl
  have hothx : othx = ((clearChain b 3 restx.reverse 0).map (·.2.1)).reverse := rfl
  have hnX : nX = sweepName b 3 (2 * restx.length + 1) := rfl
  have hy₁X : y₁X = sweepName b 3 (2 * restx.length) := rfl
  have hy₂X : y₂X = sweepName b 3 (2 * restx.length + 2) := rfl
  obtain ⟨val₄,wf₄,⟨Z₄,n₄⟩,-,names₄,cw₄,-,-,emp₄,len₄,-,-,-,os₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨ndL₁,ndL₂,cwB,wO⟩ := T.tag1_xInputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have legsLa : linkLegs (root d) La =
      linkLegs (root d) (stem d) ++ (if fringe d = [] then [] else [sweepName b 0 0]) :=
    linkLegs_passLinks _ _ _ _ _ _
  have fresh₄ : ∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 1 ∧ x = sweepName b k' j := fun x hx =>
    (names₄ x hx).imp_right fun ⟨j,h⟩ => ⟨0,j,by omega,h⟩
  obtain ⟨v₆,wf₆,⟨J₆,n₆⟩,keep₆,fresh₆,words₆,wy₆,old₆,based₆,othJ,othNd,emp₆,len₆,ty₆⟩ :=
    T.sidesX_spec m₄ wf₄ sd (root d) (root bx) osx La (stem bx) _ b 1 m.1.length n₄ ndL₁ ndL₂ cw₄ cwB wO fresh₄ emp₄
      len₄ mates
  obtain ⟨wr₆,wA₆,oA₆,pA₆,wB₆,oB₆,pB₆⟩ :=
    T.sidesX_words m₄ wf₄ sd (root d) (root bx) osx La (stem bx) _ b 1 m.1.length n₄ ndL₁ ndL₂ cw₄ cwB wO fresh₄ emp₄
      len₄ mates
  have os₆ := T.sidesX_oldSteps m.1 m₄ (os₄.pre T ⟨[],(List.append_nil _).symm⟩) wf₄ sd (root d) (root bx) osx La
    (stem bx) _ b 1 m.1.length n₄ ndL₁ ndL₂ cw₄ cwB wO fresh₄ emp₄ len₄ mates
  refine ⟨val₄.trans v₆,wf₆,⟨Z₄ ++ J₆,n₆.trans ?_⟩,fun x hx hR => keep₆ x hx fun h => hR ?_,fresh₆,words₆,wy₆,old₆,
    based₆,othJ,othNd,emp₆,len₆,wr₆,wA₆,oA₆,pA₆,wB₆,oB₆,pB₆,ty₆,os₆,fun o₄ => T.sidesX_opposite m₄ wf₄ sd (root d)
      (root bx) osx La (stem bx) _ b 1 m.1.length n₄ ndL₁ ndL₂ cw₄ cwB wO fresh₄ emp₄ len₄ mates o₄,
    fun lab rep f₁ f₂ emptyL => T.sidesX_replays m₄ wf₄ sd (root d) (root bx) osx La (stem bx) _ b 1 m.1.length n₄
      ndL₁ ndL₂ cw₄ cwB wO fresh₄ emp₄ len₄ mates lab rep f₁ f₂ emptyL,
    fun planar => T.sidesX_isPlanar m₄ wf₄ sd (root d) (root bx) osx La (stem bx) _ b 1 m.1.length n₄ ndL₁ ndL₂ cw₄
      cwB wO fresh₄ emp₄ len₄ mates planar,
    fun based => T.sidesX_based m₄ wf₄ sd (root d) (root bx) osx La (stem bx) _ b 1 m.1.length n₄ ndL₁ ndL₂ cw₄
      cwB wO fresh₄ emp₄ len₄ mates based⟩
  · simp only [hsd,he,hbx,hby,hosy,hLa',hvIn,hfd',hσ,hnX,hy₁X,hy₂X,hothx,hrestx,hosx,linkEnd,
      show (1:ℕ) + 1 = 2 from rfl,show (1:ℕ) + 2 = 3 from rfl]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
  · rcases List.mem_append.mp h with h | h
    · rw [legsLa] at h
      apply List.mem_append_left
      split_ifs at h
      · exact List.dropLast_subset _ (by simpa using h)
      · rwa [List.dropLast_concat] at h
    · exact List.mem_append_right _ h

end ReplayTable

end SymPlGH.Record.Direct
