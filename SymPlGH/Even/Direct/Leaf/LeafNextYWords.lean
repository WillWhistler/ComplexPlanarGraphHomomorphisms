module

public import SymPlGH.Even.Direct.Leaf.LeafNextRest

/-!
# The words of the strips moved by the preparation of the hub

See Section 14. After the preparation of the black leaf petal, the
new legs that the first clearing at the hub puts on the other legs carry the strand letter of the hub, and the wires of
each of the two clearings at the hub, their bundles included, read one word of old letters based at the source one
(`tag2_yWords`, from `sidesY_words` and `sidesY_spec` on the drawing after the preparation of the leaf); the new legs of
the second clearing carry the strand letter too.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words of the strips moved by the preparation of the hub** (Section 14): in the prepared drawing
the new legs of the first clearing at the hub carry the strand letter of the hub, and the wires of each of the two
clearings at the hub read one word of old letters based at the source one. -/
theorem tag2_yWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    (∀ x ∈ tag1RestY M legs root d b, x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x = [(T.L.strand (M.shore (M.face d)),false)]) ∧
    (∀ y ∈ sweepName b 5 0 :: (clearChain b 5 (root (M.rot (M.rot (M.face d))) ::
        tag1OthersY M legs root d).reverse 0).map (·.2.2),
      y ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 5 0)) ∧
    (∀ a ∈ macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 5 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 5 0)) ∧
    (∀ y ∈ sweepName b 6 0 :: (clearChain b 6 (tag1RestY M legs root d b ++
        [linkEnd (root (M.face d)) (stem (M.face d))]).reverse 0).map (·.2.2),
      y ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) y =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 6 0)) ∧
    (∀ a ∈ macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 6 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) (sweepName b 6 0)) ∧
    (∀ x ∈ (tag1SideY M legs root stem d b).others, macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x =
      [(T.L.strand (M.shore (M.face d)),false)]) := by
  have hry := W.tag2_hry bl hub
  let e := M.face d
  let ay := M.rot (M.rot e)
  let sd := M.shore d
  let se := M.shore e
  let osy := tag1OthersY M legs root d
  let σ := passName b 0 5 ((fringe d).flatMap leafOld)
  let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
    (hostName (M.name ay)) (sweepName b 0 4)
  let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
  let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
  let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
  let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  let V := leafSide (root d) La b 1
  let m₅ := T.leafPrepare m₄ sd (root d) La b 1 m.1.length
  have he : e = M.face d := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have hsd : sd = M.shore d := rfl
  have hse : se = M.shore (M.face d) := rfl
  have hosy : osy = tag1OthersY M legs root d := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hσ : σ = passName b 0 5 ((fringe d).flatMap leafOld) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  have hV : V = leafSide (root d) La b 1 := rfl
  obtain ⟨-,-,-,keep₄,-,-,-,-,emp₄,len₄,-,-,-⟩ :=
    T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,wf₅,⟨Z₅,n₅⟩,keep₅,fresh₅,-,prog₅,-⟩ :=
    T.tag2_leafStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have emp₅ : m₅.1.word m.1.length = [] := by rw [prog₅]; exact emp₄
  have len₅ : m.1.length < m₅.1.length := by rw [prog₅]; exact len₄
  obtain ⟨-,inB,vby,vde,-,-,sby,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  have dB := mem3 d (by simp)
  have eB := mem3 e (by simp)
  have byB := mem3 ay (by simp)
  have say : M.shore ay = M.shore e := sby
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  obtain ⟨-,ndM,ysOut,-,ysNd,-,-,-⟩ := blackLeaf_separation T m hostIn legs physical old root stem fringe W d bl ay
    byB vby hub osy py₂
  have osyIn : ∀ x ∈ osy, x ∈ legs (M.vertex e) := fun x hx =>
    py₂.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ osy ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name ay)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d (by simp)
  have ysOutE : ∀ y ∈ chainYs (stem e), y ∉ master := ysOut e (List.mem_cons_of_mem _ List.mem_cons_self)
  have ysOutBy : ∀ y ∈ chainYs (stem ay), y ∉ master := ysOut ay (by simp)
  have cntA : ∀ x, (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay)).count x ≤ master.count x :=
    fun x => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have ndL₁ : (osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay)).Nodup :=
    nodup_of_count_le (nodup_inside_outside ndM cntA (ysNd e (List.mem_cons_of_mem _ List.mem_cons_self)) ysOutE)
      fun x => by
      simp only [List.count_append]; omega
  have ndL₂ : (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ chainYs (stem ay)).Nodup :=
    nodup_inside_outside ndM cntA (ysNd ay (by simp)) ysOutBy
  -- the ribbons at the hub keep their words through the pass and the preparation of the leaf
  set PD := hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
    (fringe d).flatMap fun f => linkLegs f.leg f.links) ++ linkLegs (root d) (stem d) with hPD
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
  have notYd : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∉ chainYs (stem d) := by
    intro x hx hY
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact ysOutD x hY (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
    · exact ysOutD x hY (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
    · exact W.stemsApart e eB d dB (Ne.symm vde) x hx hY
    · exact ysOutD x hY (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
    · exact W.stemsApart ay byB d dB (by rw [vby]; exact Ne.symm vde) x hx hY
  -- the legs and wires of the stem of `d` merged at the preparation of the leaf
  have legsLa : ∀ x ∈ linkLegs (root d) La, x ∈ linkLegs (root d) (stem d) ∨ x = sweepName b 0 0 := fun x hx =>
    mem_linkLegs_passLinks hx
  have sndLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    simp only [La,passLinks] at hl
    split_ifs at hl with hfd
    · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Or.inr rfl
  have keepY : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord m x := by
    intro x hx
    have xm := yNames x hx
    have np := notPD x hx
    have k₄ := keep₄ x xm (fun h => np (by
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (pathInternal_mem (fringe d) h |>.elim
          (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h)))))
    have k₅ := keep₅ x k₄.1
      (fun h => by
        rcases legsLa x (List.dropLast_subset _ h) with h | h
        · exact np (List.mem_append_right _ h)
        · have := hb x xm; have := sweepName_ge b 0 0; omega)
      (fun h => by
        rcases sndLa x h with h | h
        · exact notYd x hx h
        · have := hb x xm; have := sweepName_ge b 0 2; omega)
    exact ⟨k₅.1,k₅.2.trans k₄.2⟩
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
  have cwA : ChainWords (macroWord m₅) T.oldLetters T.letterPath (T.L.strand se) (root e) (stem e) := by
    have c := W.chains e eB
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [(keepY x (mLe x hx)).2]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem e) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem e) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [(keepY _ (mYe _ y₁)).2,(keepY _ (mYe _ y₂)).2]; exact c.2 l hl
  have cwB : ChainWords (macroWord m₅) T.oldLetters T.letterPath (T.L.strand se) (root ay) (stem ay) := by
    have c := W.chains ay byB
    rw [say] at c
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [(keepY x (mLb x hx)).2]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem ay) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem ay) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [(keepY _ (mYb _ y₂)).2,(keepY _ (mYb _ y₁)).2]; exact c.2 l hl
  have wO : ∀ o ∈ osy, macroWord m₅ o = [(T.L.strand se,false)] := fun o ho => by
    rw [(keepY o (mOs o ho)).2]
    exact W.copy_leg_word eB o (osyIn o ho)
  have fresh₅' : ∀ x ∈ m₅.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 4 ∧ x = sweepName b k' j := fun x hx =>
    (fresh₅ x hx).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have hn₅ : m₅.2.2.Perm ((copyNode T.L (root e :: root ay :: osy) :: linkNodes (T.strip se) (root e) (stem e)) ++
      (linkNodes (T.strip se) (root ay) (stem ay) ++
        (T.graftSideNodes sd V vIn (hostIn e) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z₅))))) := by
    refine n₅.trans ?_
    simp only [he,hby,hsd,hse,hosy,hLa',hvIn,hfd',hσ,hV]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  have Wd := T.sidesY_words m₅ wf₅ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₅ ndL₁ ndL₂ cwA cwB
    wO fresh₅' emp₅ len₅ mates
  have Sp := T.sidesY_spec m₅ wf₅ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₅ ndL₁ ndL₂ cwA cwB
    wO fresh₅' emp₅ len₅ mates
  obtain ⟨w₁,w₂,w₃,w₄,w₅,w₆,w₇⟩ := Wd
  obtain ⟨-,-,-,-,-,words,-,-,-,-⟩ := Sp
  exact ⟨w₁,w₂,w₃,w₄,w₅,w₆,w₇,fun x hx =>
    words x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))⟩

end ReplayTable

end SymPlGH.Record.Direct
