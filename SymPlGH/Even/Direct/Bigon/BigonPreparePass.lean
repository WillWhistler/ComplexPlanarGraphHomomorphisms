module

public import SymPlGH.Even.Direct.Bigon.BigonPrepare

/-!
# The pass stage of the black bigon move on a written state

See Lemma 14.9. The pass stage of the black bigon move inserts the two-leg COPY
nodes before the bare corners, lists the legs of the two COPY nodes of the bigon from its roots, and passes the corner
of `d` over its fringe leaves. The inputs of each of these steps on its drawing and the drawing before the pass
(`ReplayTable.tag1_passInputs`); the facts of the stage, read from them (`ReplayTable.tag1_passStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The inputs of the steps of the pass stage** (Lemma 14.9): the two insertions of a two-leg COPY node, the two
listings of the legs of a COPY node from its root, and the pass of the corner of `d`, each on its drawing: the region
among the nodes, the words and names it reads, and the words of the ribbons it moves. Before the pass, the drawing has
the value of the state and its program with the empty word, keeps the two ends of the old ribbons, and the two new
ribbons read the host letter; its nodes are the corner of `d` with the fringe leaves of `d`, and the rest `Y`. -/
theorem tag1_passInputs (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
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
    let mP := T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d)))
    let m₃ := T.permCopy mP (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let Y := copyNode T.L (root e :: root ay :: osy) :: copyNode T.L (root d :: (osx ++ [root bx])) ::
      M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (legName (M.name bx)) (sweepName b 0 3)
        (hostName (M.name bx)) :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (sweepName b 0 4)
        (hostName (M.name ay)) :: (linkNodes (T.strip (M.shore d)) (root d) (stem d) ++
          linkNodes (T.strip (M.shore bx)) (root bx) (stem bx) ++ linkNodes (T.strip (M.shore e)) (root e) (stem e) ++
          linkNodes (T.strip (M.shore ay)) (root ay) (stem ay) ++ (fringe e).flatMap (FringeLeaf.nodes T) ++
          (blackBigonRest T M hostIn legs old root stem fringe d ++
            [copyNode T.L [hostIn bx,sweepName b 0 3],copyNode T.L [hostIn ay,sweepName b 0 4]]))
    -- the first insertion, on the drawing
    (∃ X, m.2.2.Perm (cornerNode (T.L.corner sd) (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) :: X)) ∧
    macroWord m (hostIn bx) = [(T.L.host,false)] ∧ [legName (M.name bx),hostIn bx,hostName (M.name bx)].Nodup ∧
    sweepName b 0 3 ∉ m.ribbonNames ∧
    (∀ x ∈ [legName (M.name bx),hostName (M.name bx)], ∀ a ∈ macroWord m x, a.1 ∉ T.oldLetters) ∧
    -- the second insertion
    m₁.WellFormed ∧
    (∃ X, m₁.2.2.Perm (cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) ::
      X)) ∧
    macroWord m₁ (hostIn ay) = [(T.L.host,false)] ∧ [legName (M.name ay),hostIn ay,hostName (M.name ay)].Nodup ∧
    sweepName b 0 4 ∉ m₁.ribbonNames ∧
    (∀ x ∈ [legName (M.name ay),hostName (M.name ay)], ∀ a ∈ macroWord m₁ x, a.1 ∉ T.oldLetters) ∧
    -- the two listings of the legs
    m₂.WellFormed ∧ (∃ X, m₂.2.2.Perm ([copyNode T.L (legs (M.vertex d))] ++ X)) ∧
    (∀ x ∈ legs (M.vertex d), ∀ a ∈ macroWord m₂ x, a.1 ∉ T.oldLetters) ∧
    mP.WellFormed ∧ (∃ X, mP.2.2.Perm ([copyNode T.L (legs (M.vertex e))] ++ X)) ∧
    (∀ x ∈ legs (M.vertex e), ∀ a ∈ macroWord mP x, a.1 ∉ T.oldLetters) ∧
    -- the drawing before the pass
    m₃.WellFormed ∧ macroDenote T.alphabet m = macroDenote T.alphabet m₃ ∧ m₃.1 = m.1 ++ [.empty] ∧
    (OldOpposite T.oldLetters m → OldOpposite T.oldLetters m₃) ∧
    (∀ u ∈ [sweepName b 0 3,sweepName b 0 4], u ∈ m₃.2.1.map Prod.fst ∧ macroWord m₃ u = [(T.L.host,false)]) ∧
    -- the pass
    m₃.2.2.Perm ((cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) ::
      (fringe d).flatMap (FringeLeaf.nodes T)) ++ Y) ∧
    HostPath (hostName (M.name d)) (fringe d) (hostIn e) ∧
    (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Nodup ∧
    (∀ f ∈ fringe d, T.LeafShape (macroWord m₃) f) ∧
    (∀ f ∈ fringe d, macroWord m₃ f.hostOut = [(T.L.host,false)]) ∧
    macroWord m₃ (hostName (M.name d)) = [(T.L.host,false)] ∧ macroWord m₃ (hostIn d) = [(T.L.host,false)] ∧
    linkEnd (root d) (stem d) ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    hostIn d ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    (∀ x ∈ ((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2],
      x ∉ m₃.2.1.map Prod.fst) ∧
    (((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]).Nodup ∧
    (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
      (hostName (M.name d) :: pathInternal (fringe d)))).Nodup ∧
    ChainWords (macroWord m₃) T.oldLetters T.letterPath (T.L.strand sd) (root d) (stem d) ∧
    (∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∈ m₃.2.1.map Prod.fst) ∧
    (∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ m₃.2.1.map Prod.fst) ∧
    (∀ x ∈ (fringe d).flatMap leafOld, x ∈ m₃.2.1.map Prod.fst) ∧
    m₃.1.word m.1.length = [] ∧ m.1.length < m₃.1.length ∧
    (∀ x ∈ (fringe d).flatMap leafOld, ∀ a ∈ macroWord m₃ x, a.1 ∈ T.oldLetters) ∧
    (∀ x ∈ m₃.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst ∨ x = sweepName b 0 3 ∨ x = sweepName b 0 4) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∈ m₃.2.1.map Prod.fst ∧ macroWord m₃ x = macroWord m x) := by
  intro e bx ay sd osx osy m₁ m₂ mP m₃ σ Y
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have hbx : bx = M.rotBefore (M.pair (M.face d)) := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have col := W.coloured
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se,sbx,sby,vx,vy⟩ :=
    blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨-,-,aye,-,-⟩ := bb.afterFace col W.shored
  have hrx' : rotateAt (root d) (legs (M.vertex d)) = root d :: (osx ++ [root bx]) := hrx
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  obtain ⟨px₂,py₂⟩ := tag1_legsPerm M legs root d hrx hry
  have mem4 : ∀ i ∈ [d,e,bx,ay], i ∈ M.blackDarts := inB
  obtain ⟨-,-,-,-,-,ndOld,-,hostSep⟩ := blackBigon_separation T m hostIn legs physical old root stem fringe W d bb ay
    (mem4 ay (by simp)) vby aye osx osy px₂ py₂
  obtain ⟨ndPath,ℓOld,aOld,-⟩ := bigon_pass_sep T m hostIn legs physical old root stem fringe W d bb
  have L := blackBigon_layout T m hostIn legs physical old root stem fringe W d bb
  dsimp only at L
  have sbx' : M.shore bx = M.shore d := sbx
  have say : M.shore ay = M.shore e := sby
  have dB := mem4 d (by simp)
  have eB := mem4 e (by simp)
  have bxB := mem4 bx (by simp)
  have byB := mem4 ay (by simp)
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the empty word, the identity COPY nodes and the reordered COPY nodes
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m W.wf _).symm
  set u₁ := sweepName b 0 3 with hu₁
  set u₂ := sweepName b 0 4 with hu₂
  have u₁m : u₁ ∉ m.2.1.map Prod.fst := fun h => by have := hb _ h; have := sweepName_ge b 0 3; omega
  have u₂m : u₂ ∉ m.2.1.map Prod.fst := fun h => by have := hb _ h; have := sweepName_ge b 0 4; omega
  have u₁₂ : u₁ ≠ u₂ := fun h => by have := (sweepName_injective b h).2; omega
  set Rst := blackBigonRest T M hostIn legs old root stem fringe d with hRst
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
  have cbx : M.cornerOf T.L hostIn bx = cornerNode (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) := by simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,sbx']; rfl
  have cby : M.cornerOf T.L hostIn ay = cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) := by simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,say]
  have hn₀ : m₀.2.2.Perm (cornerNode (T.L.corner sd) (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) ::
      (copyNode T.L (legs (M.vertex d)) :: copyNode T.L (legs (M.vertex e)) :: M.cornerOf T.L hostIn d ::
        M.cornerOf T.L hostIn e :: M.cornerOf T.L hostIn ay :: (S d ++ S bx ++ S e ++ S ay ++ F d ++ F e ++ Rst))) := by
    rw [← cbx]; refine L.trans ?_
    simp only [hS,hF,hRst,he,hbx,hby]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have hsx := hostSep bx (List.mem_cons_self)
  have hsy := hostSep ay (List.mem_cons_of_mem _ List.mem_cons_self)
  have ndBx : [legName (M.name bx),hostIn bx,hostName (M.name bx)].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨hsx.2.1,hsx.2.2⟩,hsx.1⟩
  have ndBy : [legName (M.name ay),hostIn ay,hostName (M.name ay)].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨hsy.2.1,hsy.2.2⟩,hsy.1⟩
  obtain ⟨vh₁,wfh₁,nh₁,keeph₁,namesh₁,wu₁,progh₁⟩ := T.insertHostCopy_spec m₀ wf₀ (T.L.corner sd) (legName (M.name bx))
    (hostIn bx) (hostName (M.name bx)) u₁ _ hn₀ (by rw [macroWord_extendEmpty m W.wf]; exact hostIn' bx bxB) ndBx u₁m
  have hnh₁ : m₁.2.2.Perm (cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) :: (copyNode T.L (legs (M.vertex d)) :: copyNode T.L (legs (M.vertex e)) ::
        M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
        cornerNode (T.L.corner sd) (legName (M.name bx)) u₁ (hostName (M.name bx)) :: copyNode T.L [hostIn bx,u₁] ::
        (S d ++ S bx ++ S e ++ S ay ++ F d ++ F e ++ Rst))) := by
    rw [← cby]; refine nh₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have byIn : hostIn ay ∈ m.2.1.map Prod.fst :=
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem byB))))))
      (hostIn ay,false) (by simp [cornerNode])
  have u₂m₁ : u₂ ∉ m₁.2.1.map Prod.fst := fun h => by
    rcases namesh₁ u₂ h with h | h
    · exact u₂m h
    · exact u₁₂ h.symm
  obtain ⟨vh₂,wfh₂,nh₂,keeph₂,namesh₂,wu₂,progh₂⟩ := T.insertHostCopy_spec m₁ wfh₁ (T.L.corner (M.shore e))
    (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂ _ hnh₁
    (by rw [(keeph₁ _ byIn).2,macroWord_extendEmpty m W.wf]; exact hostIn' ay byB) ndBy u₂m₁
  set X₁ := copyNode T.L (legs (M.vertex e)) :: M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
    (cornerNode (T.L.corner sd) (legName (M.name bx)) u₁ (hostName (M.name bx)) :: copyNode T.L [hostIn bx,u₁] ::
      (S d ++ S bx ++ S e ++ S ay ++ F d ++ F e ++ Rst)) ++
    [cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)),
      copyNode T.L [hostIn ay,u₂]] with hX₁
  have hnh₂ : m₂.2.2.Perm ([copyNode T.L (legs (M.vertex d))] ++ X₁) := by
    refine nh₂.trans ?_
    rw [hX₁,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  obtain ⟨v₁',wf₁',n₁⟩ := T.permCopy_spec m₂ wfh₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d)))
    (rotateAt_perm _ _).symm X₁ hnh₂
  have hmP : mP = T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))) := rfl
  have v₁ : macroDenote T.alphabet m₂ = macroDenote T.alphabet mP := v₁'
  have wf₁ : mP.WellFormed := wf₁'
  have n₁' : mP.2.2.Perm ([copyNode T.L (legs (M.vertex e))] ++ (M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
      (cornerNode (T.L.corner sd) (legName (M.name bx)) u₁ (hostName (M.name bx)) :: copyNode T.L [hostIn bx,u₁] ::
        (S d ++ S bx ++ S e ++ S ay ++ F d ++ F e ++ Rst)) ++
      [cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)),
        copyNode T.L [hostIn ay,u₂]] ++ [copyNode T.L (root d :: (osx ++ [root bx]))])) := by
    refine n₁.trans ?_
    rw [hX₁,hrx']; exact List.Perm.refl _
  obtain ⟨v₂',wf₂',n₂'⟩ := T.permCopy_spec mP wf₁ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    (rotateAt_perm _ _).symm _ n₁'
  have v₂ : macroDenote T.alphabet mP = macroDenote T.alphabet m₃ := v₂'
  have wf₂ : m₃.WellFormed := wf₂'
  have n₂ : m₃.2.2.Perm ((M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
      (cornerNode (T.L.corner sd) (legName (M.name bx)) u₁ (hostName (M.name bx)) :: copyNode T.L [hostIn bx,u₁] ::
        (S d ++ S bx ++ S e ++ S ay ++ F d ++ F e ++ Rst)) ++
      [cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)),
        copyNode T.L [hostIn ay,u₂]] ++ [copyNode T.L (root d :: (osx ++ [root bx]))]) ++
      [copyNode T.L (root e :: root ay :: osy)]) := n₂'.trans (by rw [hry'])
  have m₃eq : m₃ = T.permCopy mP (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) := rfl
  have w₃ : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₃ x = macroWord m x := fun x hx => by
    rw [m₃eq,T.permCopy_word,hmP,T.permCopy_word,(keeph₂ x (keeph₁ x hx).1).2,(keeph₁ x hx).2,
      macroWord_extendEmpty m W.wf]
  have names₃ : ∀ x ∈ m₃.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst ∨ x = u₁ ∨ x = u₂ := fun x h => by
    have h' := T.permCopy_names' _ _ _ x (T.permCopy_names' _ _ _ x h)
    rcases namesh₂ x h' with h | h
    · rcases namesh₁ x h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have names₃' : ∀ x ∈ m.2.1.map Prod.fst, x ∈ m₃.2.1.map Prod.fst := fun x h =>
    (T.permCopy_names mP _ _ x (T.permCopy_names m₂ _ _ x (keeph₂ x (keeph₁ x h).1).1).1).1
  have prog₃ : m₃.1 = m.1 ++ [.empty] := by
    show (T.permCopy mP _ _).1 = _
    rw [T.permCopy_prog,hmP,T.permCopy_prog,progh₂,progh₁]; rfl
  have empty₃ : m₃.1.word m.1.length = [] := by rw [prog₃]; exact word_append_empty m.1
  have len₃ : m.1.length < m₃.1.length := by rw [prog₃]; simp
  -- the two ends of the old ribbons and the two new ribbons
  have opp₃ : OldOpposite T.oldLetters m → OldOpposite T.oldLetters m₃ := fun opp => by
    have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
    have o₁ : OldOpposite T.oldLetters m₁ := T.oldOpposite_insertHostCopy m₀
      (opp.extendWords (NamesOK.of_wellFormed W.wf) _) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) u₁ (List.singleton_sublist.mpr (hn₀.symm.subset List.mem_cons_self)).subperm
      ⟨_,by rw [wu₁]; exact List.mem_singleton_self _,hostOld⟩
    have o₂ : OldOpposite T.oldLetters m₂ := T.oldOpposite_insertHostCopy m₁ o₁ (T.L.corner (M.shore e))
      (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂
      (List.singleton_sublist.mpr (hnh₁.symm.subset List.mem_cons_self)).subperm
      ⟨_,by rw [wu₂]; exact List.mem_singleton_self _,hostOld⟩
    have oP : OldOpposite T.oldLetters mP := T.oldOpposite_permCopy m₂ o₂ _ _
      ((List.sublist_append_left _ _).subperm.trans hnh₂.symm.subperm) fun x hx => (rotateAt_perm _ _).symm.subset hx
    exact T.oldOpposite_permCopy mP oP _ _
      ((List.sublist_append_left _ _).subperm.trans n₁'.symm.subperm) fun x hx => (rotateAt_perm _ _).symm.subset hx
  have ids : ∀ u ∈ [u₁,u₂], u ∈ m₃.2.1.map Prod.fst ∧ macroWord m₃ u = [(T.L.host,false)] := by
    have uIn₁ : u₁ ∈ m₁.2.1.map Prod.fst := wfh₁.ports _
      (nh₁.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) (u₁,false)
      (by simp [copyNode])
    have uIn₂ : u₂ ∈ m₂.2.1.map Prod.fst := wfh₂.ports _
      (nh₂.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) (u₂,false)
      (by simp [copyNode])
    have toM₃ : ∀ x ∈ m₂.2.1.map Prod.fst, x ∈ m₃.2.1.map Prod.fst ∧ macroWord m₃ x = macroWord m₂ x := fun x hx => by
      have a := T.permCopy_names m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))) x hx
      have c := T.permCopy_names mP (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) x a.1
      exact ⟨c.1,c.2.trans a.2⟩
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with h | h <;> rw [h]
    · have k₁ := keeph₂ u₁ uIn₁
      have a := toM₃ u₁ k₁.1
      exact ⟨a.1,by rw [a.2,k₁.2,wu₁]⟩
    · have a := toM₃ u₂ uIn₂
      exact ⟨a.1,by rw [a.2,wu₂]⟩
  -- the pass
  have lw : legName (M.name d) = linkEnd (root d) (stem d) := (W.ends d dB).symm
  have hdOut : hostName (M.name d) ∈ m.2.1.map Prod.fst :=
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem dB))))))
      (hostName (M.name d),false) (by simp [cornerNode])
  have hdIn : hostIn d ∈ m.2.1.map Prod.fst :=
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem dB))))))
      (hostIn d,false) (by simp [cornerNode])
  have cornerD : M.cornerOf T.L hostIn d = cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d)
      (hostName (M.name d)) := by
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,lw]; rfl
  have hY : Y = copyNode T.L (root e :: root ay :: osy) :: copyNode T.L (root d :: (osx ++ [root bx])) ::
      M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (legName (M.name bx)) u₁ (hostName (M.name bx)) ::
        cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)) ::
        (S d ++ S bx ++ S e ++ S ay ++ F e ++ (Rst ++ [copyNode T.L [hostIn bx,u₁],copyNode T.L [hostIn ay,u₂]])) :=
    rfl
  have hn₃ : m₃.2.2.Perm ((cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) ::
      (fringe d).flatMap (FringeLeaf.nodes T)) ++ Y) := by
    rw [← cornerD]
    refine n₂.trans ?_
    rw [hY,List.perm_iff_count]; intro v
    simp only [hF,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have new0 : ∀ j, j ≠ 3 → j ≠ 4 → sweepName b 0 j ∉ m₃.2.1.map Prod.fst := fun j h₃ h₄ h => by
    rcases names₃ _ h with h | h | h
    · have := hb _ h; have := sweepName_ge b 0 j; omega
    · exact h₃ (sweepName_injective b h).2
    · exact h₄ (sweepName_injective b h).2
  have ndσ : (((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]).Nodup := by
    refine List.nodup_append.mpr ⟨olds_d.map_on fun a ha c _ h => passName_injOn b 0 5 _ ha h,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
        not_false_eq_true]
      refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective b h).2 <;> omega
    · intro a ha c hc h
      subst h
      obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with h | h | h <;> have := (sweepName_injective b h).2 <;> omega
  have freshNew : ∀ x ∈ ((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2],
      x ∉ m₃.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact new0 _ (by omega) (by omega)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> rw [h] <;> exact new0 _ (by omega) (by omega)
  have leavesD := fun f hf => W.leaves d dB f hf
  have shapes : ∀ f ∈ fringe d, T.LeafShape (macroWord m₃) f := fun f hf => by
    obtain ⟨mem,fl,ch,oi,-⟩ := leavesD f hf
    refine LeafShape.congr T ⟨mem,fl,ch,oi⟩ fun x hx => w₃ x (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  have subS : (S d).Subperm m₃.2.2 := by
    refine List.subperm_ext_iff.mpr fun v _ => ?_
    rw [hn₃.count_eq,hY]
    simp only [List.count_append,List.count_cons,List.cons_append]
    omega
  have legsIn : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∈ m₃.2.1.map Prod.fst := by
    intro x hx
    by_cases hL : stem d = []
    · have hx' : x = root d := by
        simp only [hL,linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at hx; exact hx
      subst hx'
      have hv : copyNode T.L (root d :: (osx ++ [root bx])) ∈ m₃.2.2 := hn₃.symm.subset (by rw [hY]; simp)
      exact wf₂.ports _ hv (root d,false) (by simp [copyNode])
    · rcases List.mem_append.mp hx with hx | hx
      · exact m₃.portList_mem wf₂ subS (linkLegs_mem_portList _ _ _ hL x hx)
      · exact m₃.portList_mem wf₂ subS ((linkNodes_portList _ (root d) (stem d)).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ hx)))
  have hostsOld₃ : ∀ f ∈ fringe d, macroWord m₃ f.hostOut = [(T.L.host,false)] := fun f hf => by
    rw [w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))]
    exact W.hostOutWord d dB f hf
  have whx₃ : macroWord m₃ (hostName (M.name d)) = [(T.L.host,false)] := by
    rw [w₃ _ hdOut]; exact W.hostWord d dB
  have cw₃ : ChainWords (macroWord m₃) T.oldLetters T.letterPath (T.L.strand sd) (root d) (stem d) := by
    have c := W.chains d dB
    exact ⟨fun x hx => by rw [w₃ x (W.stemNames dB x (List.mem_append_left _ hx))]; exact c.1 x hx,fun l hl => by
      rw [w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))),
        w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))]
      exact c.2 l hl⟩
  -- the ribbons of the passed path
  have intIn : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ m₃.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact names₃' _ hdOut
    · exact names₃' _ (W.fringe_names dB x ((pathInternal_sublist _).subset h))
  have oldsIn : ∀ x ∈ (fringe d).flatMap leafOld, x ∈ m₃.2.1.map Prod.fst := fun x hx => by
    obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx
    exact names₃' _ (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx'⟩))
  have ndFresh : (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
      (hostName (M.name d) :: pathInternal (fringe d)))).Nodup := by
    have e1 : ((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
        (hostName (M.name d) :: pathInternal (fringe d))) = (((fringe d).flatMap leafOld).map σ ++
        [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]) ++ (hostName (M.name d) :: pathInternal (fringe d)) := by
      simp
    rw [e1]
    exact List.nodup_append.mpr ⟨ndσ,ndPath.sublist ((pathInternal_sublist _).cons_cons _),
      fun a ha c hc h => by subst h; exact freshNew a ha (intIn a hc)⟩
  -- the words of the ribbons the insertions and the listings move
  have strandNot : ∀ (t : Bool) (x : ℕ) (mm : Macro), macroWord mm x = [(T.L.strand t,false)] →
      ∀ a ∈ macroWord mm x, a.1 ∉ T.oldLetters := fun t x mm h a ha => by
    rw [h, List.mem_singleton] at ha
    rw [ha]
    exact T.strand_notOld t
  have hostNot : ∀ (x : ℕ) (mm : Macro), macroWord mm x = [(T.L.host,false)] →
      ∀ a ∈ macroWord mm x, a.1 ∉ T.oldLetters := fun x mm h a ha => by
    rw [h, List.mem_singleton] at ha
    rw [ha]
    exact T.physicalLetters.2.2
  have legWord : ∀ i ∈ M.blackDarts, macroWord m (legName (M.name i)) = [(T.L.strand (M.shore i),false)] :=
    fun i hi => by rw [← W.ends i hi]; exact (W.chains i hi).1 _ (linkEnd_mem _ _)
  have cornerIn : ∀ i ∈ M.blackDarts, ∀ q ∈ (M.cornerOf T.L hostIn i).2, q.1 ∈ m.2.1.map Prod.fst := fun i hi q hq =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi)))))) q hq
  have legIn : ∀ i ∈ M.blackDarts, legName (M.name i) ∈ m.2.1.map Prod.fst := fun i hi =>
    cornerIn i hi (legName (M.name i), false) (by simp [LiveMap.cornerOf, cornerNode])
  have hostOutIn : ∀ i ∈ M.blackDarts, hostName (M.name i) ∈ m.2.1.map Prod.fst := fun i hi =>
    cornerIn i hi (hostName (M.name i), false) (by simp [LiveMap.cornerOf, cornerNode])
  have copyIn : ∀ v ∈ M.vertexReps, ∀ x ∈ legs v, x ∈ m.2.1.map Prod.fst := fun v hv x hx =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hv))))))
      (x, false) (by simp [copyNode, hx])
  have rootWord : ∀ v ∈ M.vertexReps, ∀ x ∈ legs v, ∀ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
    intro v hv x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((W.copyLegs v hv).subset hx)
    exact strandNot _ _ _ ((W.chains i (List.mem_filter.mp hi).1).1 _ (head_mem_linkLegs _ _))
  have keep₁ : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₁ x = macroWord m x := fun x hx => by
    rw [(keeph₁ x hx).2, macroWord_extendEmpty m W.wf]
  have keep₂ : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₂ x = macroWord m x := fun x hx => by
    rw [(keeph₂ x (keeph₁ x hx).1).2, keep₁ x hx]
  refine ⟨⟨_, hn₀⟩, hostIn' bx bxB, ndBx, u₁m, fun x hx => ?_, wfh₁, ⟨_, hnh₁⟩,
    by rw [keep₁ _ byIn]; exact hostIn' ay byB, ndBy, u₂m₁, fun x hx => ?_, wfh₂, ⟨_, hnh₂⟩, fun x hx => ?_, wf₁,
    ⟨_, n₁'⟩, fun x hx => ?_, wf₂, v₀.trans (vh₁.trans (vh₂.trans (v₁.trans v₂))), prog₃, opp₃, ids, hn₃,
    W.paths d dB, ndPath, shapes, hostsOld₃, whx₃, by rw [w₃ _ hdIn]; exact hostIn' d dB, ℓOld, aOld, freshNew,
    ndσ, ndFresh, cw₃, legsIn, intIn, oldsIn, empty₃, len₃, T.leafOld_old (macroWord m₃) (fringe d) shapes, names₃,
    fun x hx => ⟨names₃' x hx, w₃ x hx⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact strandNot _ _ _ (legWord bx bxB)
    · exact hostNot _ _ (W.hostWord bx bxB)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [keep₁ _ (legIn ay byB)]; exact strandNot _ _ _ (legWord ay byB)
    · rw [keep₁ _ (hostOutIn ay byB)]; exact hostNot _ _ (W.hostWord ay byB)
  · rw [keep₂ x (copyIn _ vx x hx)]
    exact rootWord _ vx x hx
  · rw [hmP, T.permCopy_word, keep₂ x (copyIn _ vy x hx)]
    exact rootWord _ vy x hx

/-- **The pass of the corner of `d` on a written state** (Lemma 14.9): after the empty word, the COPY nodes read from
the corners of the face and the pass of the corner of `d` over the fringe leaves of `d`, the drawing has the value of
the state and is well formed; its nodes are the COPY nodes at `x` (the bare corner `bx` last) and `y` (the bare corner
`ay` second) with the stems of the four darts (the stem of `d` with the pass strip), the corners of `e`, `bx`, `ay` and
the passed corner of `d`, the fringe leaves of `e` and the moved leaves of
`d`, and others; the old ribbons outside the passed path keep their words, the new names are of the step `0`, and
the moved leaves keep their shape. -/
theorem tag1_passStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    macroDenote T.alphabet m = macroDenote T.alphabet m₄ ∧ m₄.WellFormed ∧
    (∃ Z, m₄.2.2.Perm ((copyNode T.L (root d :: (osx ++ [root bx])) :: linkNodes (T.strip sd) (root d) La) ++
      (linkNodes (T.strip sd) (root bx) (stem bx) ++ (copyNode T.L (root e :: root ay :: osy) ::
        (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (legName (M.name bx)) (sweepName b 0 3)
            (hostName (M.name bx)) :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
              ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z))))))) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∈ m₄.2.1.map Prod.fst ∧ macroWord m₄ x = macroWord m x) ∧
    (∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ j, x = sweepName b 0 j) ∧
    ChainWords (macroWord m₄) T.oldLetters T.letterPath (T.L.strand sd) (root d) La ∧
    macroWord m₄ vIn = [(T.L.host,false)] ∧
    (∀ g ∈ fd, macroWord m₄ g.hostOut = [(T.L.host,false)] ∧ T.LeafShape (macroWord m₄) g ∧
      PathChain T.letterPath 1 (macroWord m₄ g.input)) ∧
    m₄.1.word m.1.length = [] ∧ m.1.length < m₄.1.length ∧
    (∀ u ∈ [sweepName b 0 3,sweepName b 0 4], u ∈ m₄.2.1.map Prod.fst ∧
      macroWord m₄ u = [(T.L.host,false)]) ∧
    macroWord m₄ (hostIn e) = [(T.L.host,false)] ∧
    (∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m₄) ∧
    T.OldSteps m.1 m.1.length (fun x => x) m m₄ ∧
    (OldOpposite T.oldLetters m → OldOpposite T.oldLetters m₄) ∧
    (∀ lab : ℕ → LabelledWord, ReplaysOn T.oldLetters m lab → (∀ k j, lab (sweepName b k j) = []) →
      ReplaysOn T.oldLetters m₄ (replayRecord lab (if fringe d = [] then [] else
        passEvents (fun x => (macroWord m₃ x).length) (fun j => sweepName b 1 (3 + j)) σ (fringe d)
          (sweepName b 0 1) (sweepName b 0 2))) ∧
      ∀ x, (∀ j, x ≠ sweepName b 0 j) → (∀ j, x ≠ sweepName b 1 (3 + j)) →
        replayRecord lab (if fringe d = [] then [] else
          passEvents (fun x => (macroWord m₃ x).length) (fun j => sweepName b 1 (3 + j)) σ (fringe d)
            (sweepName b 0 1) (sweepName b 0 2)) x = lab x) ∧
    (m.toMap.IsPlanar → m₄.toMap.IsPlanar) ∧ (T.OldBased m → T.OldBased m₄) := by
  intro e bx ay sd osx osy m₁ m₂ m₃ σ m₄ La fd vIn
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have hbx : bx = M.rotBefore (M.pair (M.face d)) := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have hosx : osx = tag1OthersX M legs root d := rfl
  have hosy : osy = tag1OthersY M legs root d := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  obtain ⟨-,inB,-,-,-,-,-,sbx,sby,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨-,-,-,chainOut⟩ := bigon_pass_sep T m hostIn legs physical old root stem fringe W d bb
  have mem4 : ∀ i ∈ [d,e,bx,ay], i ∈ M.blackDarts := inB
  have dB := mem4 d (by simp)
  have eB := mem4 e (by simp)
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  obtain ⟨⟨X₀,hn₀⟩,wbx,ndBx,u₁m,-,wfh₁,⟨X₁,hnh₁⟩,way,ndBy,u₂m₁,-,wfh₂,⟨X₂,hnh₂⟩,-,wf₁,⟨XP,n₁'⟩,-,wf₂,v₃,prog₃,
    opp₃,ids,hn₃,path,ndPath,shapes,hostsOld₃,whx₃,whd,ℓOld,aOld,freshNew,ndσ,ndFresh,cw₃,legsIn,intIn,oldsIn,
    empty₃,len₃,oldsOld,names₃,keep₃⟩ :=
    T.tag1_passInputs M m hostIn legs physical old root stem fringe W d bb b hb hrx hry
  have len₃ : m.1.length < m₃.1.length := len₃
  set u₁ := sweepName b 0 3 with hu₁
  set u₂ := sweepName b 0 4 with hu₂
  have wf₀ : (m.extendWords [.empty]).WellFormed := m.wellFormed_extendWords W.wf _
  have hdOut : hostName (M.name d) ∈ m.2.1.map Prod.fst :=
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem dB))))))
      (hostName (M.name d),false) (by simp [cornerNode])
  have ℓIn : linkEnd (root d) (stem d) ∈ m₃.2.1.map Prod.fst := legsIn _ (List.mem_append_left _ (linkEnd_mem _ _))
  have leavesD := fun f hf => W.leaves d dB f hf
  have spec := T.passOpt_spec m₃ wf₂ sd σ (fringe d) (root d) (stem d) (hostIn d) (hostName (M.name d)) (hostIn e)
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length _ hn₃ path ndPath shapes hostsOld₃
    (fun f hf => by
      rw [(keep₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))).2]
      exact (leavesD f hf).2.2.2.2)
    whx₃ whd ℓOld aOld freshNew ndσ cw₃ legsIn chainOut empty₃ len₃ mates
  obtain ⟨val,wf₄,n₄,keep₄,names₄,cw₄,win₄,len₄,word₄⟩ := spec
  have notP : ∀ u, b ≤ u → u ∉ hostName (M.name d) :: pathInternal (fringe d) := fun u hu h => by
    rcases List.mem_cons.mp h with h | h
    · have := hb _ hdOut; omega
    · have := hb u (W.fringe_names dB u ((pathInternal_sublist _).subset h)); omega
  refine ⟨v₃.trans val,wf₄,?_,fun x hx hI => ?_,fun x hx => ?_,cw₄,win₄,?_,
    by rw [word₄ _ len₃]; exact empty₃,lt_of_lt_of_le len₃ len₄,?_,?_,?_,?_,fun opp => ?_,fun lab rep emptyL => ?_,
    fun planar => ?_,fun based => ?_⟩
  · -- the nodes
    have hLa : linkNodes (T.strip sd) (root d) La = linkNodes (T.strip sd) (root d) (stem d) ++
        T.passStrip sd (fringe d) (linkEnd (root d) (stem d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) :=
      linkNodes_passLinks T sd (fringe d) (root d) (stem d) _ _ _
    rw [hLa]
    by_cases hfd : fringe d = []
    · refine ⟨blackBigonRest T M hostIn legs old root stem fringe d ++
        [copyNode T.L [hostIn bx,u₁],copyNode T.L [hostIn ay,u₂]],n₄.trans ?_⟩
      simp only [hvIn,hfd',hLa',passExtra,passStrip,hfd,↓reduceIte,List.nil_append,List.map_nil,shiftPath,
        List.flatMap_nil,List.append_nil]
      simp only [hsd,he,hbx,hby,hosx,hosy,sbx,sby]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
        List.append_assoc]
      omega
    · refine ⟨blackBigonRest T M hostIn legs old root stem fringe d ++
        [copyNode T.L [hostIn bx,u₁],copyNode T.L [hostIn ay,u₂]] ++
        [bundleNode m.1.length (m₃.crossAt (pathCrossings (fringe d))) (sweepName b 0 2)
        (pathCrossings (fringe d)),unbundleNode m.1.length (m₃.crossAt (pathCrossings (fringe d))) (sweepName b 0 1) σ
        (pathCrossings (fringe d))],n₄.trans ?_⟩
      simp only [hvIn,hfd',hLa',passExtra,passStrip,hfd,↓reduceIte]
      simp only [hsd,he,hbx,hby,hosx,hosy,sbx,sby]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
        List.append_assoc]
      omega
  · have k := keep₄ x (keep₃ x hx).1 hI
    exact ⟨k.1,k.2.trans (keep₃ x hx).2⟩
  · rcases names₄ x hx with h | h
    · rcases names₃ x h with h | h | h
      · exact Or.inl (hb x h)
      · exact Or.inr ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨_,rfl⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h <;> exact Or.inr ⟨_,h⟩
  · -- the moved leaves
    intro g hg
    by_cases hfd : fringe d = []
    · simp [fd,hfd,shiftPath] at hg
    have hp : m₄ = T.passStep m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
        (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length := by
      simp only [m₄,passOpt,hfd,↓reduceIte]
    obtain ⟨wInt,wσ,-,-⟩ := T.passStep_words m₃ wf₂ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length ndFresh freshNew
      intIn ℓIn oldsIn
    rw [← hp] at wInt wσ
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
    obtain ⟨mem₀,fl₀,ch₀,oi₀,ba₀⟩ := leavesD g₀ hg₀
    have legs : ∀ x ∈ linkLegs g₀.leg g₀.links, macroWord m₄ x = macroWord m₃ x := fun x hx =>
      wInt x (List.mem_cons_of_mem _ (legs_internal (fringe d) g₀ hg₀ x hx))
    have olds : ∀ x ∈ leafOld g₀, macroWord m₄ (σ x) = macroWord m₃ x := fun x hx =>
      wσ x (List.mem_flatMap.mpr ⟨g₀,hg₀,hx⟩)
    refine ⟨?_,?_,?_⟩
    · have mem := shift_hostOut σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
      rw [wInt _ mem]
      rcases shift_hostOut' σ (hostName (M.name d)) (fringe d) (hostIn d) g hg with h | ⟨g₁,hg₁,h⟩
      · rw [h]; exact whx₃
      · rw [h]; exact hostsOld₃ g₁ hg₁
    · rw [eg]; exact LeafShape.rename T (shapes g₀ hg₀) σ g.hostIn g.hostOut legs olds
    · rw [eg]
      show PathChain T.letterPath 1 (macroWord m₄ (σ g₀.input))
      rw [olds _ List.mem_cons_self,
        (keep₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨g₀,hg₀,by simp [leafRibbons]⟩))).2]
      exact ba₀
  · -- the identity ribbons
    intro u hu
    have ge : b ≤ u := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with h | h <;> rw [h] <;> exact sweepName_ge b 0 _
    have i := ids u hu
    have k := keep₄ u i.1 (notP u ge)
    exact ⟨k.1,k.2.trans i.2⟩
  · -- the host ribbon read by the corner of `e`
    have eIn : hostIn e ∈ m.2.1.map Prod.fst :=
      W.wf.ports _ (W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem eB))))))
        (hostIn e,false) (by simp [cornerNode])
    by_cases hfd : fringe d = []
    · have hp : m₄ = m₃ := by simp only [m₄,passOpt,hfd,↓reduceIte]
      rw [hp,(keep₃ _ eIn).2]; exact hostIn' e eB
    · have perm := leafRibbons_perm (fringe d) (hostName (M.name d)) hfd
      rw [pathFinish_of_hostPath (fringe d) _ (hostIn e) path] at perm
      have nd' : (hostName (M.name d) :: hostIn e :: (pathInternal (fringe d) ++ (fringe d).flatMap leafOld)).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndPath).1 (perm.symm.subset h),
          perm.nodup_iff.mp (List.nodup_cons.mp ndPath).2⟩
      have nI : hostIn e ∉ hostName (M.name d) :: pathInternal (fringe d) := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact (List.nodup_cons.mp nd').1 (by rw [← h]; exact List.mem_cons_self)
        · exact (List.nodup_cons.mp (List.nodup_cons.mp nd').2).1 (List.mem_append_left _ h)
      rw [(keep₄ _ (keep₃ _ eIn).1 nI).2,(keep₃ _ eIn).2]; exact hostIn' e eB
  · -- the typing of the route
    intro R P
    have st₁ := T.typedStep_insertHostCopy R P (m.extendWords [.empty]) wf₀ sd (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) u₁ (List.singleton_sublist.mpr (hn₀.symm.subset List.mem_cons_self)).subperm u₁m
    have st₂ := T.typedStep_insertHostCopy R P m₁ wfh₁ (M.shore e) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) u₂ (List.singleton_sublist.mpr (hnh₁.symm.subset List.mem_cons_self)).subperm u₂m₁
    have st₃ := T.typedStep_permCopy_any R P m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d)))
    have st₄ := T.typedStep_permCopy_any R P (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    have st₅ := T.typedStep_passOpt R P m₃ wf₂ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length _ hn₃ path
      ndPath (fun f hf => (leavesD f hf).1) ℓOld aOld freshNew ndFresh empty₃ len₃
    exact (typedStep_extendWords T R m W.wf _).trans T (st₁.trans T (st₂.trans T (st₃.trans T (st₄.trans T st₅))))
  · -- the junctions of the pass read old words
    have s₃ : T.OldSteps m.1 m.1.length (fun x => x) m m₃ :=
      ((((T.oldSteps_extendWords m.1 m.1.length m).trans T (T.oldSteps_insertHostCopy m.1 m.1.length _ sd
        (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) u₁)).trans T (T.oldSteps_insertHostCopy m.1
        m.1.length _ (M.shore e) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂)).trans T
        (T.oldSteps_permCopy m.1 m.1.length _ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))).trans T
        (T.oldSteps_permCopy m.1 m.1.length _ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))))
    exact s₃.trans T (T.oldSteps_passOpt m.1 m₃ ⟨[.empty],prog₃⟩ (NamesOK.of_wellFormed wf₂) (by omega) sd σ
      (fringe d) _ _ _ _ _ _ _ m.1.length (fun f hf => (leavesD f hf).1) oldsOld)
  · -- the two ends of the old ribbons
    exact T.passOpt_opposite m₃ wf₂ (opp₃ opp) sd σ (fringe d) (root d) (stem d) (hostIn d) (hostName (M.name d))
      (hostIn e) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length _ hn₃ path ndPath shapes hostsOld₃
      whx₃ freshNew ndσ cw₃
  · -- the replay of the pass
    have r₂ : ReplaysOn T.oldLetters m₂ lab := T.replaysOn_insertHostCopy m₁ wfh₁ (T.L.corner (M.shore e))
      (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂ _ hnh₁ way ndBy u₂m₁
      (T.replaysOn_insertHostCopy _ wf₀ (T.L.corner sd) (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) u₁
        _ hn₀ (by rw [macroWord_extendEmpty m W.wf]; exact wbx) ndBx u₁m
        (rep.extendWords (NamesOK.of_wellFormed W.wf) _))
    have tmpNe : ∀ j j', sweepName b 1 (3 + j) ≠ sweepName b 0 j' := fun j j' h => by
      have := (sweepName_injective b h).1
      omega
    obtain ⟨r,off⟩ := T.replaysOn_passOpt m₃ (NamesOK.of_wellFormed wf₂) sd σ (fringe d) (linkEnd (root d) (stem d))
      (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
      freshNew ndFresh intIn oldsIn ℓIn
      ⟨_,by rw [cw₃.1 _ (linkEnd_mem _ _)]; exact List.mem_singleton_self _,T.strand_notOld sd⟩ oldsOld
      (fun j => sweepName b 1 (3 + j)) (fun j j' h => by have := (sweepName_injective b h).2; omega) lab
      (T.replaysOn_permCopy _ _ _ (T.replaysOn_permCopy m₂ _ _ r₂)) (fun _ => emptyL _ _) (emptyL _ _) (emptyL _ _)
      (fun _ _ => emptyL _ _) fun j => ⟨fun h => by
        rcases names₃ _ h with h | h | h
        · have := hb _ h
          have := sweepName_ge b 1 (3 + j)
          omega
        · exact tmpNe j 3 h
        · exact tmpNe j 4 h,tmpNe j 1,tmpNe j 2,fun _ _ => tmpNe j _⟩
    refine ⟨r,fun x h₀ h₁ => off x (h₀ 1) (h₀ 2) (fun hx => ?_) h₁⟩
    obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx
    exact h₀ _ rfl
  · -- the drawing stays plane
    have p₁ : m₁.toMap.IsPlanar := T.insertHostCopy_isPlanar _ wf₀ (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) u₁ _ hn₀ u₁m planar
    have p₂ : m₂.toMap.IsPlanar := T.insertHostCopy_isPlanar m₁ wfh₁ (T.L.corner (M.shore e)) (legName (M.name ay))
      (hostIn ay) (hostName (M.name ay)) u₂ _ hnh₁ u₂m₁ p₁
    have pP := T.permCopy_isPlanar m₂ wfh₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))) _ hnh₂
      (rotateAt_isRotated _ _).symm p₂
    have p₃ : m₃.toMap.IsPlanar := T.permCopy_isPlanar _ wf₁ (legs (M.vertex e))
      (rotateAt (root e) (legs (M.vertex e))) _ n₁' (rotateAt_isRotated _ _).symm pP
    exact T.passOpt_isPlanar m₃ wf₂ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length _ hn₃ path ndPath
      (fun f hf => (leavesD f hf).2.1) ℓOld aOld freshNew ndσ p₃
  · -- the based words of the old ribbons
    have bxIn : hostIn bx ∈ m.2.1.map Prod.fst := W.wf.ports _ (hn₀.symm.subset List.mem_cons_self) (hostIn bx,false)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have ayIn : hostIn ay ∈ m₁.2.1.map Prod.fst := wfh₁.ports _ (hnh₁.symm.subset List.mem_cons_self)
      (hostIn ay,false) (List.mem_cons_of_mem _ List.mem_cons_self)
    have b₃ : T.OldBased m₃ := ((((based.extendWords (NamesOK.of_wellFormed W.wf) _).insertHostCopy _ _ _ _ u₁
      bxIn).insertHostCopy _ _ _ _ u₂ ayIn).permCopy _ _).permCopy _ _
    exact b₃.passOpt (NamesOK.of_wellFormed wf₂) sd σ (fringe d) _ _ _ _ _ _ _ m.1.length oldsIn ℓIn intIn

end ReplayTable

end SymPlGH.Record.Direct
