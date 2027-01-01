module

public import SymPlGH.Even.Direct.Leaf.LeafPetalSeparation
public import SymPlGH.Even.Direct.Leaf.LeafPetalSweep

/-!
# The preparation of the black leaf petal on a written state

See Lemma 14.9. The stages of the preparation of the writer of the black leaf petal:
the endpoint of degree two (`leafPrepare_spec`: its chain contracts at the one-leg COPY node and one strip on the empty
word is inserted on its stem), the pass of the corner of `d` with the COPY node of the hub read from the corner of the
face (`tag2_passStage`), the leaf (`tag2_leafStage`) and the hub (`tag2_yStage`, as the endpoint `y` of the black
bigon).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The preparation of an endpoint of degree two** (Section 14): the chain `La` on the one leg `r₀` of its
COPY node contracts and one strip on the empty word is inserted on the stem. The value is kept and the drawing stays
well formed; the other nodes are renamed by the merge of the `Y` pairs of the chain; the ribbons outside the inner legs
and the second `Y` ribbons keep their names and words; the new names are of the step `K`; the endpoint carries the
words of an endpoint of degree two. -/
theorem leafPrepare_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ : ℕ) (La : List StripLink)
    (X : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La) ++ X))
    (nd : (linkLegs r₀ La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ La)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    let V := leafSide r₀ La base K
    let m' := T.leafPrepare m s r₀ La base K e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    m'.2.2.Perm (X.map (renameNode (mergeRename (chainPairs La))) ++ [copyNode T.L [V.n],bundleNode e₀ e₀ V.y₂ [],
      stripNode (T.strip s) V.ℓ V.y₁ V.y₂ V.n,unbundleNode e₀ e₀ V.y₁ (fun e => e) []]) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ (linkLegs r₀ La).dropLast → x ∉ (chainPairs La).map Prod.snd →
      x ∈ m'.2.1.map Prod.fst ∧ macroWord m' x = macroWord m x) ∧
    (∀ x ∈ m'.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst ∨ x ∈ [V.n,V.y₁,V.y₂]) ∧
    (∀ x ∈ m'.2.1.map Prod.fst, x < base ∨ ∃ k' j, k' < K + 1 ∧ x = sweepName base k' j) ∧
    T.GraftSideWords (macroWord m') s V ∧
    m'.1 = m.1 ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m' := by
  intro V m'
  obtain ⟨nD,keepD,namesD,progD⟩ := T.dropChain_spec m s r₀ La X hn
  set mD := T.dropChain m s r₀ La with hmD
  have wfD : mD.WellFormed := T.dropChain_wellFormed m wf s r₀ La X hn nd
  have vD : macroDenote T.alphabet m = macroDenote T.alphabet mD := T.macroDenote_dropChain m wf s r₀ La X hn nd cw
  set ℓ := linkEnd r₀ La with hℓ
  -- the last leg of the chain is kept
  have split := linkLegs_dropLast_end r₀ La
  have ndL : (linkLegs r₀ La).Nodup := (List.nodup_append.mp nd).1
  have ℓI : ℓ ∉ (linkLegs r₀ La).dropLast := by
    intro h
    rw [split] at ndL
    exact (List.nodup_append.mp ndL).2.2 ℓ h ℓ (List.mem_singleton_self _) rfl
  have sndY : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ La.flatMap fun l => [l.1,l.2.1] := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have ℓS : ℓ ∉ (chainPairs La).map Prod.snd := fun h =>
    (List.nodup_append.mp nd).2.2 ℓ (linkEnd_mem r₀ La) ℓ (sndY ℓ h) rfl
  have sub : (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ℓIn : ℓ ∈ m.2.1.map Prod.fst :=
    m.portList_mem wf sub ((T.oneLegChain_portList s r₀ La).symm.subset (by simp [hℓ]))
  have kℓ := keepD ℓ ℓIn ℓI ℓS
  have wℓ : macroWord m ℓ = [(T.L.strand s,false)] := cw.1 ℓ (linkEnd_mem r₀ La)
  -- the strip on the empty word
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have newD : ∀ x ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], x ∉ mD.2.1.map Prod.fst := by
    intro x hx h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact newK _ (namesD _ h)
  have ndN : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have hnD : mD.2.2.Perm (copyNode T.L (ℓ :: []) :: X.map (renameNode (mergeRename (chainPairs La)))) :=
    nD.trans List.perm_append_comm
  have emD : mD.1.word e₀ = [] := by rw [progD]; exact empty
  have lnD : e₀ < mD.1.length := by rw [progD]; exact helen
  obtain ⟨vI,wfI,nI,keepI,namesI,wn,wy₁,wy₂,progI⟩ := T.insertStrip_spec mD wfD s ℓ (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ [] _ hnD (by rw [kℓ.2]; exact wℓ) newD ndN emD lnD
  have hm' : m' = T.insertStrip mD s ℓ (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ [] := rfl
  rw [← hm'] at vI wfI nI keepI namesI wn wy₁ wy₂ progI
  refine ⟨vD.trans vI,wfI,nI,fun x hx h₁ h₂ => ?_,fun x hx => ?_,fun x hx => ?_,?_,progI.trans progD,fun R P => ?_⟩
  · have k₁ := keepD x hx h₁ h₂
    have k₂ := keepI x k₁.1
    exact ⟨k₂.1,k₂.2.trans k₁.2⟩
  · rcases namesI x hx with h | h
    · exact Or.inl (namesD x h)
    · exact Or.inr h
  · rcases namesI x hx with h | h
    · rcases fresh x (namesD x h) with h' | ⟨k',j,hk,h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨k',j,by omega,h'⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> exact Or.inr ⟨K,_,by omega,h⟩
  · refine ⟨?_,wn,?_,fun a ha => ?_,?_⟩
    · show macroWord m' ℓ = _
      rw [(keepI ℓ kℓ.1).2,kℓ.2]; exact wℓ
    · show macroWord m' (sweepName base K 2) = macroWord m' (sweepName base K 1)
      rw [wy₁,wy₂]
    · rw [show macroWord m' V.y₁ = [] from wy₁] at ha
      exact absurd ha List.not_mem_nil
    · show PathChain T.letterPath 1 (macroWord m' (sweepName base K 1))
      rw [wy₁]; exact rfl
  · exact (T.typedStep_dropChain R P m wf s r₀ La X hn nd cw).trans T
      (T.typedStep_insertStrip R P mD wfD s ℓ (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ []
        (List.singleton_sublist.mpr (hnD.symm.subset List.mem_cons_self)).subperm newD ndN emD lnD)

/-- **The pass of the corner of `d` at a black leaf petal** (Lemma 14.9): after the empty word, the two-leg COPY node of
the bare corner `ay` of the hub, the COPY node of the hub read from the corner of the face and the pass of the corner of
`d` over the fringe leaves of `d`, the drawing has the value of the state and is well formed; its nodes are the COPY
node of the leaf on its one leg with the stem of `d` and the pass strip, the COPY node of the hub (the bare corner `ay`
second) with the stems of `e` and `ay`, the corners of `e` and `ay` and the passed corner of `d`, the fringe leaves of
`e` and the moved leaves of `d`, and others; the old ribbons outside the passed path keep their words, the new names
are of the step `0`, and the moved leaves keep their shape. -/
theorem tag2_passStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let osy := tag1OthersY M legs root d
    let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    macroDenote T.alphabet m = macroDenote T.alphabet m₄ ∧ m₄.WellFormed ∧
    (∃ Z, m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++
      (copyNode T.L (root e :: root ay :: osy) ::
        (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
              ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z)))))) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∈ m₄.2.1.map Prod.fst ∧ macroWord m₄ x = macroWord m x) ∧
    (∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ j, x = sweepName b 0 j) ∧
    ChainWords (macroWord m₄) T.oldLetters T.letterPath (T.L.strand sd) (root d) La ∧
    macroWord m₄ vIn = [(T.L.host,false)] ∧
    (∀ g ∈ fd, macroWord m₄ g.hostOut = [(T.L.host,false)] ∧ T.LeafShape (macroWord m₄) g ∧
      PathChain T.letterPath 1 (macroWord m₄ g.input)) ∧
    m₄.1.word m.1.length = [] ∧ m.1.length < m₄.1.length ∧
    (sweepName b 0 4 ∈ m₄.2.1.map Prod.fst ∧ macroWord m₄ (sweepName b 0 4) = [(T.L.host,false)]) ∧
    macroWord m₄ (hostIn e) = [(T.L.host,false)] ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m₄ := by
  intro e ay sd osy m₂ m₃ σ m₄ La fd vIn
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  have col := W.coloured
  obtain ⟨-,inB,vby,-,-,-,sby,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  obtain ⟨-,-,-,-,-,ndOld,-,hostSep⟩ := blackLeaf_separation T m hostIn legs physical old root stem fringe W d bl ay
    (mem3 ay (by simp)) vby hub osy py₂
  obtain ⟨ndPath,ℓOld,aOld,chainOut⟩ := leaf_pass_sep T m hostIn legs physical old root stem fringe W d bl hub
  obtain ⟨one,L⟩ := blackLeaf_layout T m hostIn legs physical old root stem fringe W d bl hub
  dsimp only at L
  have oneEq : legs (M.vertex d) = [root d] := List.perm_singleton.mp one
  have say : M.shore ay = M.shore e := sby
  have dB := mem3 d (by simp)
  have eB := mem3 e (by simp)
  have byB := mem3 ay (by simp)
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the empty word, the identity COPY node and the reordered COPY node
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m W.wf _).symm
  set u₂ := sweepName b 0 4 with hu₂
  have u₂ge : b ≤ u₂ := sweepName_ge b 0 4
  have u₂m : u₂ ∉ m.2.1.map Prod.fst := fun h => by have := hb _ h; omega
  set Rst := blackLeafRest T M hostIn legs old root stem fringe d with hRst
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
  have cby : M.cornerOf T.L hostIn ay = cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) := by simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,say]
  have hn₀ : m₀.2.2.Perm (cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) ::
      (copyNode T.L (legs (M.vertex e)) :: copyNode T.L [root d] :: M.cornerOf T.L hostIn d ::
        M.cornerOf T.L hostIn e :: (S d ++ S e ++ S ay ++ F d ++ F e ++ Rst))) := by
    rw [← cby,← oneEq]; refine L.trans ?_
    simp only [hS,hF,hRst,he,hby]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have ndBy : [legName (M.name ay),hostIn ay,hostName (M.name ay)].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨hostSep.2.1,hostSep.2.2⟩,hostSep.1⟩
  obtain ⟨vh₂,wfh₂,nh₂,keeph₂,namesh₂,wu₂,progh₂⟩ := T.insertHostCopy_spec m₀ wf₀ (T.L.corner (M.shore e))
    (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂ _ hn₀
    (by rw [macroWord_extendEmpty m W.wf]; exact hostIn' ay byB) ndBy u₂m
  set X₁ := copyNode T.L [root d] :: M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
    (S d ++ S e ++ S ay ++ F d ++ F e ++ Rst) ++
    [cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)),
      copyNode T.L [hostIn ay,u₂]] with hX₁
  have hnh₂ : m₂.2.2.Perm ([copyNode T.L (legs (M.vertex e))] ++ X₁) := by
    refine nh₂.trans ?_
    rw [hX₁,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  obtain ⟨v₁',wf₁',n₁⟩ := T.permCopy_spec m₂ wfh₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    (rotateAt_perm _ _).symm X₁ hnh₂
  have v₁ : macroDenote T.alphabet m₂ = macroDenote T.alphabet m₃ := v₁'
  have wf₂ : m₃.WellFormed := wf₁'
  have n₂ : m₃.2.2.Perm (X₁ ++ [copyNode T.L (root e :: root ay :: osy)]) := n₁.trans (by rw [hry'])
  have m₃eq : m₃ = T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) := rfl
  have w₃ : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₃ x = macroWord m x := fun x hx => by
    rw [m₃eq,T.permCopy_word,(keeph₂ x hx).2,macroWord_extendEmpty m W.wf]
  have names₃ : ∀ x ∈ m₃.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst ∨ x = u₂ := fun x h =>
    namesh₂ x (T.permCopy_names' _ _ _ x h)
  have names₃' : ∀ x ∈ m.2.1.map Prod.fst, x ∈ m₃.2.1.map Prod.fst := fun x h =>
    (T.permCopy_names m₂ _ _ x (keeph₂ x h).1).1
  have prog₃ : m₃.1 = m.1 ++ [.empty] := by
    show (T.permCopy m₂ _ _).1 = _
    rw [T.permCopy_prog,progh₂]; rfl
  have empty₃ : m₃.1.word m.1.length = [] := by rw [prog₃]; exact word_append_empty m.1
  have len₃ : m.1.length < m₃.1.length := by rw [prog₃]; simp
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
  set Y := copyNode T.L (root e :: root ay :: osy) :: copyNode T.L [root d] ::
    M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)) ::
      (S d ++ S e ++ S ay ++ F e ++ (Rst ++ [copyNode T.L [hostIn ay,u₂]])) with hY
  have hn₃ : m₃.2.2.Perm ((cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) ::
      (fringe d).flatMap (FringeLeaf.nodes T)) ++ Y) := by
    rw [← cornerD]
    refine n₂.trans ?_
    rw [hY,List.perm_iff_count]; intro v
    simp only [hX₁,hF,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
      List.append_assoc]
    omega
  have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have new0 : ∀ j, j ≠ 4 → sweepName b 0 j ∉ m₃.2.1.map Prod.fst := fun j hj h => by
    rcases names₃ _ h with h | h
    · have := hb _ h; have := sweepName_ge b 0 j; omega
    · exact hj (sweepName_injective b h).2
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
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact new0 _ (by omega)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> rw [h] <;> exact new0 _ (by omega)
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
      have hv : copyNode T.L [root d] ∈ m₃.2.2 := hn₃.symm.subset (by rw [hY]; simp)
      exact wf₂.ports _ hv (root d,false) (by simp [copyNode])
    · rcases List.mem_append.mp hx with hx | hx
      · exact m₃.portList_mem wf₂ subS (linkLegs_mem_portList _ _ _ hL x hx)
      · exact m₃.portList_mem wf₂ subS ((linkNodes_portList _ (root d) (stem d)).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ hx)))
  have spec := T.passOpt_spec m₃ wf₂ sd σ (fringe d) (root d) (stem d) (hostIn d) (hostName (M.name d)) (hostIn e)
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length Y hn₃ (W.paths d dB) ndPath shapes
    (fun f hf => by
      rw [w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))]
      exact W.hostOutWord d dB f hf)
    (fun f hf => by
      rw [w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))]
      exact (leavesD f hf).2.2.2.2)
    (by rw [w₃ _ hdOut]; exact W.hostWord d dB)
    (by rw [w₃ _ hdIn]; exact hostIn' d dB) ℓOld aOld freshNew ndσ
    (by
      have c := W.chains d dB
      exact ⟨fun x hx => by rw [w₃ x (W.stemNames dB x (List.mem_append_left _ hx))]; exact c.1 x hx,fun l hl => by
        rw [w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))),
          w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))]
        exact c.2 l hl⟩)
    legsIn chainOut empty₃ len₃ mates
  obtain ⟨val,wf₄,n₄,keep₄,names₄,cw₄,win₄,len₄,word₄⟩ := spec
  refine ⟨v₀.trans (vh₂.trans (v₁.trans val)),wf₄,?_,fun x hx hI => ?_,fun x hx => ?_,cw₄,win₄,?_,
    by rw [word₄ _ len₃]; exact empty₃,lt_of_lt_of_le len₃ len₄,?_,?_,?_⟩
  · -- the nodes
    have hLa : linkNodes (T.strip sd) (root d) La = linkNodes (T.strip sd) (root d) (stem d) ++
        T.passStrip sd (fringe d) (linkEnd (root d) (stem d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) :=
      linkNodes_passLinks T sd (fringe d) (root d) (stem d) _ _ _
    rw [hLa]
    by_cases hfd : fringe d = []
    · refine ⟨Rst ++ [copyNode T.L [hostIn ay,u₂]],n₄.trans ?_⟩
      simp only [hvIn,hfd',hLa',passExtra,passStrip,hfd,↓reduceIte,List.nil_append,List.map_nil,shiftPath,
        List.flatMap_nil,List.append_nil,hY,hS,hF]
      simp only [hsd,say]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
        List.append_assoc]
      omega
    · refine ⟨Rst ++ [copyNode T.L [hostIn ay,u₂]] ++
        [bundleNode m.1.length (m₃.crossAt (pathCrossings (fringe d))) (sweepName b 0 2)
        (pathCrossings (fringe d)),unbundleNode m.1.length (m₃.crossAt (pathCrossings (fringe d))) (sweepName b 0 1) σ
        (pathCrossings (fringe d))],n₄.trans ?_⟩
      simp only [hvIn,hfd',hLa',passExtra,passStrip,hfd,↓reduceIte,hY,hS,hF]
      simp only [hsd,say]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
        List.append_assoc]
      omega
  · have k := keep₄ x (names₃' x hx) hI
    exact ⟨k.1,k.2.trans (w₃ x hx)⟩
  · rcases names₄ x hx with h | h
    · rcases names₃ x h with h | h
      · exact Or.inl (hb x h)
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
    have regionIn : ∀ x ∈ portList (cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d)
        (hostName (M.name d)) :: (fringe d).flatMap (FringeLeaf.nodes T)), x ∈ m₃.2.1.map Prod.fst := fun x hx =>
      m₃.portList_mem wf₂ ((List.sublist_append_left _ _).subperm.trans hn₃.symm.subperm) hx
    have ribIn : ∀ x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons, x ∈ m₃.2.1.map Prod.fst := by
      intro x hx
      refine regionIn x ?_
      rw [portList_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [cornerNode]
      · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
        refine List.mem_append_right _ ?_
        obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
        exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
    have internalIn : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ m₃.2.1.map Prod.fst := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ribIn _ List.mem_cons_self
      · exact ribIn x (List.mem_cons_of_mem _ ((pathInternal_sublist _).subset h))
    have oldsIn : ∀ x ∈ (fringe d).flatMap leafOld, x ∈ m₃.2.1.map Prod.fst := fun x hx => by
      obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx
      exact ribIn x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx'⟩))
    have ℓIn : linkEnd (root d) (stem d) ∈ m₃.2.1.map Prod.fst := regionIn _ (by simp [portList,cornerNode])
    have ndI : (hostName (M.name d) :: pathInternal (fringe d)).Nodup :=
      ndPath.sublist ((pathInternal_sublist _).cons_cons _)
    have ndFresh : (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
        (hostName (M.name d) :: pathInternal (fringe d)))).Nodup := by
      have e1 : ((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
          (hostName (M.name d) :: pathInternal (fringe d))) = (((fringe d).flatMap leafOld).map σ ++
          [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]) ++ (hostName (M.name d) :: pathInternal (fringe d)) := by
        simp
      rw [e1]
      refine List.nodup_append.mpr ⟨ndσ,ndI,fun a ha c hc h => ?_⟩
      subst h
      exact freshNew a ha (internalIn a hc)
    obtain ⟨wInt,wσ,-,-⟩ := T.passStep_words m₃ wf₂ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length ndFresh freshNew
      internalIn ℓIn oldsIn
    rw [← hp] at wInt wσ
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
    obtain ⟨mem₀,fl₀,ch₀,oi₀,ba₀⟩ := leavesD g₀ hg₀
    have sh₀ : T.LeafShape (macroWord m₃) g₀ := shapes g₀ hg₀
    have legs : ∀ x ∈ linkLegs g₀.leg g₀.links, macroWord m₄ x = macroWord m₃ x := fun x hx =>
      wInt x (List.mem_cons_of_mem _ (legs_internal (fringe d) g₀ hg₀ x hx))
    have olds : ∀ x ∈ leafOld g₀, macroWord m₄ (σ x) = macroWord m₃ x := fun x hx =>
      wσ x (List.mem_flatMap.mpr ⟨g₀,hg₀,hx⟩)
    refine ⟨?_,?_,?_⟩
    · have mem := shift_hostOut σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
      rw [wInt _ mem]
      rcases shift_hostOut' σ (hostName (M.name d)) (fringe d) (hostIn d) g hg with h | ⟨g₁,hg₁,h⟩
      · rw [h,w₃ _ hdOut]; exact W.hostWord d dB
      · rw [h,w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨g₁,hg₁,by simp [leafRibbons]⟩))]
        exact W.hostOutWord d dB g₁ hg₁
    · rw [eg]; exact LeafShape.rename T sh₀ σ g.hostIn g.hostOut legs olds
    · rw [eg]
      show PathChain T.letterPath 1 (macroWord m₄ (σ g₀.input))
      rw [olds _ List.mem_cons_self,w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨g₀,hg₀,by simp [leafRibbons]⟩))]
      exact ba₀
  · -- the identity ribbon
    have uIn₂ : u₂ ∈ m₂.2.1.map Prod.fst := wfh₂.ports _ (nh₂.symm.subset (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self))) (u₂,false) (by simp [copyNode])
    have a := T.permCopy_names m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) u₂ uIn₂
    have notP : u₂ ∉ hostName (M.name d) :: pathInternal (fringe d) := fun h => by
      rcases List.mem_cons.mp h with h | h
      · have := hb _ hdOut; omega
      · have := hb u₂ (W.fringe_names dB u₂ ((pathInternal_sublist _).subset h)); omega
    have k := keep₄ u₂ a.1 notP
    exact ⟨k.1,by rw [k.2,a.2,wu₂]⟩
  · -- the host ribbon read by the corner of `e`
    have eIn : hostIn e ∈ m.2.1.map Prod.fst :=
      W.wf.ports _ (W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem eB))))))
        (hostIn e,false) (by simp [cornerNode])
    by_cases hfd : fringe d = []
    · have hp : m₄ = m₃ := by simp only [m₄,passOpt,hfd,↓reduceIte]
      rw [hp,w₃ _ eIn]; exact hostIn' e eB
    · have perm := leafRibbons_perm (fringe d) (hostName (M.name d)) hfd
      rw [pathFinish_of_hostPath (fringe d) _ (hostIn e) (W.paths d dB)] at perm
      have nd' : (hostName (M.name d) :: hostIn e :: (pathInternal (fringe d) ++ (fringe d).flatMap leafOld)).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndPath).1 (perm.symm.subset h),
          perm.nodup_iff.mp (List.nodup_cons.mp ndPath).2⟩
      have nI : hostIn e ∉ hostName (M.name d) :: pathInternal (fringe d) := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact (List.nodup_cons.mp nd').1 (by rw [← h]; exact List.mem_cons_self)
        · exact (List.nodup_cons.mp (List.nodup_cons.mp nd').2).1 (List.mem_append_left _ h)
      rw [(keep₄ _ (names₃' _ eIn) nI).2,w₃ _ eIn]; exact hostIn' e eB
  · -- the typing of the route
    intro R P
    have st₂ := T.typedStep_insertHostCopy R P m₀ wf₀ (M.shore e) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) u₂ (List.singleton_sublist.mpr (hn₀.symm.subset List.mem_cons_self)).subperm u₂m
    have st₄ := T.typedStep_permCopy_any R P m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    have hdIn₃ : hostName (M.name d) ∈ m₃.2.1.map Prod.fst := names₃' _ hdOut
    have intIn : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ m₃.2.1.map Prod.fst := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hdIn₃
      · exact names₃' _ (W.fringe_names dB x ((pathInternal_sublist _).subset h))
    have ndI : (hostName (M.name d) :: pathInternal (fringe d)).Nodup :=
      ndPath.sublist ((pathInternal_sublist _).cons_cons _)
    have ndFresh : (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
        (hostName (M.name d) :: pathInternal (fringe d)))).Nodup := by
      have e1 : ((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
          (hostName (M.name d) :: pathInternal (fringe d))) = (((fringe d).flatMap leafOld).map σ ++
          [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]) ++ (hostName (M.name d) :: pathInternal (fringe d)) := by
        simp
      rw [e1]
      exact List.nodup_append.mpr ⟨ndσ,ndI,fun a ha c hc h => by subst h; exact freshNew a ha (intIn a hc)⟩
    have st₅ := T.typedStep_passOpt R P m₃ wf₂ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length Y hn₃ (W.paths d dB)
      ndPath (fun f hf => (leavesD f hf).1) ℓOld aOld freshNew ndFresh empty₃ len₃
    exact (typedStep_extendWords T R m W.wf _).trans T (st₂.trans T (st₄.trans T st₅))

/-- **The merge of the `Y` pairs of the stem of the leaf keeps the nodes of the hub, the corners and the leaves of the
interval** (Lemma 14.9): none of their ports is a `Y` ribbon of the stem of `d` or the second wire of the pass strip. -/
theorem tag2_leafFix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let osy := tag1OthersY M legs root d
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    ∀ v ∈ copyNode T.L (root e :: root ay :: osy) ::
        (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
              ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)))),
      renameNode (mergeRename (chainPairs La)) v = v := by
  intro e ay sd osy σ La fd vIn
  obtain ⟨-,inB,vby,vde,fe,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  have dB := mem3 d (by simp)
  have eB := mem3 e (by simp)
  have byB := mem3 ay (by simp)
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  obtain ⟨-,-,ysOut,-,-,-,-,-⟩ := blackLeaf_separation T m hostIn legs physical old root stem fringe W d bl ay
    byB vby hub osy py₂
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ osy ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name ay)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have ysD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d (by simp)
  -- the criterion
  have ysLt : ∀ y ∈ chainYs (stem d), y < b := fun y hy => hb y (W.stemNames dB y (List.mem_append_right _ hy))
  have okOld : ∀ x, x < b → x ∉ chainYs (stem d) → x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 :=
    fun x hx hy => ⟨hy,fun h => by have := sweepName_ge b 0 2; omega⟩
  have okFresh : ∀ j, j ≠ 2 → sweepName b 0 j ∉ chainYs (stem d) ∧ sweepName b 0 j ≠ sweepName b 0 2 :=
    fun j hj => ⟨fun h => by have := ysLt _ h; have := sweepName_ge b 0 j; omega,
      fun h => hj (sweepName_injective b h).2⟩
  have okMaster : ∀ x ∈ master, x < b → x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 :=
    fun x hx hl => okOld x hl fun hy => ysD x hy hx
  -- the names of the region
  have hostNameIn : ∀ j ∈ M.blackDarts, hostName (M.name j) ∈ m.2.1.map Prod.fst := fun j hj =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hj))))))
      (hostName (M.name j),false) (by simp [cornerNode])
  have okLegD : ∀ x ∈ linkLegs (root d) (stem d), x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx =>
    okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
      (hb x (W.stemNames dB x (List.mem_append_left _ hx)))
  have okLegE : ∀ x ∈ linkLegs (root e) (stem e), x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx =>
    okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
      (hb x (W.stemNames eB x (List.mem_append_left _ hx)))
  have okLegY : ∀ x ∈ linkLegs (root ay) (stem ay), x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx =>
    okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
      (hb x (W.stemNames byB x (List.mem_append_left _ hx)))
  have okOsy : ∀ x ∈ osy, x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx =>
    okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
      (hb x (W.copy_leg_names vy x (py₂.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))))
  have okHostD : ∀ x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut,
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx => by
    refine okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true]) ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb _ (hostNameIn d dB)
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact hb _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))
  have okHostE : ∀ x ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut,
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx => by
    refine okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true]) ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb _ (hostNameIn e eB)
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact hb _ (W.fringe_names eB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))
  have okHostY : hostName (M.name ay) ∉ chainYs (stem d) ∧ hostName (M.name ay) ≠ sweepName b 0 2 :=
    okMaster _ (by simp only [hmaster,List.mem_append,List.mem_cons_self,true_or,or_true]) (hb _ (hostNameIn ay byB))
  have okFLegD : ∀ x ∈ (fringe d).flatMap fun f => linkLegs f.leg f.links,
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx => by
    refine okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true]) ?_
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    exact hb _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,hx]⟩))
  have okFLegE : ∀ x ∈ (fringe e).flatMap fun f => linkLegs f.leg f.links,
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun x hx => by
    refine okMaster x (by simp only [hmaster,List.mem_append,hx,true_or,or_true]) ?_
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    exact hb _ (W.fringe_names eB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,hx]⟩))
  have okYsE : ∀ j ∈ M.blackDarts, M.vertex j = M.vertex e → ∀ x ∈ chainYs (stem j),
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun j hj vj x hx =>
    okOld x (hb x (W.stemNames hj x (List.mem_append_right _ hx)))
      (W.stemsApart j hj d dB (by rw [vj]; exact Ne.symm vde) x hx)
  have okOldE : ∀ f ∈ fringe e, ∀ x ∈ leafOld f, x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 := fun f hf x hx =>
    okOld x (hb x (W.fringe_names eB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx⟩)))
      fun hy => W.stemOld d dB e eB f hf x hy hx
  -- the host ribbons read by the corners of the face
  have inE : hostIn e ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe d) _ _ (W.paths d dB)
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have inD : hostIn d ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe e) _ _ (W.paths e eB)
    rw [fe] at this
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  -- the merged ribbons
  have sndSub : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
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
  have fix : ∀ v : MacroVertex, (∀ p ∈ v.2, p.1 ∉ chainYs (stem d) ∧ p.1 ≠ sweepName b 0 2) →
      renameNode (mergeRename (chainPairs La)) v = v := fun v h =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs => by
      rcases sndSub p.1 hs with h' | h'
      · exact (h p hp).1 h'
      · exact (h p hp).2 h'
  -- the nodes
  intro v hv
  refine fix v fun p hp => ?_
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl | ((hv | hv) | rfl | rfl | rfl | hv | hv)
  · -- the COPY node of the hub
    simp only [copyNode,List.mem_map] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    rcases List.mem_cons.mp hx with rfl | hx
    · exact okLegE _ (head_mem_linkLegs _ _)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact okLegY _ (head_mem_linkLegs _ _)
      · exact okOsy x hx
  · -- the stem of `e`
    have hx : p.1 ∈ portList (linkNodes (T.strip (M.shore e)) (root e) (stem e)) :=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
    rcases List.mem_append.mp ((linkNodes_portList _ _ _).subset hx) with h | h
    · exact okLegE _ (List.dropLast_subset _ h)
    · rcases List.mem_append.mp h with h | h
      · exact okLegE _ (List.tail_subset _ h)
      · exact okYsE e eB rfl _ h
  · -- the stem of `ay`
    have hx : p.1 ∈ portList (linkNodes (T.strip (M.shore e)) (root ay) (stem ay)) :=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
    rcases List.mem_append.mp ((linkNodes_portList _ _ _).subset hx) with h | h
    · exact okLegY _ (List.dropLast_subset _ h)
    · rcases List.mem_append.mp h with h | h
      · exact okLegY _ (List.tail_subset _ h)
      · exact okYsE ay byB vby _ h
  · -- the corner of `e`
    simp only [LiveMap.cornerOf,cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [← W.ends e eB]; exact okLegE _ (linkEnd_mem _ _)
    · exact okHostD _ inE
    · exact okHostE _ List.mem_cons_self
  · -- the corner of `ay`
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [← W.ends ay byB]; exact okLegY _ (linkEnd_mem _ _)
    · exact okFresh _ (by omega)
    · exact okHostY
  · -- the corner of `d`
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show linkEnd (root d) (passLinks (fringe d) (stem d) _ _ _) ∉ _ ∧
        linkEnd (root d) (passLinks (fringe d) (stem d) _ _ _) ≠ _
      unfold passLinks
      split_ifs
      · exact okLegD _ (linkEnd_mem _ _)
      · rw [linkEnd_append_single]; exact okFresh 0 (by omega)
    · show passIn (fringe d) (hostIn d) (hostName (M.name d)) ∉ _ ∧
        passIn (fringe d) (hostIn d) (hostName (M.name d)) ≠ _
      unfold passIn
      split_ifs
      · exact okHostE _ inD
      · exact okHostD _ List.mem_cons_self
    · exact okHostD _ inE
  · -- the fringe leaves of `e`
    obtain ⟨f,hf,hv⟩ := List.mem_flatMap.mp hv
    have hx := leaf_ports T f v hv p hp
    have pathIn : f.hostIn ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut := by
      rcases hostPath_hostIn_out (fringe e) _ _ (W.paths e eB) f hf with h | ⟨g',hg',h⟩
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hg')
    simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
    rcases hx with h | h | h | h | h
    · rw [h]; exact okHostE _ pathIn
    · rw [h]; exact okHostE _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    · rw [h]; exact okOldE f hf _ List.mem_cons_self
    · exact okFLegE _ (List.mem_flatMap.mpr ⟨f,hf,h⟩)
    · exact okOldE f hf _ (List.mem_cons_of_mem _ h)
  · -- the moved leaves of `d`
    obtain ⟨g,hg,hv⟩ := List.mem_flatMap.mp hv
    have hx := leaf_ports T g v hv p hp
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
    have outIn : ∀ g' ∈ fd, g'.hostOut ∉ chainYs (stem d) ∧ g'.hostOut ≠ sweepName b 0 2 := by
      intro g' hg'
      have h := shift_hostOut σ (hostName (M.name d)) (fringe d) (hostIn d) g' hg'
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact okHostD _ List.mem_cons_self
      · rcases pathInternal_mem (fringe d) h with h | h
        · exact okHostD _ (List.mem_cons_of_mem _ h)
        · exact okFLegD _ h
    have hd : fringe d ≠ [] := fun h => by simp [fd,h,shiftPath] at hg
    have pathFd : HostPath (hostIn d) fd (hostName (M.name d)) :=
      hostPath_shift _ _ (hostName (M.name d)) (hostIn e) _ (by simpa using hd)
        (hostPath_rename _ _ _ _ (W.paths d dB))
    simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
    rcases hx with h | h | h | h | h
    · rw [h]
      rcases hostPath_hostIn_out fd _ _ pathFd g hg with h' | ⟨g',hg',h'⟩
      · rw [h']; exact okHostE _ inD
      · rw [h']; exact outIn g' hg'
    · rw [h]; exact outIn g hg
    · rw [h,eg]
      exact okFresh _ (by omega)
    · rw [eg] at h
      simp only [renameLeaf,linkLegs_rename] at h
      exact okFLegD _ (List.mem_flatMap.mpr ⟨g₀,hg₀,h⟩)
    · rw [eg] at h
      simp only [renameLeaf,List.flatMap_map,List.mem_flatMap,List.mem_cons,List.mem_singleton,
        List.not_mem_nil,or_false] at h
      obtain ⟨l,-,h | h⟩ := h <;> rw [h] <;> exact okFresh _ (by omega)

/-- **The preparation of the leaf** (Lemma 14.9): after the pass, the chain on the stem of the one leg of the COPY node
of the leaf contracts and one strip on the empty word is inserted on the stem; the leaf with the corner of `d` is an
endpoint of degree two, and the nodes of the hub and of the interval are kept. -/
theorem tag2_leafStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let osy := tag1OthersY M legs root d
    let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let V := leafSide (root d) La b 1
    let m₅ := T.leafPrepare m₄ sd (root d) La b 1 m.1.length
    macroDenote T.alphabet m₄ = macroDenote T.alphabet m₅ ∧ m₅.WellFormed ∧
    (∃ Z, m₅.2.2.Perm (T.graftSideNodes sd V vIn (hostIn e) ++ (copyNode T.L (root e :: root ay :: osy) ::
        (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z)))))) ∧
    (∀ x ∈ m₄.2.1.map Prod.fst, x ∉ (linkLegs (root d) La).dropLast → x ∉ (chainPairs La).map Prod.snd →
      x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord m₄ x) ∧
    (∀ x ∈ m₅.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 2 ∧ x = sweepName b k' j) ∧
    T.GraftSideWords (macroWord m₅) sd V ∧
    m₅.1 = m₄.1 ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m₄ m₅ := by
  intro e ay sd osy m₂ m₃ σ m₄ La fd vIn V m₅
  obtain ⟨-,wf₄,⟨Z₄,n₄⟩,-,names₄,cw₄,-,-,emp₄,len₄,-,-,-⟩ :=
    T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,inB,vby,-,-,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  have dB := mem3 d (by simp)
  have byB := mem3 ay (by simp)
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  obtain ⟨-,ndM,ysOut,-,ysNd,-,-,-⟩ := blackLeaf_separation T m hostIn legs physical old root stem fringe W d bl ay
    byB vby hub osy py₂
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ osy ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name ay)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d (by simp)
  have ysNdD : (chainYs (stem d)).Nodup := ysNd d (by simp)
  have cntA : ∀ x, (linkLegs (root d) (stem d)).count x ≤ master.count x := fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have baseD := nodup_inside_outside ndM cntA ysNdD ysOutD
  have oldBelow : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x < b := fun x hx =>
    hb x (W.stemNames dB x hx)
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
      rcases hx with h | h | h <;> rw [h] <;> exact sweepName_ge b 0 _
  have big : ((linkLegs (root d) (stem d) ++ chainYs (stem d)) ++ (G ++ Bs)).Nodup :=
    List.nodup_append.mpr ⟨baseD,ndN,fun a ha c hc h => by
      subst h
      have := newN a hc
      have := oldBelow a ha
      omega⟩
  have nd : (linkLegs (root d) La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup := by
    show (linkLegs (root d) La ++ chainYs La).Nodup
    rw [legsLa,ysLa]
    exact nodup_of_count_le big fun x => by simp only [List.count_append]; omega
  have fresh₄ : ∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 1 ∧ x = sweepName b k' j := fun x hx =>
    (names₄ x hx).imp_right fun ⟨j,h⟩ => ⟨0,j,by omega,h⟩
  -- the nodes kept by the merge of the wires
  set E' := copyNode T.L (root e :: root ay :: osy) ::
    (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
      (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
          (sweepName b 0 4) (hostName (M.name ay)) ::
        cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
          ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)))) with hE'
  have fix : ∀ v ∈ E', renameNode (mergeRename (chainPairs La)) v = v :=
    T.tag2_leafFix M m hostIn legs physical old root stem fringe W d bl hub b hb hry
  have mapE : E'.map (renameNode (mergeRename (chainPairs La))) = E' :=
    (List.map_congr_left fix).trans (List.map_id E')
  have n₄' : m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++ (E' ++ Z₄)) := by
    refine n₄.trans ?_
    rw [hE']
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  obtain ⟨v₅,wf₅,n₅,keep₅,-,fresh₅,words₅,prog₅,ty₅⟩ :=
    T.leafPrepare_spec m₄ wf₄ sd (root d) La (E' ++ Z₄) b 1 m.1.length n₄' nd cw₄ fresh₄ emp₄ len₄
  rw [List.map_append,mapE] at n₅
  refine ⟨v₅,wf₅,⟨Z₄.map (renameNode (mergeRename (chainPairs La))) ++ [bundleNode m.1.length m.1.length V.y₂ [],
    unbundleNode m.1.length m.1.length V.y₁ (fun e => e) []],n₅.trans ?_⟩,keep₅,fresh₅,words₅,prog₅,ty₅⟩
  rw [hE',List.perm_iff_count]; intro v
  simp only [V,leafSide,graftSideNodes,List.count_append,List.count_cons,List.count_nil,List.cons_append,
    List.nil_append,List.append_assoc]
  omega

/-- **The preparation of the hub** (Lemma 14.9): after the pass and the preparation of the leaf, the strip on the empty
word and the two clearings at the hub, as at the endpoint `y` of the black bigon; the COPY node of the hub lists a new
leg, the leg of the bare corner and other new legs, and the corner of `e` carries one strip. -/
theorem tag2_yStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let se := M.shore e
    let osy := tag1OthersY M legs root d
    let m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let V := leafSide (root d) La b 1
    let m₅ := T.leafPrepare m₄ sd (root d) La b 1 m.1.length
    let m₇ := T.sideA m₅ se (root e) (root ay :: osy) (stem e) b 4 m.1.length
    let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
    let fy := sweepName b 5 (2 * osy.length + 1)
    let m₈ := T.sideBY m₇ se (linkEnd (root e) (stem e)) fy resty
      ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 m.1.length
    let othy := ((clearChain b 6 resty.reverse 2).map (·.2.1)).reverse
    macroDenote T.alphabet m₅ = macroDenote T.alphabet m₈ ∧ m₈.WellFormed ∧
    (∃ Z, m₈.2.2.Perm ([copyNode T.L (sweepName b 6 1 :: linkEnd (root ay) (stem ay) :: othy),
      stripNode (T.strip se) (linkEnd (root e) (stem e)) (sweepName b 6 0) (sweepName b 6 2) (sweepName b 6 1)] ++
      (T.graftSideNodes sd V vIn (hostIn e) ++
        (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
            (sweepName b 0 4) (hostName (M.name ay)) ::
          ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z))))) ∧
    (∀ x ∈ m₅.2.1.map Prod.fst, x ∉ linkLegs (root e) (stem e) ++ fy :: linkLegs (root ay) (stem ay) →
      x ∈ m₈.2.1.map Prod.fst ∧ macroWord m₈ x = macroWord m₅ x) ∧
    (∀ x ∈ m₈.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 7 ∧ x = sweepName b k' j) ∧
    (∀ x ∈ sweepName b 6 1 :: linkEnd (root ay) (stem ay) :: linkEnd (root e) (stem e) :: othy,
      macroWord m₈ x = [(T.L.strand se,false)]) ∧
    macroWord m₈ (sweepName b 6 2) = macroWord m₈ (sweepName b 6 0) ∧
    (∀ a ∈ macroWord m₈ (sweepName b 6 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m₈ (sweepName b 6 0)) ∧
    (∀ x ∈ othy, ∃ j, 2 < j ∧ x = sweepName b 6 j) ∧ othy.Nodup ∧
    m₈.1.word m.1.length = [] ∧ m.1.length < m₈.1.length ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m₅ m₈ := by
  intro e ay sd se osy m₂ m₃ σ m₄ La fd vIn V m₅ m₇ resty fy m₈ othy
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
  obtain ⟨v₈,wf₈,⟨J₈,n₈⟩,keep₈,fresh₈,words₈,wy₈,old₈,based₈,othJ,othNd,emp₈,len₈,ty₈⟩ :=
    T.sidesY_spec m₅ wf₅ se (root e) (root ay) osy (stem e) (stem ay) _ b 4 m.1.length hn₅ ndL₁ ndL₂ cwA cwB wO
      fresh₅' emp₅ len₅ mates
  refine ⟨v₈,wf₈,⟨Z₅ ++ J₈,n₈.trans ?_⟩,fun x hx hR => keep₈ x hx fun h => hR ?_,fresh₈,words₈,wy₈,old₈,
    based₈,othJ,othNd,emp₈,len₈,ty₈⟩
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
