module

public import SymPlGH.Even.Direct.Leaf.LeafDigonLayout
public import SymPlGH.Even.Direct.Leaf.LeafDigonSweepSpec
public import SymPlGH.Even.Direct.Leaf.LeafPetalPrepare
public import SymPlGH.Even.Direct.PhysPart

/-!
# The preparation of a black leaf petal whose hub has degree two

See Lemmas 14.9 and 14.11. On a written state at a black leaf petal whose hub has
degree two, the writer of the digon (`tag2WriteT`) first passes the corner of `d` over the fringe leaves of `d`
(`digon_passStage`), then prepares both endpoints as endpoints of degree two (`leafPrepare`: the chain of each stem
contracts at its one-leg COPY node and one strip on the empty word is inserted). The prepared drawing (`tag2PrepareT`)
holds a state of the sweep of the digon at the step `8` (`digonPrepare_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The drawing before the sweep of the digon** (Lemma 14.9): the empty word, the pass of the corner of `d` over its
fringe leaves, and the preparation of the endpoint of `d` (step `1`) and of the endpoint of `e` (step `4`). -/
def tag2PrepareT (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  T.leafPrepare (T.leafPrepare (T.passOpt (m.extendWords [.empty]) (M.shore d)
    (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn (M.face d))
    (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length) (M.shore d) (root d)
    (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1 m.1.length)
    (M.shore (M.face d)) (root (M.face d)) (stem (M.face d)) b 4 m.1.length

/-- **The pass of the corner of `d` at a black leaf petal whose hub has degree two** (Lemma 14.9): after the empty word
and the pass of the corner of `d` over the fringe leaves of `d`, the drawing has the value of the state and is well
formed; its nodes are the COPY node of `d` on its one leg with the stem of `d` and the pass strip, the COPY node of `e`
on its one leg with the stem of `e`, the corner of `e` and the passed corner of `d`, the fringe leaves of `e` and the
moved leaves of `d`, and others, whose physical nodes are those of the nodes outside the region of the petal
(`blackDigonRest`); the old ribbons outside the passed path keep their words, the new names are of the step `0`, and
the moved leaves keep their shape. -/
theorem digon_passStage_rest (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let e := M.face d
    let sd := M.shore d
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt (m.extendWords [.empty]) sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    macroDenote T.alphabet m = macroDenote T.alphabet m₄ ∧ m₄.WellFormed ∧
    (∃ Z, m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++
      (copyNode T.L [root e] :: (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++
        (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
          ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z))))) ∧
      T.physOf Z = T.physOf (blackDigonRest T M hostIn legs old root stem fringe d)) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∈ m₄.2.1.map Prod.fst ∧ macroWord m₄ x = macroWord m x) ∧
    (∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ j, x = sweepName b 0 j) ∧
    ChainWords (macroWord m₄) T.oldLetters T.letterPath (T.L.strand sd) (root d) La ∧
    macroWord m₄ vIn = [(T.L.host,false)] ∧
    (∀ g ∈ fd, macroWord m₄ g.hostOut = [(T.L.host,false)] ∧ T.LeafShape (macroWord m₄) g ∧
      PathChain T.letterPath 1 (macroWord m₄ g.input)) ∧
    m₄.1.word m.1.length = [] ∧ m.1.length < m₄.1.length ∧
    macroWord m₄ (hostIn e) = [(T.L.host,false)] ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m₄ := by
  intro e sd σ m₄ La fd vIn
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  have col := W.coloured
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d bl rr
  obtain ⟨-,-,-,-,ndOld,-⟩ := blackDigon_separation T m hostIn legs physical old root stem fringe W d bl rr
  obtain ⟨ndPath,ℓOld,aOld,chainOut⟩ := digon_pass_sep T m hostIn legs physical old root stem fringe W d bl rr
  have L := blackDigon_layout T m hostIn legs physical old root stem fringe W d bl rr
  dsimp only at L
  have dB := inB d List.mem_cons_self
  have eB := inB e (List.mem_cons_of_mem _ List.mem_cons_self)
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the empty word
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m W.wf _).symm
  have w₀ : ∀ x, macroWord m₀ x = macroWord m x := fun x => macroWord_extendEmpty m W.wf x
  have names₀ : m₀.2.1 = m.2.1 := rfl
  have prog₀ : m₀.1 = m.1 ++ [.empty] := rfl
  have empty₀ : m₀.1.word m.1.length = [] := by rw [prog₀]; exact word_append_empty m.1
  have len₀ : m.1.length < m₀.1.length := by rw [prog₀]; simp
  set Rst := blackDigonRest T M hostIn legs old root stem fringe d with hRst
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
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
  set Y := copyNode T.L [root d] :: copyNode T.L [root e] :: M.cornerOf T.L hostIn e ::
      (S d ++ S e ++ F e ++ Rst) with hY
  have hn₀ : m₀.2.2.Perm ((cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) ::
      (fringe d).flatMap (FringeLeaf.nodes T)) ++ Y) := by
    rw [← cornerD]
    refine L.trans ?_
    rw [hY,List.perm_iff_count]; intro v
    simp only [hS,hF,hRst,he,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
      List.append_assoc]
    omega
  have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have new0 : ∀ j, sweepName b 0 j ∉ m₀.2.1.map Prod.fst := fun j h => by
    have := hb _ h; have := sweepName_ge b 0 j; omega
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
      x ∉ m₀.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact new0 _
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> rw [h] <;> exact new0 _
  have leavesD := fun f hf => W.leaves d dB f hf
  have shapes : ∀ f ∈ fringe d, T.LeafShape (macroWord m₀) f := fun f hf => by
    obtain ⟨mem,fl,ch,oi,-⟩ := leavesD f hf
    exact LeafShape.congr T ⟨mem,fl,ch,oi⟩ fun x _ => w₀ x
  have subS : (S d).Subperm m₀.2.2 := by
    refine List.subperm_ext_iff.mpr fun v _ => ?_
    rw [hn₀.count_eq,hY]
    simp only [List.count_append,List.count_cons,List.cons_append]
    omega
  have legsIn : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∈ m₀.2.1.map Prod.fst := fun x hx =>
    W.stemNames dB x hx
  have spec := T.passOpt_spec m₀ wf₀ sd σ (fringe d) (root d) (stem d) (hostIn d) (hostName (M.name d)) (hostIn e)
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length Y hn₀ (W.paths d dB) ndPath shapes
    (fun f hf => by rw [w₀]; exact W.hostOutWord d dB f hf)
    (fun f hf => by rw [w₀]; exact (leavesD f hf).2.2.2.2)
    (by rw [w₀]; exact W.hostWord d dB)
    (by rw [w₀]; exact hostIn' d dB) ℓOld aOld freshNew ndσ
    (by
      have c := W.chains d dB
      exact ⟨fun x hx => by rw [w₀]; exact c.1 x hx,fun l hl => by rw [w₀,w₀]; exact c.2 l hl⟩)
    legsIn chainOut empty₀ len₀ mates
  obtain ⟨val,wf₄,n₄,keep₄,names₄,cw₄,win₄,len₄,word₄⟩ := spec
  refine ⟨v₀.trans val,wf₄,?_,fun x hx hI => ?_,fun x hx => ?_,cw₄,win₄,?_,
    by rw [word₄ _ len₀]; exact empty₀,lt_of_lt_of_le len₀ len₄,?_,?_⟩
  · -- the nodes
    have hLa : linkNodes (T.strip sd) (root d) La = linkNodes (T.strip sd) (root d) (stem d) ++
        T.passStrip sd (fringe d) (linkEnd (root d) (stem d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) :=
      linkNodes_passLinks T sd (fringe d) (root d) (stem d) _ _ _
    rw [hLa]
    by_cases hfd : fringe d = []
    · refine ⟨Rst,n₄.trans ?_,rfl⟩
      simp only [hvIn,hfd',hLa',passExtra,passStrip,passLinks,passIn,hfd,↓reduceIte,List.nil_append,List.map_nil,
        shiftPath,List.flatMap_nil,List.append_nil,hY,hS,hF,he,hsd]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
        List.append_assoc]
      omega
    · refine ⟨Rst ++
        [bundleNode m.1.length (m₀.crossAt (pathCrossings (fringe d))) (sweepName b 0 2)
        (pathCrossings (fringe d)),unbundleNode m.1.length (m₀.crossAt (pathCrossings (fringe d))) (sweepName b 0 1) σ
        (pathCrossings (fringe d))],n₄.trans ?_,?_⟩
      · simp only [hvIn,hfd',hLa',passExtra,passStrip,hfd,↓reduceIte,hY,hS,hF,he,hsd]
        rw [List.perm_iff_count]; intro v
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
          List.append_assoc]
        omega
      · rw [T.physOf_append,T.physOf_cons_junction _ _ (T.physNode_bundle _ _ _ _),
          T.physOf_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.physOf_nil,List.append_nil]
  · have k := keep₄ x hx hI
    exact ⟨k.1,k.2.trans (w₀ x)⟩
  · rcases names₄ x hx with h | h
    · exact Or.inl (hb x h)
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨_,rfl⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h <;> exact Or.inr ⟨_,h⟩
  · -- the moved leaves
    intro g hg
    by_cases hfd : fringe d = []
    · simp [fd,hfd,shiftPath] at hg
    have hp : m₄ = T.passStep m₀ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
        (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length := by
      simp only [m₄,passOpt,hfd,↓reduceIte]; rfl
    have internalIn : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ m₀.2.1.map Prod.fst := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hdOut
      · exact W.fringe_names dB x ((pathInternal_sublist _).subset h)
    have oldsIn : ∀ x ∈ (fringe d).flatMap leafOld, x ∈ m₀.2.1.map Prod.fst := fun x hx => by
      obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx
      exact W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx'⟩)
    have ℓIn : linkEnd (root d) (stem d) ∈ m₀.2.1.map Prod.fst :=
      W.stemNames dB _ (List.mem_append_left _ (linkEnd_mem _ _))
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
    obtain ⟨wInt,wσ,-,-⟩ := T.passStep_words m₀ wf₀ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length ndFresh freshNew
      internalIn ℓIn oldsIn
    rw [← hp] at wInt wσ
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
    obtain ⟨mem₀,fl₀,ch₀,oi₀,ba₀⟩ := leavesD g₀ hg₀
    have sh₀ : T.LeafShape (macroWord m₀) g₀ := shapes g₀ hg₀
    have legs' : ∀ x ∈ linkLegs g₀.leg g₀.links, macroWord m₄ x = macroWord m₀ x := fun x hx =>
      wInt x (List.mem_cons_of_mem _ (legs_internal (fringe d) g₀ hg₀ x hx))
    have olds : ∀ x ∈ leafOld g₀, macroWord m₄ (σ x) = macroWord m₀ x := fun x hx =>
      wσ x (List.mem_flatMap.mpr ⟨g₀,hg₀,hx⟩)
    refine ⟨?_,?_,?_⟩
    · have mem := shift_hostOut σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
      rw [wInt _ mem]
      rcases shift_hostOut' σ (hostName (M.name d)) (fringe d) (hostIn d) g hg with h | ⟨g₁,hg₁,h⟩
      · rw [h,w₀]; exact W.hostWord d dB
      · rw [h,w₀]; exact W.hostOutWord d dB g₁ hg₁
    · rw [eg]; exact LeafShape.rename T sh₀ σ g.hostIn g.hostOut legs' olds
    · rw [eg]
      show PathChain T.letterPath 1 (macroWord m₄ (σ g₀.input))
      rw [olds _ List.mem_cons_self,w₀]
      exact ba₀
  · -- the host ribbon read by the corner of `e`
    have eIn : hostIn e ∈ m.2.1.map Prod.fst :=
      W.wf.ports _ (W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem eB))))))
        (hostIn e,false) (by simp [cornerNode])
    by_cases hfd : fringe d = []
    · have hp : m₄ = m₀ := by simp only [m₄,passOpt,hfd,↓reduceIte]; rfl
      rw [hp,w₀]; exact hostIn' e eB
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
      rw [(keep₄ _ eIn nI).2,w₀]; exact hostIn' e eB
  · -- the typing of the route
    intro R P
    have intIn : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ m₀.2.1.map Prod.fst := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hdOut
      · exact W.fringe_names dB x ((pathInternal_sublist _).subset h)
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
    have st₅ := T.typedStep_passOpt R P m₀ wf₀ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length Y hn₀ (W.paths d dB)
      ndPath (fun f hf => (leavesD f hf).1) ℓOld aOld freshNew ndFresh empty₀ len₀
    exact (typedStep_extendWords T R m W.wf _).trans T st₅


/-- The classification of the ribbons of the region of a black leaf petal whose hub has degree two: every port of the
corner of `e`, the passed corner of `d`, the fringe leaves of `e` and the moved leaves of `d` is a leg or host ribbon of
the master list, an old ribbon of a fringe leaf of `e`, or a name of the step `0` other than `sweepName b 0 1` and
`sweepName b 0 2`. -/
theorem digon_regionPorts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ) :
    let e := M.face d
    let sd := M.shore d
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    ∀ v ∈ M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
          ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)),
      ∀ p ∈ v.2, p.1 ∈ master ∨ p.1 ∈ (fringe e).flatMap leafOld ∨
        ∃ j, j ≠ 1 ∧ j ≠ 2 ∧ p.1 = sweepName b 0 j := by
  intro e sd σ La fd vIn master v hv p hp
  obtain ⟨-,inB,-,fe,-,-,-,-,-,-,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d bl rr
  have dB := inB d List.mem_cons_self
  have eB := inB e (List.mem_cons_of_mem _ List.mem_cons_self)
  have inMaster : ∀ x, (x ∈ linkLegs (root d) (stem d) ∨ x ∈ linkLegs (root e) (stem e) ∨
      x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
      x ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut ∨
      x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links) ∨
      x ∈ (fringe e).flatMap (fun f => linkLegs f.leg f.links)) → x ∈ master := by
    intro x hx
    simp only [master,List.mem_append]
    tauto
  have inE : hostIn e ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe d) _ _ (W.paths d dB)
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have inD : hostIn d ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe e) _ _ (W.paths e eB)
    rw [fe] at this
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl | rfl | hv | hv
  · simp only [LiveMap.cornerOf,cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [← W.ends e eB]; exact Or.inl (inMaster _ (Or.inr (Or.inl (linkEnd_mem _ _))))
    · exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inl inE))))
    · exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inl List.mem_cons_self)))))
  · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have hℓ : linkEnd (root d) La ∈ linkLegs (root d) (stem d) ∨ linkEnd (root d) La = sweepName b 0 0 := by
        show linkEnd (root d) (passLinks (fringe d) (stem d) _ _ _) ∈ _ ∨
          linkEnd (root d) (passLinks (fringe d) (stem d) _ _ _) = _
        unfold passLinks
        split_ifs
        · exact Or.inl (linkEnd_mem _ _)
        · rw [linkEnd_append_single]; exact Or.inr rfl
      rcases hℓ with h | h
      · exact Or.inl (inMaster _ (Or.inl h))
      · exact Or.inr (Or.inr ⟨0,by omega,by omega,h⟩)
    · have hv' : vIn ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut ∨
          vIn ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
        show passIn (fringe d) (hostIn d) (hostName (M.name d)) ∈ _ ∨
          passIn (fringe d) (hostIn d) (hostName (M.name d)) ∈ _
        unfold passIn
        split_ifs
        · exact Or.inl inD
        · exact Or.inr List.mem_cons_self
      rcases hv' with h | h
      · exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inl inE))))
  · obtain ⟨f,hf,hv⟩ := List.mem_flatMap.mp hv
    have hx := leaf_ports T f v hv p hp
    have pathIn : f.hostIn ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut := by
      rcases hostPath_hostIn_out (fringe e) _ _ (W.paths e eB) f hf with h | ⟨g',hg',h⟩
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hg')
    simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
    rcases hx with h | h | h | h | h
    · rw [h]; exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inl pathIn)))))
    · rw [h]; exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inl
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))))))
    · rw [h]; exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩))
    · exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨f,hf,h⟩)))))))
    · exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ h⟩))
  · obtain ⟨g,hg,hv⟩ := List.mem_flatMap.mp hv
    have hx := leaf_ports T g v hv p hp
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ (hostName (M.name d)) (fringe d) (hostIn d) g hg
    have outIn : ∀ g' ∈ fd, g'.hostOut ∈ master := by
      intro g' hg'
      have h := shift_hostOut σ (hostName (M.name d)) (fringe d) (hostIn d) g' hg'
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact inMaster _ (Or.inr (Or.inr (Or.inl List.mem_cons_self)))
      · rcases pathInternal_mem (fringe d) h with h | h
        · exact inMaster _ (Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ h))))
        · exact inMaster _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hd : fringe d ≠ [] := fun h => by simp [fd,h,shiftPath] at hg
    have pathFd : HostPath (hostIn d) fd (hostName (M.name d)) :=
      hostPath_shift _ _ (hostName (M.name d)) (hostIn e) _ (by simpa using hd)
        (hostPath_rename _ _ _ _ (W.paths d dB))
    simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
    rcases hx with h | h | h | h | h
    · rw [h]
      rcases hostPath_hostIn_out fd _ _ pathFd g hg with h' | ⟨g',hg',h'⟩
      · rw [h']; exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inl inD)))))
      · rw [h']; exact Or.inl (outIn g' hg')
    · rw [h]; exact Or.inl (outIn g hg)
    · rw [h,eg]
      exact Or.inr (Or.inr ⟨_,by omega,by omega,rfl⟩)
    · rw [eg] at h
      simp only [renameLeaf,linkLegs_rename] at h
      exact Or.inl (inMaster _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨g₀,hg₀,h⟩)))))))
    · rw [eg] at h
      simp only [renameLeaf,List.flatMap_map,List.mem_flatMap,List.mem_cons,List.mem_singleton,
        List.not_mem_nil,or_false] at h
      obtain ⟨l,-,h | h⟩ := h <;> rw [h] <;> exact Or.inr (Or.inr ⟨_,by omega,by omega,rfl⟩)


/-- **The pass of the corner of `d` at a black leaf petal whose hub has degree two** (Lemma 14.9):
`digon_passStage_rest`
without the physical nodes of the others. -/
theorem digon_passStage (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let e := M.face d
    let sd := M.shore d
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt (m.extendWords [.empty]) sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ))
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    macroDenote T.alphabet m = macroDenote T.alphabet m₄ ∧ m₄.WellFormed ∧
    (∃ Z, m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++
      (copyNode T.L [root e] :: (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++
        (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
          ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z)))))) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∈ m₄.2.1.map Prod.fst ∧ macroWord m₄ x = macroWord m x) ∧
    (∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ j, x = sweepName b 0 j) ∧
    ChainWords (macroWord m₄) T.oldLetters T.letterPath (T.L.strand sd) (root d) La ∧
    macroWord m₄ vIn = [(T.L.host,false)] ∧
    (∀ g ∈ fd, macroWord m₄ g.hostOut = [(T.L.host,false)] ∧ T.LeafShape (macroWord m₄) g ∧
      PathChain T.letterPath 1 (macroWord m₄ g.input)) ∧
    m₄.1.word m.1.length = [] ∧ m.1.length < m₄.1.length ∧
    macroWord m₄ (hostIn e) = [(T.L.host,false)] ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m₄ := by
  intro e sd σ m₄ La fd vIn
  obtain ⟨v,w,⟨Z,n,-⟩,r⟩ := T.digon_passStage_rest M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  exact ⟨v,w,⟨Z,n⟩,r⟩

set_option maxHeartbeats 300000 in
/-- **The state of the sweep after the preparation of the digon** (Lemma 14.9): on a written state at a black leaf petal
whose hub has degree two, the prepared drawing has the value of the state, holds a state of the sweep of the digon at
the step `8` (the endpoint of `e` first, the endpoint of `d` second, the interval of the fringe leaves of `e` followed
by the leaves of `d` moved by the pass) whose other nodes have the physical nodes outside the region of the petal,
renamed by the merges of the chains of the two endpoints, and hold the grouping junctions at the second wires of the two
inserted strips; a ribbon of the state off the passed path, the legs of the two stems and the second `Y` ribbons of
the two contracted chains keeps its name and its word; the preparation is a typed step. -/
theorem digonPrepare_state_rest (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag2PrepareT M hostIn root stem fringe d b m) ∧
    (∃ X, T.SweepStateT (T.tag2PrepareT M hostIn root stem fringe d b m) (M.shore (M.face d))
      (leafSide (root (M.face d)) (stem (M.face d)) b 4)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X ∧
      T.physOf X = ((T.physOf (blackDigonRest T M hostIn legs old root stem fringe d)).map
        (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
          (sweepName b 0 2)))))).map (renameNode (mergeRename (chainPairs (stem (M.face d))))) ∧
      bundleNode m.1.length m.1.length (sweepName b 1 2) [] ∈ X ∧
      bundleNode m.1.length m.1.length (sweepName b 4 2) [] ∈ X) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ linkLegs (root d) (stem d) → x ∉ linkLegs (root (M.face d)) (stem (M.face d)) →
      x ∉ (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))).map
        Prod.snd → x ∉ (chainPairs (stem (M.face d))).map Prod.snd →
      x ∈ (T.tag2PrepareT M hostIn root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2PrepareT M hostIn root stem fringe d b m) x = macroWord m x) ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.tag2PrepareT M hostIn root stem fringe d b m) := by
  have P := T.digon_passStage_rest M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  have RP := T.digon_regionPorts M m hostIn legs physical old root stem fringe W d bl rr b
  dsimp only at P RP
  obtain ⟨val₄,wf₄,⟨Z₄,n₄,pZ₄⟩,keep₄,names₄,cw₄,win₄,leaves₄,emp₄,len₄,he₄,typ₄⟩ := P
  obtain ⟨nd2,inB,vde,fe,se',vx,vy,-,-,-,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d bl rr
  obtain ⟨ndM,ysOut,oldOut,ysNd,ndOld,ysOld⟩ := blackDigon_separation T m hostIn legs physical old root stem fringe
    W d bl rr
  have dB := inB d List.mem_cons_self
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hse : (!M.shore (M.face d)) = M.shore d := by rw [se']; simp
  set e := M.face d with he
  set sd := M.shore d with hsd
  set σ := passName b 0 5 ((fringe d).flatMap leafOld) with hσ
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hfd
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set e₀ := m.1.length with he₀
  set m₄ := T.passOpt (m.extendWords [.empty]) sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
    (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ with hm₄
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++
    (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
    (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++
    ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have below : ∀ x ∈ m.2.1.map Prod.fst, x < b := hb
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  have hostNameIn : ∀ i ∈ M.blackDarts, hostName (M.name i) ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  have masterIn : ∀ x ∈ master, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    simp only [hmaster,List.mem_append,List.mem_cons] at hx
    rcases hx with (((((h | h) | h | h) | h | h) | h) | h)
    · exact W.stemNames dB x (List.mem_append_left _ h)
    · exact W.stemNames eB x (List.mem_append_left _ h)
    · rw [h]; exact hostNameIn d dB
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩)
    · rw [h]; exact hostNameIn e eB
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact W.fringe_names eB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩)
    · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
      exact W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,h]⟩)
    · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
      exact W.fringe_names eB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,h]⟩)
  have masterB : ∀ x ∈ master, x < b := fun x hx => below x (masterIn x hx)
  have oldE : ∀ x ∈ (fringe e).flatMap leafOld, x < b := fun x hx => by
    obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx
    exact below x (W.fringe_names eB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx'⟩))
  -- the legs and wires of the stem of `d` after the pass
  set G : List ℕ := if fringe d = [] then [] else [sweepName b 0 0] with hG
  set Bs : List ℕ := if fringe d = [] then [] else [sweepName b 0 1,sweepName b 0 2] with hBs
  have legsLa : linkLegs (root d) La = linkLegs (root d) (stem d) ++ G := linkLegs_passLinks _ _ _ _ _ _
  have ysLa : chainYs La = chainYs (stem d) ++ Bs := chainYs_passLinks_eq _ _ _ _ _
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d List.mem_cons_self
  have ysOutE : ∀ y ∈ chainYs (stem e), y ∉ master := ysOut e (List.mem_cons_of_mem _ List.mem_cons_self)
  have ysNdD : (chainYs (stem d)).Nodup := ysNd d List.mem_cons_self
  have ysNdE : (chainYs (stem e)).Nodup := ysNd e (List.mem_cons_of_mem _ List.mem_cons_self)
  have cntA : ∀ x, (linkLegs (root d) (stem d)).count x ≤ master.count x := fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have cntE : ∀ x, (linkLegs (root e) (stem e)).count x ≤ master.count x := fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have baseD := nodup_inside_outside ndM cntA ysNdD ysOutD
  have baseE := nodup_inside_outside ndM cntE ysNdE ysOutE
  have oldBelowD : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x < b := fun x hx =>
    below x (W.stemNames dB x hx)
  have oldBelowE : ∀ x ∈ linkLegs (root e) (stem e) ++ chainYs (stem e), x < b := fun x hx =>
    below x (W.stemNames eB x hx)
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
  have bigD : ((linkLegs (root d) (stem d) ++ chainYs (stem d)) ++ (G ++ Bs)).Nodup :=
    List.nodup_append.mpr ⟨baseD,ndN,fun a ha c hc h => by
      subst h
      have := newN a hc
      have := oldBelowD a ha
      omega⟩
  have ndLa : (linkLegs (root d) La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup := by
    show (linkLegs (root d) La ++ chainYs La).Nodup
    rw [legsLa,ysLa]
    exact nodup_of_count_le bigD fun x => by simp only [List.count_append]; omega
  have fresh₄ : ∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 1 ∧ x = sweepName b k' j := fun x hx =>
    (names₄ x hx).imp_right fun ⟨j,h⟩ => ⟨0,j,by omega,h⟩
  -- the merged ribbons of the two stems
  have sndLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    rw [hLa] at hl
    unfold passLinks at hl
    split_ifs at hl with hfd₀
    · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Or.inr rfl
  have sndE : ∀ x ∈ (chainPairs (stem e)).map Prod.snd, x ∈ chainYs (stem e) := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have legsLaIn : ∀ x ∈ linkLegs (root d) La, x ∈ linkLegs (root d) (stem d) ∨ x = sweepName b 0 0 := fun x hx =>
    mem_linkLegs_passLinks hx
  -- the region nodes are kept by both merges
  set E := M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
    ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)) with hE
  have OkD : ∀ x, (x ∈ master ∨ x ∈ (fringe e).flatMap leafOld ∨ ∃ j, j ≠ 1 ∧ j ≠ 2 ∧ x = sweepName b 0 j) →
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 ∧ x ∉ chainYs (stem e) := by
    intro x hx
    rcases hx with h | h | ⟨j,h1,h2,rfl⟩
    · have lt := masterB x h
      exact ⟨fun hy => ysOutD x hy h,notS x lt 0 2,fun hy => ysOutE x hy h⟩
    · have lt := oldE x h
      obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp h
      exact ⟨fun hy => W.stemOld d dB e eB f hf x hy hx',notS x lt 0 2,fun hy => W.stemOld e eB e eB f hf x hy hx'⟩
    · refine ⟨fun hy => ?_,fun h => h2 (sweepName_injective b h).2,fun hy => ?_⟩
      · have := oldBelowD _ (List.mem_append_right _ hy); have := sweepName_ge b 0 j; omega
      · have := oldBelowE _ (List.mem_append_right _ hy); have := sweepName_ge b 0 j; omega
  have fixE₅ : ∀ v ∈ E, renameNode (mergeRename (chainPairs La)) v = v := fun v hv =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs => by
      obtain ⟨a₁,a₂,-⟩ := OkD p.1 (RP v hv p hp)
      rcases sndLa p.1 hs with h | h
      · exact a₁ h
      · exact a₂ h
  have fixE₆ : ∀ v ∈ E, renameNode (mergeRename (chainPairs (stem e))) v = v := fun v hv =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs =>
      (OkD p.1 (RP v hv p hp)).2.2 (sndE p.1 hs)
  set Hn := copyNode T.L [root e] :: linkNodes (T.strip (M.shore e)) (root e) (stem e) with hHn
  have okHub : ∀ v ∈ Hn, ∀ p ∈ v.2, p.1 ∉ chainYs (stem d) ∧ p.1 ≠ sweepName b 0 2 := by
    intro v hv p hp
    have hx : p.1 ∈ linkLegs (root e) (stem e) ++ chainYs (stem e) := by
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [copyNode,List.mem_map,List.mem_singleton] at hp
        obtain ⟨x,rfl,rfl⟩ := hp
        exact List.mem_append_left _ (head_mem_linkLegs _ _)
      · have hx : p.1 ∈ portList (linkNodes (T.strip (M.shore e)) (root e) (stem e)) :=
          List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
        rcases List.mem_append.mp ((linkNodes_portList _ _ _).subset hx) with h | h
        · exact List.mem_append_left _ (List.dropLast_subset _ h)
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ (List.tail_subset _ h)
          · exact List.mem_append_right _ h
    refine ⟨fun hy => ?_,notS _ (oldBelowE _ hx) 0 2⟩
    rcases List.mem_append.mp hx with h | h
    · exact ysOutD _ hy (by simp only [hmaster,List.mem_append,h,true_or,or_true])
    · exact W.stemsApart e eB d dB (Ne.symm vde) _ h hy
  have fixH₅ : ∀ v ∈ Hn, renameNode (mergeRename (chainPairs La)) v = v := fun v hv =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs => by
      rcases sndLa p.1 hs with h | h
      · exact (okHub v hv p hp).1 h
      · exact (okHub v hv p hp).2 h
  -- the leaf
  have n₄' : m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++ (Hn ++ (E ++ Z₄))) := by
    refine n₄.trans ?_
    rw [hHn,hE]
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  obtain ⟨v₅,wf₅,n₅,keep₅,names₅,fresh₅,wV₅,prog₅,typ₅⟩ :=
    T.leafPrepare_spec m₄ wf₄ sd (root d) La (Hn ++ (E ++ Z₄)) b 1 e₀ n₄' ndLa cw₄ fresh₄ emp₄ len₄
  set V := leafSide (root d) La b 1 with hV
  set m₅ := T.leafPrepare m₄ sd (root d) La b 1 e₀ with hm₅
  have mapHn : Hn.map (renameNode (mergeRename (chainPairs La))) = Hn :=
    (List.map_congr_left fixH₅).trans (List.map_id Hn)
  have mapE₅ : E.map (renameNode (mergeRename (chainPairs La))) = E :=
    (List.map_congr_left fixE₅).trans (List.map_id E)
  rw [List.map_append,List.map_append,mapHn,mapE₅] at n₅
  -- the words of the stem of `e`
  have keep45 : ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ chainYs (stem d) → x ∉ linkLegs (root d) (stem d) →
      x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord m x := by
    intro x hx h₀ hY hL
    have lt := below x hx
    have k := keep₄ x hx h₀
    have k' := keep₅ x k.1 (fun h => by
      rcases legsLaIn x (List.dropLast_subset _ h) with h | h
      · exact hL h
      · exact notS x lt 0 0 h) (fun h => by
      rcases sndLa x h with h | h
      · exact hY h
      · exact notS x lt 0 2 h)
    exact ⟨k'.1,k'.2.trans k.2⟩
  have pathD : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ master := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · simp [hmaster]
    · rcases pathInternal_mem (fringe d) h with h | h <;> simp [hmaster,h]
  have masterNd : ∀ (A B : List ℕ), (∀ v, A.count v + B.count v ≤ master.count v) → ∀ x ∈ A, x ∉ B :=
    fun A B h x hA hB => List.disjoint_of_nodup_append (nodup_of_count_le ndM fun v => by
      rw [List.count_append]; exact h v) hA hB
  have stemE_keep : ∀ x ∈ linkLegs (root e) (stem e) ++ chainYs (stem e),
      x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord m x := by
    intro x hx
    refine keep45 x (W.stemNames eB x hx) (fun hp => ?_) (fun hy => ?_) (fun hl => ?_)
    · rcases List.mem_append.mp hx with h | h
      · exact masterNd (linkLegs (root e) (stem e)) (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ++
          (fringe d).flatMap fun f => linkLegs f.leg f.links) (fun v => by
            simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x h (by
          rcases List.mem_cons.mp hp with hp | hp
          · rw [hp]; simp
          · rcases pathInternal_mem (fringe d) hp with hp | hp <;> simp [hp])
      · exact ysOutE x h (pathD x hp)
    · rcases List.mem_append.mp hx with h | h
      · exact ysOutD x hy (by simp only [hmaster,List.mem_append,h,true_or,or_true])
      · exact W.stemsApart e eB d dB (Ne.symm vde) x h hy
    · rcases List.mem_append.mp hx with h | h
      · exact masterNd (linkLegs (root d) (stem d)) (linkLegs (root e) (stem e)) (fun v => by
          simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x hl h
      · exact ysOutE x h (by simp only [hmaster,List.mem_append,hl,true_or])
  have cwE : ChainWords (macroWord m₅) T.oldLetters T.letterPath (T.L.strand (M.shore e)) (root e) (stem e) := by
    have c := W.chains e eB
    refine ⟨fun x hx => by rw [(stemE_keep x (List.mem_append_left _ hx)).2]; exact c.1 x hx,fun l hl => ?_⟩
    have m₁ : l.1 ∈ linkLegs (root e) (stem e) ++ chainYs (stem e) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    have m₂ : l.2.1 ∈ linkLegs (root e) (stem e) ++ chainYs (stem e) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    rw [(stemE_keep _ m₁).2,(stemE_keep _ m₂).2]
    exact c.2 l hl
  have ndE : (linkLegs (root e) (stem e) ++ (stem e).flatMap fun l => [l.1,l.2.1]).Nodup := baseE
  have fresh₅' : ∀ x ∈ m₅.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 4 ∧ x = sweepName b k' j := fun x hx =>
    (fresh₅ x hx).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have emp₅ : m₅.1.word e₀ = [] := by rw [prog₅]; exact emp₄
  have len₅ : e₀ < m₅.1.length := by rw [prog₅]; exact len₄
  set Vn : List MacroVertex := [copyNode T.L [V.n],bundleNode e₀ e₀ V.y₂ [],stripNode (T.strip sd) V.ℓ V.y₁ V.y₂ V.n,
    unbundleNode e₀ e₀ V.y₁ (fun e => e) []] with hVn
  have n₅' : m₅.2.2.Perm ((copyNode T.L [root e] :: linkNodes (T.strip (M.shore e)) (root e) (stem e)) ++
      (E ++ (Z₄.map (renameNode (mergeRename (chainPairs La))) ++ Vn))) := by
    refine n₅.trans ?_
    rw [hHn]
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  obtain ⟨v₆,wf₆,n₆,keep₆,names₆,fresh₆,wU₆,prog₆,typ₆⟩ :=
    T.leafPrepare_spec m₅ wf₅ (M.shore e) (root e) (stem e) _ b 4 e₀ n₅' ndE cwE fresh₅' emp₅ len₅
  set U := leafSide (root e) (stem e) b 4 with hU
  set m₆ := T.leafPrepare m₅ (M.shore e) (root e) (stem e) b 4 e₀ with hm₆
  -- the nodes of the leaf are kept by the merge at `e`
  have Vfresh : ∀ j, sweepName b 1 j ∉ chainYs (stem e) := fun j hy => by
    have := oldBelowE _ (List.mem_append_right _ hy); have := sweepName_ge b 1 j; omega
  have Vℓ : linkEnd (root d) La ∉ chainYs (stem e) := by
    rcases legsLaIn _ (linkEnd_mem (root d) La) with h | h
    · exact fun hy => ysOutE _ hy (by simp only [hmaster,List.mem_append,h,true_or])
    · rw [h]; intro hy; have := oldBelowE _ (List.mem_append_right _ hy); have := sweepName_ge b 0 0; omega
  have fixV₆ : ∀ v ∈ Vn, renameNode (mergeRename (chainPairs (stem e))) v = v := by
    intro v hv
    refine renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs => ?_
    have hy := sndE p.1 hs
    simp only [hVn,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [copyNode,List.mem_map,List.mem_singleton] at hp
      obtain ⟨x,rfl,rfl⟩ := hp
      exact Vfresh 0 hy
    · simp only [bundleNode,List.reverse_nil,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      subst hp
      exact Vfresh 2 hy
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Vℓ hy
      · exact Vfresh 1 hy
      · exact Vfresh 0 hy
      · exact Vfresh 2 hy
    · simp only [unbundleNode,List.map_nil,List.nil_append,List.mem_singleton] at hp
      subst hp
      exact Vfresh 1 hy
  have mapE₆ : E.map (renameNode (mergeRename (chainPairs (stem e)))) = E :=
    (List.map_congr_left fixE₆).trans (List.map_id E)
  have mapV₆ : Vn.map (renameNode (mergeRename (chainPairs (stem e)))) = Vn :=
    (List.map_congr_left fixV₆).trans (List.map_id Vn)
  rw [List.map_append,List.map_append,mapE₆,mapV₆] at n₆
  -- the words kept from the state to the prepared drawing
  have keep56 : ∀ x ∈ m₅.2.1.map Prod.fst, x ∉ linkLegs (root e) (stem e) → x ∉ chainYs (stem e) →
      x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m₅ x := fun x hx hL hY =>
    keep₆ x hx (fun h => hL (List.dropLast_subset _ h)) (fun h => hY (sndE x h))
  have keepAll : ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ chainYs (stem d) → x ∉ linkLegs (root d) (stem d) → x ∉ linkLegs (root e) (stem e) →
      x ∉ chainYs (stem e) → x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m x := by
    intro x hx h₀ hY hL hLe hYe
    have k := keep45 x hx h₀ hY hL
    have k' := keep56 x k.1 hLe hYe
    exact ⟨k'.1,k'.2.trans k.2⟩
  have sndSubLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs La := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have keep46 : ∀ x ∈ m₄.2.1.map Prod.fst, x ∉ linkLegs (root d) La → x ∉ chainYs La →
      x ∉ linkLegs (root e) (stem e) → x ∉ chainYs (stem e) →
      x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m₄ x := by
    intro x hx hL hY hLe hYe
    have k := keep₅ x hx (fun h => hL (List.dropLast_subset _ h)) (fun h => hY (sndSubLa x h))
    have k' := keep56 x k.1 hLe hYe
    exact ⟨k'.1,k'.2.trans k.2⟩
  -- membership through the master list
  have disj : ∀ {A B : List ℕ}, (∀ v, A.count v + B.count v ≤ master.count v) → ∀ x ∈ A, x ∉ B :=
    fun h x hA hB => List.disjoint_of_nodup_append (nodup_of_count_le ndM fun v => by
      rw [List.count_append]; exact h v) hA hB
  have cnt : ∀ (v : ℕ) (L : List ℕ) (x : ℕ), x ∈ L → [x].count v ≤ L.count v := fun v L x hx => by
    by_cases h : x = v
    · subst h; simp only [List.count_singleton_self]; exact List.count_pos_iff.mpr hx
    · simp [List.count_singleton,h]
  have inM : ∀ (L : List ℕ) (x : ℕ), x ∈ L → (∀ v, L.count v ≤ master.count v) → x ∈ master :=
    fun L x hx h => List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hx) (h x))
  set HD := hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut with hHD
  set HE := hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut with hHE
  set LD := (fringe d).flatMap fun f => linkLegs f.leg f.links with hLD
  set LE := (fringe e).flatMap fun f => linkLegs f.leg f.links with hLE
  have pathSub : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ HD ++ LD := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_append_left _ List.mem_cons_self
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_right _ h
  have offStems : ∀ x ∈ HD ++ LD ++ HE ++ LE, x ∉ chainYs (stem d) ∧ x ∉ linkLegs (root d) (stem d) ∧
      x ∉ linkLegs (root e) (stem e) ∧ x ∉ chainYs (stem e) := by
    intro x hx
    have hm : x ∈ master := inM (HD ++ LD ++ HE ++ LE) x hx (fun v => by
      simp only [hHD,hLD,hHE,hLE,hmaster,List.count_append,List.count_cons,List.count_nil]; omega)
    refine ⟨fun hy => ysOutD x hy hm,fun hl => ?_,fun hl => ?_,fun hy => ysOutE x hy hm⟩
    · exact disj (A := linkLegs (root d) (stem d)) (B := HD ++ LD ++ HE ++ LE) (fun v => by
        simp only [hHD,hLD,hHE,hLE,hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x hl hx
    · exact disj (A := linkLegs (root e) (stem e)) (B := HD ++ LD ++ HE ++ LE) (fun v => by
        simp only [hHD,hLD,hHE,hLE,hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x hl hx
  have offPath : ∀ x ∈ HE ++ LE, x ∉ hostName (M.name d) :: pathInternal (fringe d) := fun x hx hp =>
    disj (A := HE ++ LE) (B := HD ++ LD) (fun v => by
      simp only [hHD,hLD,hHE,hLE,hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x hx (pathSub x hp)
  -- the ribbons of the fringe leaves of `e`
  have eRib : ∀ f ∈ fringe e, ∀ x ∈ leafRibbons f, x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m x := by
    intro f hf x hx
    have xm := W.fringe_names eB x (List.mem_flatMap.mpr ⟨f,hf,hx⟩)
    have cls : x ∈ HE ++ LE ∨ x ∈ (fringe e).flatMap leafOld := by
      simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
      rcases hx with h | h | h | h
      · exact Or.inl (List.mem_append_left _ (List.mem_cons_of_mem _ (h ▸ List.mem_map_of_mem hf)))
      · exact Or.inr (List.mem_flatMap.mpr ⟨f,hf,by simp [leafOld,h]⟩)
      · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,h⟩))
      · exact Or.inr (List.mem_flatMap.mpr ⟨f,hf,by simp [leafOld,h]⟩)
    rcases cls with h | h
    · obtain ⟨a₁,a₂,a₃,a₄⟩ := offStems x (by simp only [List.mem_append] at h ⊢; tauto)
      exact keepAll x xm (offPath x h) a₁ a₂ a₃ a₄
    · have out := oldOut x (List.mem_append_right _ h)
      obtain ⟨f',hf',hx'⟩ := List.mem_flatMap.mp h
      refine keepAll x xm (fun hp => out (pathD x hp)) (fun hy => ysOld d List.mem_cons_self x hy
        (List.mem_append_right _ h)) (fun hl => out (by simp only [hmaster,List.mem_append,hl,true_or]))
        (fun hl => out (by simp only [hmaster,List.mem_append,hl,true_or,or_true]))
        (fun hy => W.stemOld e eB e eB f' hf' x hy hx')
  -- the ribbons of the moved leaves of `d`
  have dRib : ∀ g ∈ fd, ∀ x ∈ leafRibbons g, x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m₄ x := by
    intro g hg x hx
    have hfd₀ : fringe d ≠ [] := fun h => by simp [fd,h,shiftPath] at hg
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T g x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    have vIn' : v ∈ m₄.2.2 := n₄.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨g,hg,hv⟩))))))))
    have mem := wf₄.ports v vIn' p hp'
    have sp := shift_ribbons_perm σ (hostName (M.name d)) (hostIn d) (fringe d) hfd₀
    have hx' := sp.subset (List.mem_flatMap.mpr ⟨g,hg,hx⟩)
    have oldCase : p.1 ∈ HD ++ LD → p.1 ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ p.1 = macroWord m₄ p.1 := by
      intro h
      obtain ⟨a₁,a₂,a₃,a₄⟩ := offStems p.1 (by simp only [List.mem_append] at h ⊢; tauto)
      have lt : p.1 < b := masterB p.1 (inM (HD ++ LD) p.1 h (fun v => by
        simp only [hHD,hLD,hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
      refine keep46 p.1 mem (fun hl => ?_) (fun hy => ?_) a₃ a₄
      · rw [legsLa] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact a₂ hl
        · rw [hG] at hl; split_ifs at hl
          · exact absurd hl List.not_mem_nil
          · rw [List.mem_singleton] at hl; exact notS _ lt 0 0 hl
      · rw [ysLa] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact a₁ hy
        · rw [hBs] at hy; split_ifs at hy
          · exact absurd hy List.not_mem_nil
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with hy | hy
            · exact notS _ lt 0 1 hy
            · exact notS _ lt 0 2 hy
    rcases List.mem_cons.mp hx' with h | h
    · exact oldCase (h ▸ pathSub _ List.mem_cons_self)
    · rcases List.mem_append.mp h with h | h
      · exact oldCase (pathSub _ (List.mem_cons_of_mem _ h))
      · obtain ⟨y,-,hy⟩ := List.mem_map.mp h
        have hσy : σ y = sweepName b 0 (5 + ((fringe d).flatMap leafOld).idxOf y) := rfl
        have geb : b ≤ σ y := by rw [hσy]; exact sweepName_ge _ _ _
        rw [← hy] at mem ⊢
        refine keep46 _ mem (fun hl => ?_) (fun hy' => ?_) (fun hl => ?_) (fun hy' => ?_)
        · rw [legsLa] at hl
          rcases List.mem_append.mp hl with hl | hl
          · have := oldBelowD _ (List.mem_append_left _ hl); omega
          · rw [hG] at hl; split_ifs at hl
            · exact absurd hl List.not_mem_nil
            · rw [List.mem_singleton,hσy] at hl
              have := (sweepName_injective b hl).2; omega
        · rw [ysLa] at hy'
          rcases List.mem_append.mp hy' with hy' | hy'
          · have := oldBelowD _ (List.mem_append_right _ hy'); omega
          · rw [hBs] at hy'; split_ifs at hy'
            · exact absurd hy' List.not_mem_nil
            · rw [hσy] at hy'
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hy'
              rcases hy' with hy' | hy' <;> (have := (sweepName_injective b hy').2; omega)
        · have := oldBelowE _ (List.mem_append_left _ hl); omega
        · have := oldBelowE _ (List.mem_append_right _ hy'); omega
  -- the host ribbons of the face and the leaves of the interval
  have heK : hostIn e ∈ HD := by
    rw [hHD,← hostPath_ins (fringe d) _ _ (W.paths d dB)]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdK : hostIn d ∈ HE := by
    have pe := W.paths e eB
    rw [fe] at pe
    rw [hHE,← hostPath_ins _ _ _ pe]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have oldIn4 : ∀ x ∈ HD ++ LD ++ HE ++ LE, x ∈ m₄.2.1.map Prod.fst → x ∈ m₆.2.1.map Prod.fst ∧
      macroWord m₆ x = macroWord m₄ x := by
    intro x hx mem
    obtain ⟨a₁,a₂,a₃,a₄⟩ := offStems x hx
    have lt : x < b := masterB x (inM (HD ++ LD ++ HE ++ LE) x hx (fun v => by
      simp only [hHD,hLD,hHE,hLE,hmaster,List.count_append,List.count_cons,List.count_nil]; omega))
    refine keep46 x mem (fun hl => ?_) (fun hy => ?_) a₃ a₄
    · rw [legsLa] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact a₂ hl
      · rw [hG] at hl; split_ifs at hl
        · exact absurd hl List.not_mem_nil
        · rw [List.mem_singleton] at hl; exact notS _ lt 0 0 hl
    · rw [ysLa] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact a₁ hy
      · rw [hBs] at hy; split_ifs at hy
        · exact absurd hy List.not_mem_nil
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with hy | hy
          · exact notS _ lt 0 1 hy
          · exact notS _ lt 0 2 hy
  have cornerPorts : ∀ x ∈ [linkEnd (root d) La,vIn,hostIn e], x ∈ m₄.2.1.map Prod.fst := by
    intro x hx
    have hv : cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ∈ m₄.2.2 :=
      n₄.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact wf₄.ports _ hv (linkEnd (root d) La,false) (by simp [cornerNode])
    · exact wf₄.ports _ hv (vIn,false) (by simp [cornerNode])
    · exact wf₄.ports _ hv (hostIn e,false) (by simp [cornerNode])
  have vInK : vIn ∈ HD ++ LD ++ HE ++ LE := by
    by_cases hfd₀ : fringe d = []
    · have : vIn = hostIn d := by simp [hvIn,passIn,hfd₀]
      rw [this]; simp only [List.mem_append]; tauto
    · have : vIn = hostName (M.name d) := by simp [hvIn,passIn,hfd₀]
      rw [this]; simp [hHD]
  have hostNameE6 : macroWord m₆ (hostName (M.name e)) = [(T.L.host,false)] := by
    have hx : hostName (M.name e) ∈ HE ++ LE := List.mem_append_left _ List.mem_cons_self
    obtain ⟨a₁,a₂,a₃,a₄⟩ := offStems _ (by simp only [List.mem_append] at hx ⊢; tauto)
    rw [(keepAll _ (hostNameIn e eB) (offPath _ hx) a₁ a₂ a₃ a₄).2]; exact W.hostWord e eB
  have vIn6 : macroWord m₆ vIn = [(T.L.host,false)] := by
    rw [(oldIn4 vIn vInK (cornerPorts vIn (by simp))).2]; exact win₄
  have hostInE6 : macroWord m₆ (hostIn e) = [(T.L.host,false)] := by
    rw [(oldIn4 (hostIn e) (by simp only [List.mem_append]; tauto) (cornerPorts _ (by simp))).2]; exact he₄
  -- the named ribbons
  have names8 : (digonNames U V (hostIn e) ++
      (hostName (M.name e) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons)).Nodup := by
    have sideList : digonNames U V (hostIn e) ++
        (hostName (M.name e) :: (tag1Interval M hostIn fringe d b).flatMap leafRibbons) =
        [sweepName b 4 0,linkEnd (root e) (stem e),sweepName b 4 1,sweepName b 4 2,sweepName b 1 0,
          linkEnd (root d) La,sweepName b 1 1,sweepName b 1 2,hostIn e] ++
          (hostName (M.name e) :: ((fringe e).flatMap leafRibbons ++ fd.flatMap leafRibbons)) := by
      simp only [digonNames,graftNames,hU,hV,leafSide,tag1Interval,List.flatMap_append]; rfl
    rw [sideList]
    have bigNd : (master ++ ((fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld)).Nodup :=
      List.nodup_append.mpr ⟨ndM,ndOld,fun a ha c hc h => oldOut c hc (h ▸ ha)⟩
    have splitE := fun v => (leafRibbons_split (fringe e)).count_eq v
    have cLe := fun v => cnt v _ _ (linkEnd_mem (root e) (stem e))
    have cLd := fun v => cnt v _ _ (linkEnd_mem (root d) (stem d))
    have pairNd : ∀ (P : List (ℕ × ℕ)), P.Nodup → (P.map fun q => sweepName b q.1 q.2).Nodup := fun P nd =>
      nd.map fun q q' h => Prod.ext (sweepName_injective b h).1 (sweepName_injective b h).2
    have hostNameD : hostName (M.name d) < b := below _ (hostNameIn d dB)
    by_cases hfd₀ : fringe d = []
    · have hie : hostIn e = hostName (M.name d) := by
        have p := W.paths d dB; rw [hfd₀] at p; exact p
      have hℓ : linkEnd (root d) La = linkEnd (root d) (stem d) := by
        rw [hLa]; simp only [passLinks,hfd₀,↓reduceIte]
      have hfdE : fd = [] := by simp [hfd,hfd₀,shiftPath]
      rw [hfdE,hie,hℓ]
      simp only [List.flatMap_nil,List.append_nil]
      set OLD := [linkEnd (root e) (stem e),linkEnd (root d) (stem d),hostName (M.name d),hostName (M.name e)] ++
        (fringe e).flatMap leafRibbons with hOLD
      set NEW := ([(4,0),(4,1),(4,2),(1,0),(1,1),(1,2)] : List (ℕ × ℕ)).map fun q => sweepName b q.1 q.2 with hNEW
      have ndO : OLD.Nodup := nodup_of_count_le bigNd fun v => by
        have := splitE v; have := cLe v; have := cLd v
        simp only [hOLD,hmaster,hHD,hHE,hLD,hLE,List.count_append,List.count_cons,List.count_nil] at *; omega
      have ndN : NEW.Nodup := pairNd _ (by simp [Prod.ext_iff])
      have oldB : ∀ x ∈ OLD, x < b := by
        intro x hx
        simp only [hOLD,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with (h | h | h | h) | h
        · rw [h]; exact oldBelowE _ (List.mem_append_left _ (linkEnd_mem _ _))
        · rw [h]; exact oldBelowD _ (List.mem_append_left _ (linkEnd_mem _ _))
        · rw [h]; exact hostNameD
        · rw [h]; exact below _ (hostNameIn e eB)
        · exact below _ (W.fringe_names eB _ h)
      have newB : ∀ x ∈ NEW, b ≤ x := by
        intro x hx; obtain ⟨q,-,rfl⟩ := List.mem_map.mp hx; exact sweepName_ge _ _ _
      have ndON : (OLD ++ NEW).Nodup := List.nodup_append.mpr ⟨ndO,ndN,fun a ha c hc h => by
        have := oldB a ha; have := newB c hc; omega⟩
      refine (List.Perm.nodup_iff ?_).mpr ndON
      rw [List.perm_iff_count]; intro v
      simp only [hOLD,hNEW,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil]; omega
    · have hℓ : linkEnd (root d) La = sweepName b 0 0 := by
        rw [hLa]; simp only [passLinks,hfd₀,↓reduceIte,linkEnd_append_single]
      rw [hℓ]
      have lp := leafRibbons_perm (fringe d) (hostName (M.name d)) hfd₀
      rw [pathFinish_of_hostPath (fringe d) _ _ (W.paths d dB),← he] at lp
      have lpc := fun v => lp.count_eq v
      have sp : (fd.flatMap leafRibbons).Perm (hostName (M.name d) :: (pathInternal (fringe d) ++
          ((fringe d).flatMap leafOld).map σ)) := shift_ribbons_perm σ (hostName (M.name d)) (hostIn d) (fringe d) hfd₀
      have spc := fun v => sp.count_eq v
      have splitD := fun v => (leafRibbons_split (fringe d)).count_eq v
      have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
      set OLD := [linkEnd (root e) (stem e),hostIn e,hostName (M.name e)] ++
        (fringe e).flatMap leafRibbons ++ (hostName (M.name d) :: pathInternal (fringe d)) with hOLD
      set NP : List (ℕ × ℕ) := [(4,0),(4,1),(4,2),(1,0),(0,0),(1,1),(1,2)] ++
        ((fringe d).flatMap leafOld).map (fun y => (0,5 + ((fringe d).flatMap leafOld).idxOf y)) with hNP
      set NEW := NP.map fun q => sweepName b q.1 q.2 with hNEW
      have newEq : NEW = [sweepName b 4 0,sweepName b 4 1,sweepName b 4 2,sweepName b 1 0,sweepName b 0 0,
          sweepName b 1 1,sweepName b 1 2] ++ ((fringe d).flatMap leafOld).map σ := by
        simp [hNEW,hNP,List.map_map,Function.comp_def,hσ,passName]
      have ndO : OLD.Nodup := nodup_of_count_le bigNd fun v => by
        have := splitE v; have := splitD v; have := lpc v; have := cLe v
        simp only [hOLD,hmaster,hHD,hHE,hLD,hLE,List.count_append,List.count_cons,List.count_nil] at *; omega
      have ndN : NEW.Nodup := by
        refine pairNd _ (List.nodup_append.mpr ⟨by simp [Prod.ext_iff],
          olds_d.map_on fun a ha c _ h => (List.idxOf_inj ha).mp (Nat.add_left_cancel (congrArg Prod.snd h)),?_⟩)
        intro a ha c hc h
        subst h
        obtain ⟨y,-,rfl⟩ := List.mem_map.mp hc
        have key : ∀ q ∈ ([(4,0),(4,1),(4,2),(1,0),(0,0),(1,1),(1,2)] : List (ℕ × ℕ)), q.1 ≠ 0 ∨ q.2 < 5 := by
          intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rcases key _ ha with h | h
        · exact h rfl
        · exact (Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_right 5 _) h)).elim
      have oldB : ∀ x ∈ OLD, x < b := by
        intro x hx
        simp only [hOLD,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with ((h | h | h) | h) | h | h
        · rw [h]; exact oldBelowE _ (List.mem_append_left _ (linkEnd_mem _ _))
        · rw [h]; exact below _ (hostInIn e eB)
        · rw [h]; exact below _ (hostNameIn e eB)
        · exact below _ (W.fringe_names eB _ h)
        · rw [h]; exact hostNameD
        · exact below _ (W.fringe_names dB _ ((pathInternal_sublist _).subset h))
      have newB : ∀ x ∈ NEW, b ≤ x := by
        intro x hx; obtain ⟨q,-,rfl⟩ := List.mem_map.mp hx; exact sweepName_ge _ _ _
      have ndON : (OLD ++ NEW).Nodup := List.nodup_append.mpr ⟨ndO,ndN,fun a ha c hc h => by
        have := oldB a ha; have := newB c hc; omega⟩
      refine (List.Perm.nodup_iff ?_).mpr ndON
      rw [newEq,List.perm_iff_count]; intro v
      have := spc v
      simp only [hOLD,List.count_append,List.count_cons,List.count_nil] at *; omega
  -- the words of the endpoint of `d` after the preparation of `e`
  have Vnames : ∀ x ∈ graftNames V, x ∈ m₅.2.1.map Prod.fst ∧ x ∉ linkLegs (root e) (stem e) ∧
      x ∉ chainYs (stem e) := by
    intro x hx
    have hp : x ∈ portList Vn := by
      simp only [graftNames,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [hVn,portList,copyNode,stripNode,bundleNode,unbundleNode]
    have subV : Vn.Subperm m₅.2.2 := by
      have s : Vn.Sublist (Hn ++ (E ++ Z₄.map (renameNode (mergeRename (chainPairs La)))) ++ Vn) :=
        List.sublist_append_right _ _
      exact s.subperm.trans n₅.symm.subperm
    refine ⟨Macro.portList_mem _ wf₅ subV hp,?_,?_⟩
    · simp only [graftNames,hV,leafSide,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · intro hl; have := oldBelowE _ (List.mem_append_left _ hl); have := sweepName_ge b 1 0; omega
      · intro hl
        rcases legsLaIn _ (linkEnd_mem (root d) La) with h | h
        · exact disj (A := linkLegs (root d) (stem d)) (B := linkLegs (root e) (stem e)) (fun v => by
            simp only [hmaster,hHD,hHE,hLD,hLE,List.count_append,List.count_cons,List.count_nil]; omega) _ h hl
        · rw [h] at hl; have := oldBelowE _ (List.mem_append_left _ hl); have := sweepName_ge b 0 0; omega
      · intro hl; have := oldBelowE _ (List.mem_append_left _ hl); have := sweepName_ge b 1 1; omega
      · intro hl; have := oldBelowE _ (List.mem_append_left _ hl); have := sweepName_ge b 1 2; omega
    · simp only [graftNames,hV,leafSide,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Vfresh 0
      · exact Vℓ
      · exact Vfresh 1
      · exact Vfresh 2
  have wV : T.GraftSideWords (macroWord m₆) (!M.shore e) V := by
    rw [hse]
    obtain ⟨wℓ,wn,wy,wo,wb⟩ := wV₅
    have k := fun x (hx : x ∈ graftNames V) => keep56 x (Vnames x hx).1 (Vnames x hx).2.1 (Vnames x hx).2.2
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [(k V.ℓ (by simp [graftNames])).2]; exact wℓ
    · rw [(k V.n (by simp [graftNames])).2]; exact wn
    · rw [(k V.y₂ (by simp [graftNames])).2,(k V.y₁ (by simp [graftNames])).2]; exact wy
    · rw [(k V.y₁ (by simp [graftNames])).2]; exact wo
    · rw [(k V.y₁ (by simp [graftNames])).2]; exact wb
  have Unil : U.others = [] := rfl
  have Vnil : V.others = [] := rfl
  have e6 : T.tag2PrepareT M hostIn root stem fringe d b m = m₆ := rfl
  have keepOld : ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ linkLegs (root d) (stem d) → x ∉ linkLegs (root e) (stem e) → x ∉ (chainPairs La).map Prod.snd →
      x ∉ (chainPairs (stem e)).map Prod.snd → x ∈ m₆.2.1.map Prod.fst ∧ macroWord m₆ x = macroWord m x := by
    intro x hx h₀ hL hLe hS hSe
    have lt := below x hx
    have k := keep₄ x hx h₀
    have k' := keep₅ x k.1 (fun h => by
      rcases legsLaIn x (List.dropLast_subset _ h) with h | h
      · exact hL h
      · exact notS x lt 0 0 h) hS
    have k'' := keep₆ x k'.1 (fun h => hLe (List.dropLast_subset _ h)) hSe
    exact ⟨k''.1,k''.2.trans (k'.2.trans k.2)⟩
  rw [e6]
  refine ⟨val₄.trans (v₅.trans v₆),⟨(Z₄.map (renameNode (mergeRename (chainPairs La)))).map
    (renameNode (mergeRename (chainPairs (stem e)))) ++
      [bundleNode e₀ e₀ V.y₂ [],unbundleNode e₀ e₀ V.y₁ (fun e => e) [],
      bundleNode e₀ e₀ U.y₂ [],unbundleNode e₀ e₀ U.y₁ (fun e => e) []],
    ⟨⟨wf₆,?_,?_,?_,?_,?_,names8,?_,fun x hx => (fresh₆ x hx).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩,
      ⟨by rw [prog₆,prog₅]; exact emp₄,by rw [prog₆,prog₅]; exact len₄⟩,
      T.digonEnds_eports _ U V _ _ _,T.digonEnds_enames _ U V _ _ _,T.digonEnds_uOutIn _ U V _ _ _⟩,
    wU₆,wV,fun o ho => absurd ho (by rw [Unil]; exact List.not_mem_nil),
    fun o ho => absurd ho (by rw [Vnil]; exact List.not_mem_nil),hostInE6,by rw [Unil,Vnil]; exact List.nodup_nil⟩,?_,
      List.mem_append_right _ List.mem_cons_self,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
    keepOld,fun R P => (typ₄ R P).trans T ((typ₅ R P).trans T (typ₆ R P))⟩
  · -- the nodes
    refine n₆.trans ?_
    have hc : M.cornerOf T.L hostIn e = cornerNode (T.L.corner (M.shore e)) (linkEnd (root e) (stem e)) (hostIn e)
        (hostName (M.name e)) := by
      simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,W.ends e eB]
    have ti : tag1Interval M hostIn fringe d b = fringe e ++ fd := rfl
    rw [ti,List.flatMap_append,hE,hVn,hc]
    simp only [graftSideNodes,hU,hV,leafSide,hse,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  · -- the host path
    have pe := W.paths e eB
    rw [fe] at pe
    show HostPath _ (fringe e ++ fd) vIn
    by_cases hfd₀ : fringe d = []
    · have hfdE : fd = [] := by simp [hfd,hfd₀,shiftPath]
      have hvE : vIn = hostIn d := by simp [hvIn,passIn,hfd₀]
      rw [hfdE,hvE,List.append_nil]; exact pe
    · have hvE : vIn = hostName (M.name d) := by simp [hvIn,passIn,hfd₀]
      rw [hvE]
      exact hostPath_append _ _ _ _ _ pe (hostPath_shift _ _ (hostName (M.name d)) (hostIn e) _ (by simpa using hfd₀)
        (hostPath_rename _ _ _ _ (W.paths d dB)))
  · -- the host ribbons
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hostNameE6
    · exact vIn6
  · -- the host ribbons after the leaves
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · rw [(eRib f hf f.hostOut (by simp [leafRibbons])).2]; exact W.hostOutWord _ eB f hf
    · rw [(dRib f hf f.hostOut (by simp [leafRibbons])).2]; exact (leaves₄ f hf).1
  · -- the leaves
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨mem,fl,ch,oi,ba⟩ := W.leaves _ eB f hf
      exact ⟨LeafShape.congr T ⟨mem,fl,ch,oi⟩ (fun x hx => (eRib f hf x hx).2),
        by rw [(eRib f hf f.input (by simp [leafRibbons])).2]; exact ba⟩
    · obtain ⟨-,sh,ba⟩ := leaves₄ f hf
      exact ⟨LeafShape.congr T sh (fun x hx => (dRib f hf x hx).2),
        by rw [(dRib f hf f.input (by simp [leafRibbons])).2]; exact ba⟩
  · intro o ho
    rw [Unil,Vnil] at ho
    exact absurd ho List.not_mem_nil
  · -- the physical nodes of the others
    rw [T.physOf_append,T.physOf_map_rename,T.physOf_map_rename,pZ₄,T.physOf_of_nonPhys
      [bundleNode e₀ e₀ V.y₂ [],unbundleNode e₀ e₀ V.y₁ (fun e => e) [],bundleNode e₀ e₀ U.y₂ [],
        unbundleNode e₀ e₀ U.y₁ (fun e => e) []] (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> rfl),List.append_nil]

/-- **The state of the sweep after the preparation of the digon** (Lemma 14.9): `digonPrepare_state_rest` without the
physical nodes of the others. -/
theorem digonPrepare_state (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag2PrepareT M hostIn root stem fringe d b m) ∧
    (∃ X, T.SweepStateT (T.tag2PrepareT M hostIn root stem fringe d b m) (M.shore (M.face d))
      (leafSide (root (M.face d)) (stem (M.face d)) b 4)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.tag2PrepareT M hostIn root stem fringe d b m) := by
  obtain ⟨v,⟨X,St,-,-,-⟩,-,t⟩ := T.digonPrepare_state_rest M m hostIn legs physical old root stem fringe W d bl rr b
    hb mates
  exact ⟨v,⟨X,St⟩,t⟩

end ReplayTable

end SymPlGH.Record.Direct
