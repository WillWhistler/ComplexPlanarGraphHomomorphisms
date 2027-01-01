module

public import SymPlGH.Even.Direct.ClearFuse
public import SymPlGH.Even.Direct.PassRegion

/-!
# The connection of a degree-two move: the corner pass, the clearing and the fusion

See Section 14. After the stem of the degree-two vertex `z` has
contracted, the corner `(ℓ; a → h)` of `x` and the corner `(ℓ'; b → h')` of `x'` (shore `s`) are joined
by the host path `fs` from `h` to `b`, the interval `Fz` of Lemma 14.8. The corner of `x` passes `Fz` with
one bundled strip on its stem (when `Fz` is not empty; Lemma 14.8, first form: `Fz` stays once at the
exterior corner and the passage `p_Y` lies on the connection), both stems are cleared through their
COPY nodes (Section 14), and the two corners fuse into the corner `(ℓ'; c → h')` of the merged vertex,
`c = a` without a pass and `c = h` after it (Section 14).

* `ReplayTable.connectWrite`, `ReplayTable.connect_spec`.
* `ReplayTable.ConnectHyps`, `ReplayTable.connect_clearFuseHyps`: the hypotheses of the connection, and those of the
  clearing and fusion after the pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The drawing after the corner of `x` has passed `fs` (unchanged when `fs` is empty). -/
def passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ) : Macro :=
  if fs = [] then m else T.passStep m s σ fs ℓ a b h g B B' e₀

/-- The stem of `x` after the pass. -/
def passLinks (fs : List FringeLeaf) (Lx : List StripLink) (g B B' : ℕ) : List StripLink :=
  if fs = [] then Lx else Lx ++ [(B,B',g,true)]

/-- The host ribbon read by the corner of `x` after the pass. -/
def passIn (fs : List FringeLeaf) (a h : ℕ) : ℕ := if fs = [] then a else h

/-- The nodes written by the pass besides the strip and the corner: the two junctions and the path. -/
def passExtra (m : Macro) (σ : ℕ → ℕ) (fs : List FringeLeaf) (a h B B' e₀ : ℕ) : List MacroVertex :=
  if fs = [] then [] else
    [bundleNode e₀ (m.crossAt (pathCrossings fs)) B' (pathCrossings fs),
      unbundleNode e₀ (m.crossAt (pathCrossings fs)) B σ (pathCrossings fs)] ++
      (shiftPath a h (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T)

/-- The strip written on the stem of `x` by the pass. -/
def passStrip (s : Bool) (fs : List FringeLeaf) (ℓ g B B' : ℕ) : List MacroVertex :=
  if fs = [] then [] else [stripNode (T.strip s) ℓ B B' g]

/-- The link nodes of passed links are the old link nodes followed by the pass strip. -/
theorem linkNodes_passLinks (s : Bool) (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink) (g B B' : ℕ) :
    linkNodes (T.strip s) rx (passLinks fs Lx g B B') =
      linkNodes (T.strip s) rx Lx ++ T.passStrip s fs (linkEnd rx Lx) g B B' := by
  unfold passLinks passStrip
  split
  · simp
  · exact linkNodes_append_single _ _ _ _ _ _

/-- The end of passed links is the old end when nothing is passed and the new leg otherwise. -/
theorem linkEnd_passLinks (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink) (g B B' : ℕ) :
    linkEnd rx (passLinks fs Lx g B B') = if fs = [] then linkEnd rx Lx else g := by
  unfold passLinks
  split
  · rfl
  · exact linkEnd_append_single _ _ _ _ _ _

/-- The legs of passed links are the old legs, plus the new leg when something is passed. -/
theorem linkLegs_passLinks (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink) (g B B' : ℕ) :
    linkLegs rx (passLinks fs Lx g B B') = linkLegs rx Lx ++ if fs = [] then [] else [g] := by
  unfold passLinks
  split_ifs
  · simp
  · rw [linkLegs_append_single]

/-- Every leg of passed links is an old leg or the new leg. -/
theorem mem_linkLegs_passLinks {fs : List FringeLeaf} {rx : ℕ} {Lx : List StripLink} {g B B' x : ℕ}
    (h : x ∈ linkLegs rx (passLinks fs Lx g B B')) : x ∈ linkLegs rx Lx ∨ x = g := by
  rw [linkLegs_passLinks] at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · split_ifs at h
    · exact absurd h List.not_mem_nil
    · exact Or.inr (List.mem_singleton.mp h)

/-- The `y`-names of passed links are the old ones, plus the two bundle names when something is
passed. -/
theorem chainYs_passLinks_eq (fs : List FringeLeaf) (Lx : List StripLink) (g B B' : ℕ) :
    chainYs (passLinks fs Lx g B B') = chainYs Lx ++ if fs = [] then [] else [B,B'] := by
  unfold passLinks
  split_ifs
  · simp
  · simp [chainYs]

/-- **The old ribbons of fringe leaves carry old letters**: the input of a leaf, and the two `Y` ribbons of every strip
of its chain, which carry one word. -/
theorem leafOld_old (word : ℕ → Word) (fs : List FringeLeaf) (shapes : ∀ f ∈ fs, T.LeafShape word f) :
    ∀ e ∈ fs.flatMap leafOld, ∀ a ∈ word e, a.1 ∈ T.oldLetters := by
  intro e he a ha
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  simp only [leafOld,List.mem_cons,List.mem_flatMap] at he
  rcases he with rfl | ⟨l,hl,he⟩
  · exact (shapes f hf).oldInput a ha
  · obtain ⟨wl,ol,-⟩ := (shapes f hf).chain.2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ol a ha
    · rw [wl] at ha; exact ol a ha

/-- The old ribbons of the leaves of a path are based at one and carry old letters. -/
theorem leafOld_based (m : Macro) (fs : List FringeLeaf) (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (inputsBased : ∀ f ∈ fs, PathChain T.letterPath 1 (macroWord m f.input)) :
    ∀ e ∈ fs.flatMap leafOld, PathChain T.letterPath 1 (macroWord m e) ∧ ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters := by
  intro e he
  refine ⟨?_,leafOld_old T (macroWord m) fs shapes e he⟩
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  simp only [leafOld,List.mem_cons,List.mem_flatMap] at he
  rcases he with rfl | ⟨l,hl,he⟩
  · exact inputsBased f hf
  · have c := (shapes f hf).chain.2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact c.2.2
    · rw [c.1]; exact c.2.2

/-- **The pass, if the path is not empty**: value, well-formedness, nodes, kept and created ribbons, and
the stem of `x` after it. -/
theorem passOpt_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (rx : ℕ) (Lx : List StripLink) (ax hx bx g B B' e₀ : ℕ) (Y : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++ Y))
    (path : HostPath hx fs bx) (ndPath : (hx :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (inputsBased : ∀ f ∈ fs, PathChain T.letterPath 1 (macroWord m f.input))
    (whx : macroWord m hx = [(T.L.host,false)]) (wax : macroWord m ax = [(T.L.host,false)])
    (ℓOld : linkEnd rx Lx ∉ hx :: fs.flatMap leafRibbons) (aOld : ax ∉ hx :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (legsIn : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∈ m.2.1.map Prod.fst)
    (chainOut : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∉ hx :: pathInternal fs)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) ∧
      (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).WellFormed ∧
      (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.2.Perm
        (Y ++ (T.passExtra m σ fs ax hx B B' e₀ ++ (T.passStrip s fs (linkEnd rx Lx) g B B' ++
          [cornerNode (T.L.corner s) (linkEnd rx (passLinks fs Lx g B B')) (passIn fs ax hx) bx]))) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ hx :: pathInternal fs →
        e ∈ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst ∧
          macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) e = macroWord m e) ∧
      (∀ e ∈ (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).2.1.map Prod.fst,
        e ∈ m.2.1.map Prod.fst ∨ e ∈ (fs.flatMap leafOld).map σ ++ [g,B,B']) ∧
      ChainWords (macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀)) T.oldLetters T.letterPath
        (T.L.strand s) rx (passLinks fs Lx g B B') ∧
      macroWord (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) (passIn fs ax hx) = [(T.L.host,false)] ∧
      (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).1.length ≥ m.1.length ∧
      (∀ a < m.1.length, (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).1.word a = m.1.word a) := by
  by_cases hfs : fs = []
  · subst hfs
    simp only [passOpt,passExtra,passStrip,passLinks,passIn,↓reduceIte,List.nil_append,List.flatMap_nil,
      List.append_nil] at hn ⊢
    have pathEq : bx = hx := path
    subst pathEq
    refine ⟨trivial,wf,hn.trans List.perm_append_comm,fun e he _ => ⟨he,trivial⟩,fun e he => Or.inl he,cw,wax,le_refl _,
      fun _ _ => trivial⟩
  · set ℓ := linkEnd rx Lx with hℓ
    set m₀ := m.withCross (pathCrossings fs) with hm₀
    set w := m.crossAt (pathCrossings fs) with hw
    set I := hx :: pathInternal fs with hI
    have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
    have sub : (cornerNode (T.L.corner s) ℓ ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m₀.2.2 :=
      (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
    have regionIn : ∀ x ∈ portList (cornerNode (T.L.corner s) ℓ ax hx :: fs.flatMap (FringeLeaf.nodes T)),
        x ∈ m.2.1.map Prod.fst := fun x hx => m₀.portList_mem wf₀ sub hx
    have ribIn : ∀ x ∈ hx :: fs.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := by
      intro x hx'
      refine regionIn x ?_
      rw [portList_cons]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · simp [cornerNode]
      · obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx'
        refine List.mem_append_right _ ?_
        obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx')
        exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
    have Isub : ∀ x ∈ I, x ∈ hx :: fs.flatMap leafRibbons := by
      intro x hx'
      rcases List.mem_cons.mp hx' with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((pathInternal_sublist fs).subset h)
    have INd : I.Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndPath).1 ((pathInternal_sublist fs).subset h),
        (List.nodup_cons.mp ndPath).2.sublist (pathInternal_sublist fs)⟩
    have ndF : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: I)).Nodup := by
      have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: I) =
          ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ I := by simp
      rw [e]
      exact List.nodup_append.mpr ⟨ndFresh,INd,fun a ha b hb eq => freshNew a ha (eq ▸ ribIn b (Isub b hb))⟩
    have spec := T.passStep_spec m wf s σ fs ℓ ax bx hx g B B' e₀ Y hn hfs path ndPath shapes hostsOld whx wax ℓOld aOld
      freshNew ndF (cw.1 ℓ (linkEnd_mem rx Lx)) empty helen
          fun e he => mates _ (leafOld_based T m fs shapes inputsBased e he).2
    obtain ⟨v,wf₁,nodes₁⟩ := spec
    have freshNames := bundlePassFresh_names m₀ σ (fs.flatMap leafOld) ℓ g B B' w I
    have same : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₀ x = macroWord m x :=
        fun x hx' => m.macroWord_withCross wf _ x hx'
    have notF : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I →
        e ∉ (bundlePassFresh m₀ σ (fs.flatMap leafOld) ℓ g B B' w I).map Prod.fst := by
      intro e he eI h
      rw [freshNames] at h
      rcases List.mem_append.mp h with h | h
      · exact freshNew e (List.mem_append_left _ h) he
      · rcases List.mem_cons.mp h with rfl | h
        · exact freshNew _ (by simp) he
        rcases List.mem_cons.mp h with rfl | h
        · exact freshNew _ (by simp) he
        rcases List.mem_cons.mp h with rfl | h
        · exact freshNew _ (by simp) he
        · exact eI h
    have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I →
        e ∈ (T.passStep m s σ fs ℓ ax bx hx g B B' e₀).2.1.map Prod.fst ∧
          macroWord (T.passStep m s σ fs ℓ ax bx hx g B B' e₀) e = macroWord m e := by
      intro e he eI
      have k := m₀.keep_replaceRegion (cornerNode (T.L.corner s) ℓ ax hx :: fs.flatMap (FringeLeaf.nodes T))
        (bundlePassNodes T s σ fs ℓ ax bx hx g B B' e₀ w) I _ e he eI (notF e he eI)
      exact ⟨k.1,by unfold passStep; rw [k.2]; exact same e he⟩
    have fresh_word : ∀ e a, (e,a) ∈ bundlePassFresh m₀ σ (fs.flatMap leafOld) ℓ g B B' w I →
        (e ∈ m.2.1.map Prod.fst → e ∈ I) → macroWord (T.passStep m s σ fs ℓ ax bx hx g B B' e₀) e = m₀.1.word a :=
      fun e a mem notKept => macroWord_replaceRegion_fresh m₀
          (cornerNode (T.L.corner s) ℓ ax hx :: fs.flatMap (FringeLeaf.nodes T))
        (bundlePassNodes T s σ fs ℓ ax bx hx g B B' e₀ w) I _ (by rw [freshNames]; exact ndF) e a mem notKept
    have addrWord : ∀ x ∈ m.2.1.map Prod.fst, m₀.1.word (m₀.address x) = macroWord m x := fun x hx' => by
      rw [Macro.address_withCross,m.word_withCross_lt _ _ (m.address_lt wf x hx')]
      rfl
    have gWord : macroWord (T.passStep m s σ fs ℓ ax bx hx g B B' e₀) g = [(T.L.strand s,false)] := by
      rw [fresh_word g (m₀.address ℓ) (by simp [bundlePassFresh]) (fun h => absurd h (freshNew g (by simp))),
        addrWord ℓ (regionIn ℓ (by simp [portList,cornerNode]))]
      exact cw.1 ℓ (linkEnd_mem rx Lx)
    have crossIn : ∀ e ∈ (pathCrossings fs).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
      intro e he
      have : e ∈ fs.flatMap leafOld := (pathCrossings_perm fs).subset he
      obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp this
      exact ribIn e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
    have BWord : ∀ y ∈ [B,B'], macroWord (T.passStep m s σ fs ℓ ax bx hx g B B' e₀) y =
        crossWord (macroWord m) (pathCrossings fs) := by
      intro y hy
      rw [fresh_word y w (by simp at hy; rcases hy with rfl | rfl <;> simp [bundlePassFresh])
        (fun h => absurd h (freshNew y (by simp at hy ⊢; tauto))),m.word_crossAt wf _ crossIn]
    have based := leafOld_based T m fs shapes inputsBased
    have crossBased : PathChain T.letterPath 1 (crossWord (macroWord m) (pathCrossings fs)) :=
      pathChain_crossWord T.letterPath _ _ fun e he => (based e ((pathCrossings_perm fs).subset he)).1
    have crossOld : ∀ a ∈ crossWord (macroWord m) (pathCrossings fs), a.1 ∈ T.oldLetters :=
      old_crossWord T.oldLetters _ _ fun e he => (based e ((pathCrossings_perm fs).subset he)).2
    simp only [passOpt,passExtra,passStrip,passLinks,passIn,hfs,↓reduceIte]
    refine ⟨v,wf₁,?_,keep,?_,?_,?_,?_,?_⟩
    · refine nodes₁.trans ?_
      rw [linkEnd_append_single]
      unfold bundlePassNodes
      rw [List.perm_iff_count]; intro x
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
    · intro e he
      unfold passStep at he
      rcases Macro.names_replaceRegion_sub _ _ _ _ _ e he with h | h
      · exact Or.inl h
      · rw [freshNames] at h
        rcases List.mem_append.mp h with h | h
        · exact Or.inr (List.mem_append_left _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · simp
          rcases List.mem_cons.mp h with rfl | h
          · simp
          rcases List.mem_cons.mp h with rfl | h
          · simp
          · exact Or.inl (ribIn e (Isub e h))
    · refine ⟨fun e he => ?_,fun l hl => ?_⟩
      · rw [linkLegs_append_single] at he
        rcases List.mem_append.mp he with he | he
        · rw [(keep e (legsIn e (List.mem_append_left _ he)) (chainOut e (List.mem_append_left _ he))).2]
          exact cw.1 e he
        · rw [List.mem_singleton] at he; subst he; exact gWord
      · rcases List.mem_append.mp hl with hl | hl
        · have y₁ : l.1 ∈ chainYs Lx := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
          have y₂ : l.2.1 ∈ chainYs Lx := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
          rw [(keep _ (legsIn _ (List.mem_append_right _ y₁)) (chainOut _ (List.mem_append_right _ y₁))).2,
            (keep _ (legsIn _ (List.mem_append_right _ y₂)) (chainOut _ (List.mem_append_right _ y₂))).2]
          exact cw.2 l hl
        · rw [List.mem_singleton] at hl
          subst hl
          simp only
          rw [BWord B' (by simp),BWord B (by simp)]
          exact ⟨rfl,crossOld,crossBased⟩
    · rw [fresh_word hx (m₀.address hx) (by simp [bundlePassFresh,hI]) (fun _ => List.mem_cons_self),
        addrWord hx (ribIn hx List.mem_cons_self)]
      exact whx
    · simp [passStep,Macro.replaceRegion,Macro.withCross,Macro.extendWords]
    · intro a ha
      simp only [passStep,Macro.replaceRegion]
      exact m.word_withCross_lt _ a ha

/-- A list with no repeats has no member occurring twice. -/
theorem nodup_two {L : List ℕ} (nd : L.Nodup) (a : ℕ) (h : 2 ≤ L.count a) : False := by
  have := List.nodup_iff_count_le_one.mp nd a; omega

/-- The ribbons of a COPY node with the chain of strips on one of its legs are ribbons of the drawing. -/
theorem stemNames (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (others : List ℕ) (links : List StripLink)
    (sub : (copyNode T.L (root :: others) :: linkNodes (T.strip s) root links).Subperm m.2.2) :
    ∀ e ∈ others ++ (linkLegs root links ++ chainYs links), e ∈ m.2.1.map Prod.fst := by
  intro e he
  have copyIn : ∀ x ∈ root :: others, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m.portList_mem wf sub (x := x) (by
      simp only [portList_cons,copyNode,List.map_map]
      rcases List.mem_cons.mp hx with h | h
      · simp [h]
      · simp [h])
  have subR : (linkNodes (T.strip s) root links).Subperm m.2.2 := (List.sublist_cons_self _ _).subperm.trans sub
  rcases List.mem_append.mp he with h | h
  · exact copyIn e (List.mem_cons_of_mem _ h)
  · by_cases hl : links = []
    · subst hl
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at h
      subst h; exact copyIn _ List.mem_cons_self
    · rcases List.mem_append.mp h with h | h
      · exact m.portList_mem wf subR (linkLegs_mem_portList _ _ _ hl e h)
      · exact m.portList_mem wf subR ((linkNodes_portList (T.strip s) root links).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ h)))

/-- **The connection writer** (Section 14). -/
def connectWrite (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) : Macro :=
  T.clearFuse (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) s rx Ox (passLinks fs Lx g B B')
    (passIn fs ax hx) bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀

/-- **The optional corner pass keeps the drawing plane** (Section 14). -/
theorem passOpt_isPlanar (m : Macro) (wf : m.WellFormed)
    (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (flags : ∀ f ∈ fs, ∀ l ∈ f.links, l.2.2.2 = true)
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g, B, B'], x ∉ m.2.1.map Prod.fst)
    (ndPass : ((fs.flatMap leafOld).map σ ++ [g, B, B']).Nodup)
    (planar : m.toMap.IsPlanar) : (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).toMap.IsPlanar := by
  unfold passOpt
  split_ifs with hfs
  · exact planar
  refine Macro.isPlanar_passRegion T m _ wf s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)) X hn ?_ hfs
    pathOld ndOld flags ℓOld aOld freshNew ndPass planar
  exact (Macro.replaceRegion_nodes (m.withCross (pathCrossings fs)) _ _ _ _ X hn).trans List.perm_append_comm

/-- **The hypotheses of the connection of a degree-two move** (Lemma 14.8, those of `connect_spec_full`): the
corner of `x` with the leaves of the host path, the COPY nodes and strips of the two stems and the corner of `x'` among
the nodes, the host path with distinct ribbons, the shapes, outgoing host words and based inputs of its leaves, the
words of the host ribbons, the chains and the other legs, the legs and `Y` ribbons distinct and apart, the fresh names
and the empty word. -/
structure ConnectHyps (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ) (σ : ℕ → ℕ)
    (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex) : Prop where
  wf : m.WellFormed
  hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++
    ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
      ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X₀))))
  path : HostPath hx fs bx
  ndPath : (hx :: fs.flatMap leafRibbons).Nodup
  shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f
  hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)]
  inputsBased : ∀ f ∈ fs, PathChain T.letterPath 1 (macroWord m f.input)
  wax : macroWord m ax = [(T.L.host,false)]
  whx : macroWord m hx = [(T.L.host,false)]
  wbx : macroWord m bx = [(T.L.host,false)]
  whx' : macroWord m hx' = [(T.L.host,false)]
  cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx
  cwx' : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx' Lx'
  wOx : ∀ o ∈ Ox, macroWord m o = [(T.L.strand s,false)]
  wOx' : ∀ o ∈ Ox', macroWord m o = [(T.L.strand s,false)]
  ndx : (Ox ++ (linkLegs rx Lx ++ chainYs Lx)).Nodup
  ndx' : (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')).Nodup
  phys : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hx'])).Nodup
  ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lx',
    y ∉ Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ hx :: pathInternal fs
  fresh : ((fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
    (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup
  freshOut : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
    (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))), x ∉ m.2.1.map Prod.fst
  txne : tx ≠ []
  txO : tx.map (·.1) = Ox
  txOut : chainOut Bx tx = Bx'
  txne' : tx' ≠ []
  txO' : tx'.map (·.1) = Ox'
  txOut' : chainOut By tx' = By'
  empty : m.1.word e₀ = []
  helen : e₀ < m.1.length

/-- **The corner pass prepares the clearing and fusion** (Section 14): after the optional corner pass of `x` the
hypotheses of the clearing and fusion hold, the stem of `x` carrying the strip of the pass and its corner reading the
host ribbon `passIn`; the pass keeps the value, a plane drawing stays plane, and the leg and the incoming host ribbon of
the corner of `x` are not ribbons of the path. -/
theorem connect_clearFuseHyps (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (H : T.ConnectHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) ∧
      (m.toMap.IsPlanar → (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).toMap.IsPlanar) ∧
      (linkEnd rx Lx ∉ hx :: fs.flatMap leafRibbons ∧ ax ∉ hx :: fs.flatMap leafRibbons) ∧
      T.ClearFuseHyps (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) s rx Ox (passLinks fs Lx g B B')
        (passIn fs ax hx) bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀ (X₀ ++ T.passExtra m σ fs ax hx B B' e₀) := by
  obtain ⟨wf,hn,path,ndPath,shapes,hostsOld,inputsBased,wax,whx,wbx,whx',cwx,cwx',wOx,wOx',ndx,ndx',phys,ysPhys,
    fresh,freshOut,txne,txO,txOut,txne',txO',txOut',empty,helen⟩ := H
  set m₁ := T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ with hm₁
  set Lx₁ := passLinks fs Lx g B B' with hLx₁
  have subX : (copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx).Subperm m.2.2 :=
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm.trans hn.symm.subperm
  have subX' : (copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx').Subperm m.2.2 :=
    (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_right _ _)).subperm.trans
      hn.symm.subperm
  have namesX := T.stemNames m wf s rx Ox Lx subX
  have namesX' := T.stemNames m wf s rx' Ox' Lx' subX'
  have cnt : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → 1 ≤ l.count a := fun h => List.count_pos_iff.mpr h
  have PIsub : ∀ e ∈ pathInternal fs, e ∈ fs.flatMap leafRibbons := fun e he => (pathInternal_sublist fs).subset he
  have ℓmem := linkEnd_mem rx Lx
  -- the pass
  have freshPass : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst := fun x hx =>
    freshOut x (List.mem_append_left _ hx)
  have FA := List.nodup_append.mp fresh
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup := by
    have := FA.1; simpa only [List.append_assoc] using this
  have legsOut : ∀ e ∈ linkLegs rx Lx, e ∉ hx :: fs.flatMap leafRibbons := by
    intro e he h
    refine nodup_two phys e ?_
    have := cnt he; have := cnt h
    simp only [List.count_append,List.count_cons] at this ⊢; omega
  have axOut : ax ∉ hx :: fs.flatMap leafRibbons := by
    intro h
    refine nodup_two phys ax ?_
    have := cnt h
    simp only [List.count_append,List.count_cons,beq_self_eq_true,↓reduceIte] at this ⊢; omega
  have ysOutPI : ∀ y ∈ chainYs Lx ++ chainYs Lx', y ∉ hx :: pathInternal fs := fun y hy h =>
    ysPhys y hy (List.mem_append_right _ h)
  have legsYs : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∉ hx :: pathInternal fs := by
    intro e he h
    rcases List.mem_append.mp he with he | he
    · refine legsOut e he ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (PIsub e h)
    · exact ysOutPI e (List.mem_append_left _ he) h
  have P := T.passOpt_spec m wf s σ fs rx Lx ax hx bx g B B' e₀ _ hn path ndPath shapes hostsOld inputsBased whx wax
    (legsOut _ ℓmem) axOut freshPass ndPass cwx (fun e he => namesX e (List.mem_append_right _ he)) legsYs empty helen
    mates
  obtain ⟨v₁,wf₁,nodes₁,keep₁,names₁,cw₁,wcin₁,len₁,word₁⟩ := P
  -- kept ribbons
  have physOut : ∀ e ∈ Ox ++ linkLegs rx' Lx' ++ Ox' ++ [hx'], e ∉ hx :: pathInternal fs := by
    intro e he h
    refine nodup_two phys e ?_
    have h' : e ∈ hx :: fs.flatMap leafRibbons := by
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (PIsub e h)
    have c₀ := cnt h'
    simp only [List.count_cons] at c₀
    simp only [List.mem_append,List.mem_singleton] at he
    rcases he with ((he | he) | he) | he
    · have c₁ := cnt he; simp only [List.count_append,List.count_cons] at c₁ ⊢; omega
    · have c₁ := cnt he; simp only [List.count_append,List.count_cons] at c₁ ⊢; omega
    · have c₁ := cnt he; simp only [List.count_append,List.count_cons] at c₁ ⊢; omega
    · subst he; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte] at c₀ ⊢
      omega
  have keepOK : ∀ e ∈ m.2.1.map Prod.fst, e ∉ hx :: pathInternal fs → macroWord m₁ e = macroWord m e :=
    fun e he h => (keep₁ e he h).2
  have Ox'In : ∀ o ∈ Ox', o ∈ m.2.1.map Prod.fst := fun o ho => namesX' o (List.mem_append_left _ ho)
  have legs'In : ∀ e ∈ linkLegs rx' Lx', e ∈ m.2.1.map Prod.fst := fun e he =>
    namesX' e (List.mem_append_right _ (List.mem_append_left _ he))
  have ys'In : ∀ e ∈ chainYs Lx', e ∈ m.2.1.map Prod.fst := fun e he =>
    namesX' e (List.mem_append_right _ (List.mem_append_right _ he))
  have cwx'₁ : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand s) rx' Lx' := by
    refine ⟨fun e he => by rw [keepOK e (legs'In e he) (physOut e (by simp [he]))]; exact cwx'.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs Lx' := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs Lx' := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [keepOK _ (ys'In _ y₁) (ysOutPI _ (List.mem_append_right _ y₁)),
      keepOK _ (ys'In _ y₂) (ysOutPI _ (List.mem_append_right _ y₂))]
    exact cwx'.2 l hl
  have wbx₁ : macroWord m₁ bx = [(T.L.host,false)] := by
    by_cases hfs : fs = []
    · simp only [hm₁,passOpt,hfs,↓reduceIte]; exact wbx
    · have perm := leafRibbons_perm fs hx hfs
      rw [pathFinish_of_hostPath fs hx bx path] at perm
      have nd' := (List.nodup_cons.mp ndPath)
      have bxIn : bx ∈ fs.flatMap leafRibbons := perm.symm.subset List.mem_cons_self
      have ndP := perm.nodup_iff.mp nd'.2
      have bxOut : bx ∉ hx :: pathInternal fs := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact nd'.1 (h ▸ bxIn)
        · exact (List.nodup_cons.mp ndP).1 (List.mem_append_left _ h)
      rw [keepOK bx (by
        have := wf.ports; exact (m.portList_mem wf (R := [cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'])
          (List.singleton_sublist.mpr (hn.symm.subset (by simp))).subperm (by simp [portList,cornerNode]))) bxOut]
      exact wbx
  have hx'In : hx' ∈ m.2.1.map Prod.fst := m.portList_mem wf (R := [cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'])
    (List.singleton_sublist.mpr (hn.symm.subset (by simp))).subperm (by simp [portList,cornerNode])
  have whx'₁ : macroWord m₁ hx' = [(T.L.host,false)] := by
    rw [keepOK hx' hx'In (physOut hx' (by simp))]; exact whx'
  have hn₁ : m₁.2.2.Perm ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx₁) ++
      ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx Lx₁) (passIn fs ax hx) bx,
          cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ (X₀ ++ T.passExtra m σ fs ax hx B B' e₀)))) := by
    refine nodes₁.trans ?_
    rw [hLx₁,linkNodes_passLinks]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append]
    omega
  -- the fresh ribbons of the pass are not ribbons of the stems
  have gBB'out : ∀ x ∈ [g,B,B'], x ∉ m.2.1.map Prod.fst := fun x hx => freshPass x (List.mem_append_right _ hx)
  have ndGBB : [g,B,B'].Nodup := (List.nodup_append.mp ndPass).2.1
  have ndx₁ : (Ox ++ (linkLegs rx Lx₁ ++ chainYs Lx₁)).Nodup := by
    by_cases hfs : fs = []
    · simp only [hLx₁,passLinks,hfs,↓reduceIte]; exact ndx
    · simp only [hLx₁,passLinks,hfs,↓reduceIte,linkLegs_append_single,chainYs,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      have p : (Ox ++ (linkLegs rx Lx ++ [g] ++ (chainYs Lx ++ [B,B']))).Perm
          ((Ox ++ (linkLegs rx Lx ++ chainYs Lx)) ++ [g,B,B']) := by
        rw [List.perm_iff_count]; intro v
        simp only [chainYs,List.count_append,List.count_cons,List.count_nil]; omega
      refine p.nodup_iff.mpr (List.nodup_append.mpr ⟨ndx,ndGBB,fun a ha b hb e => gBB'out b hb (e ▸ namesX a ha)⟩)
  have hxIn : hx ∈ m.2.1.map Prod.fst := m.portList_mem wf (R := [cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx])
    (List.singleton_sublist.mpr (hn.symm.subset (by simp))).subperm (by simp [portList,cornerNode])
  have bxIn : bx ∈ m.2.1.map Prod.fst := m.portList_mem wf (R := [cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'])
    (List.singleton_sublist.mpr (hn.symm.subset (by simp))).subperm (by simp [portList,cornerNode])
  have phys₁ : (Ox ++ linkLegs rx Lx₁ ++ (Ox' ++ linkLegs rx' Lx') ++ [bx,passIn fs ax hx,hx']).Nodup := by
    by_cases hfs : fs = []
    · subst hfs
      have pathEq : bx = hx := path
      subst pathEq
      simp only [hLx₁,passLinks,passIn,↓reduceIte]
      refine (List.Perm.nodup_iff ?_).mp phys
      rw [List.perm_iff_count]; intro v
      simp only [List.flatMap_nil,List.count_append,List.count_cons,List.count_nil,List.nil_append]; omega
    · simp only [hLx₁,passLinks,passIn,hfs,↓reduceIte,linkLegs_append_single]
      have perm := leafRibbons_perm fs hx hfs
      rw [pathFinish_of_hostPath fs hx bx path] at perm
      have bxLR : bx ∈ fs.flatMap leafRibbons := perm.symm.subset List.mem_cons_self
      have subl : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ [hx,bx,hx']).Sublist
          (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hx'])) := by
        refine List.Sublist.append_left ?_ _
        refine List.Sublist.cons _ (List.Sublist.cons_cons _ ?_)
        exact (List.singleton_sublist.mpr bxLR).append (List.Sublist.refl [hx'])
      have ndS := phys.sublist subl
      have p : (Ox ++ (linkLegs rx Lx ++ [g]) ++ (Ox' ++ linkLegs rx' Lx') ++ [bx,hx,hx']).Perm
          ((Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ [hx,bx,hx']) ++ [g]) := by
        rw [List.perm_iff_count]; intro v
        simp only [List.count_append,List.count_cons,List.count_nil]; omega
      refine p.nodup_iff.mpr (List.nodup_append.mpr ⟨ndS,List.nodup_singleton _,fun a ha b hb e => ?_⟩)
      rw [List.mem_singleton] at hb
      subst hb
      subst e
      refine gBB'out a (by simp) ?_
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with (((h | h) | (h | h)) | (h | h | h))
      · exact namesX a (List.mem_append_left _ h)
      · exact namesX a (List.mem_append_right _ (List.mem_append_left _ h))
      · exact Ox'In a h
      · exact legs'In a h
      · exact h ▸ hxIn
      · exact h ▸ bxIn
      · exact h ▸ hx'In
  have ysOut₁ : ∀ y ∈ chainYs Lx', y ∉ linkLegs rx Lx₁ := by
    intro y hy h
    by_cases hfs : fs = []
    · simp only [hLx₁,passLinks,hfs,↓reduceIte] at h
      exact ysPhys y (List.mem_append_right _ hy) (by simp [h])
    · simp only [hLx₁,passLinks,hfs,↓reduceIte,linkLegs_append_single,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · exact ysPhys y (List.mem_append_right _ hy) (by simp [h])
      · exact gBB'out _ (by simp) (ys'In _ hy)
  have Ox₁ : ∀ o ∈ Ox, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rw [keepOK o (namesX o (List.mem_append_left _ ho)) (physOut o (by simp [ho]))]; exact wOx o ho
  have Ox'₁ : ∀ o ∈ Ox', macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rw [keepOK o (Ox'In o ho) (physOut o (by simp [ho]))]; exact wOx' o ho
  have freshC : ∀ x ∈ Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
      (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')),
      x ∉ m₁.2.1.map Prod.fst := by
    intro x hx h
    rcases names₁ x h with h | h
    · exact freshOut x (List.mem_append_right _ hx) h
    · exact FA.2.2 x h x hx rfl
  refine ⟨v₁,fun pl => T.passOpt_isPlanar m wf s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ _ hn path ndPath
    (fun f hf => (shapes f hf).flags) (legsOut _ ℓmem) axOut freshPass ndPass pl,⟨legsOut _ ℓmem,axOut⟩,
    ⟨wf₁,hn₁,ndx₁,ndx',phys₁,ysOut₁,cw₁,cwx'₁,Ox₁,Ox'₁,wcin₁,wbx₁,whx'₁,FA.2.1,freshC,txne,txO,txOut,txne',txO',
      txOut',by rw [word₁ e₀ helen]; exact empty,lt_of_lt_of_le helen len₁⟩⟩

/-- **The connection of a degree-two move** (Section 14): value, well-formedness, nodes and planarity. -/
theorem connect_spec_full (m : Macro) (wf : m.WellFormed) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink)
    (ax hx : ℕ) (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++
      ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
        ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
          ([cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X₀)))))
    (path : HostPath hx fs bx) (ndPath : (hx :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (inputsBased : ∀ f ∈ fs, PathChain T.letterPath 1 (macroWord m f.input))
    (wax : macroWord m ax = [(T.L.host,false)]) (whx : macroWord m hx = [(T.L.host,false)])
    (wbx : macroWord m bx = [(T.L.host,false)]) (whx' : macroWord m hx' = [(T.L.host,false)])
    (cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (cwx' : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx' Lx')
    (wOx : ∀ o ∈ Ox, macroWord m o = [(T.L.strand s,false)]) (wOx' : ∀ o ∈ Ox', macroWord m o = [(T.L.strand s,false)])
    (ndx : (Ox ++ (linkLegs rx Lx ++ chainYs Lx)).Nodup) (ndx' : (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')).Nodup)
    (phys : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hx'])).Nodup)
    (ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lx',
      y ∉ Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ hx :: pathInternal fs)
    (fresh : ((fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
      (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup)
    (freshOut : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
      (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))), x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ []) (txO : tx.map (·.1) = Ox) (txOut : chainOut Bx tx = Bx')
    (txne' : tx' ≠ []) (txO' : tx'.map (·.1) = Ox') (txOut' : chainOut By tx' = By')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) ∧
      (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀).WellFormed ∧
      (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀).2.2.Perm
        ((X₀ ++ T.passExtra m σ fs ax hx B B' e₀ ++
          T.clearExtra (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) s
              (passLinks fs Lx g B B') tx Bx Bx' e₀ ++
          T.clearExtra (T.clearOpt (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) s rx (passLinks fs Lx g B B')
            tx Bx Bx' e₀) s Lx' tx' By By' e₀ ++
          [copyNode T.L (linkEnd rx (passLinks fs Lx g B B') ::
              (clearOthers Lx' Ox' tx' ++ clearOthers (passLinks fs Lx g B B') Ox tx)),
            cornerNode (T.L.corner s) (linkEnd rx (passLinks fs Lx g B B')) (passIn fs ax hx) hx']).map
          (renameNode (Equiv.swap (linkEnd rx (passLinks fs Lx g B B')) (linkEnd rx' Lx')))) ∧
      (m.toMap.IsPlanar →
        (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀).toMap.IsPlanar) := by
  obtain ⟨v₁,pl₁,-,H⟩ := T.connect_clearFuseHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By'
    e₀ X₀ ⟨wf,hn,path,ndPath,shapes,hostsOld,inputsBased,wax,whx,wbx,whx',cwx,cwx',wOx,wOx',ndx,ndx',phys,ysPhys,
      fresh,freshOut,txne,txO,txOut,txne',txO',txOut',empty,helen⟩ mates
  have C := T.clearFuse_spec_full (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) H.wf s rx Ox
    (passLinks fs Lx g B B') (passIn fs ax hx) bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀
    (X₀ ++ T.passExtra m σ fs ax hx B B' e₀) H.hn H.ndx H.ndx' H.phys H.ysOut H.cwx H.cwx' H.wOx H.wOx' H.wcin H.wbx
    H.whx' H.fresh H.freshOut H.txne H.txO H.txOut H.txne' H.txO' H.txOut' H.empty H.helen mates
  exact ⟨v₁.trans C.1,C.2.1,C.2.2.1,fun pl => C.2.2.2 (pl₁ pl)⟩

end ReplayTable

end SymPlGH.Record.Direct
