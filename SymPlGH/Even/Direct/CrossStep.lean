module

public import SymPlGH.Even.Direct.StepWell
public import SymPlGH.Even.Direct.Degree.DegreeTwoWrite

/-!
# Writing the bundle word and passing a corner, as steps of a writer

See Section 14. A
writer appends to the word program the concatenated word of the crossings of a bundled strip
(`Macro.withCross`, read at `Macro.crossAt`) and then rewrites a region. Appending word nodes keeps
the value, the words of the ribbons and the well-formedness of the drawing.

* `Expr.Within.mono`, `Macro.wellFormed_extendWords`.
* `Macro.withCross`, `Macro.crossAt`, `Macro.word_crossAt`.
* `ReplayTable.passStep`: the corner of the shore `s` passes a host path with one bundled strip, its
  value, its well-formedness and its nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Extending the words keeps a drawing well formed. -/
theorem Macro.wellFormed_extendWords (m : Macro) (wf : m.WellFormed) (more : WordProgram) :
    (m.extendWords more).WellFormed := by
  have le : m.1.length ≤ (m.extendWords more).1.length := by simp [Macro.extendWords]
  exact ⟨wf.names,wf.ports,wf.twice,fun r hr => lt_of_lt_of_le (wf.addresses r hr) le,
    fun v hv recipe hr => Expr.Within.mono le (wf.recipes v hv recipe hr)⟩

/-- The drawing with the concatenated word of the crossings `ξ` appended to its word program. -/
def Macro.withCross (m : Macro) (ξ : List (ℕ × Bool)) : Macro :=
  m.extendWords (crossNodes m.address m.1.length ξ)

/-- The address of the concatenated word of `ξ` in `m.withCross ξ`. -/
def Macro.crossAt (m : Macro) (ξ : List (ℕ × Bool)) : ℕ := crossAddress m.address m.1.length ξ

/-- The address of the crossing word lies inside the extended program. -/
theorem Macro.crossAt_lt (m : Macro) (ξ : List (ℕ × Bool)) : m.crossAt ξ < (m.withCross ξ).1.length := by
  have := crossNodes_ne_nil m.address m.1.length ξ
  simp only [Macro.crossAt,crossAddress,Macro.withCross,Macro.extendWords,List.length_append]
  omega

/-- Adding a crossing word does not shorten the program. -/
theorem Macro.length_le_withCross (m : Macro) (ξ : List (ℕ × Bool)) : m.1.length ≤ (m.withCross ξ).1.length := by
  simp [Macro.withCross,Macro.extendWords]

/-- The crossing word address spells the crossing word. -/
theorem Macro.word_crossAt (m : Macro) (wf : m.WellFormed) (ξ : List (ℕ × Bool))
    (inM : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst) :
    (m.withCross ξ).1.word (m.crossAt ξ) = crossWord (macroWord m) ξ :=
  word_crossNodes (macroWord m) m.address ξ m.1 fun e he => ⟨m.address_lt wf e (inM e he),rfl⟩

/-- Adding a crossing word keeps the words of the ribbons. -/
theorem Macro.macroWord_withCross (m : Macro) (wf : m.WellFormed) (ξ : List (ℕ × Bool)) (e : ℕ)
    (he : e ∈ m.2.1.map Prod.fst) : macroWord (m.withCross ξ) e = macroWord m e :=
  macroWord_extendWords m wf _ e he

/-- Adding a crossing word keeps the ribbon addresses. -/
theorem Macro.address_withCross (m : Macro) (ξ : List (ℕ × Bool)) (e : ℕ) :
    (m.withCross ξ).address e = m.address e := rfl

/-- Adding a crossing word keeps the words at old addresses. -/
theorem Macro.word_withCross_lt (m : Macro) (ξ : List (ℕ × Bool)) (a : ℕ) (ha : a < m.1.length) :
    (m.withCross ξ).1.word a = m.1.word a :=
  WordProgram.word_append _ _ ha

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner pass as a writer step** (Section 14): the concatenated word of the crossings of the
path is appended, then the corner `(ℓ; a → h₀)` passes the path `fs` with one bundled strip. -/
def passStep (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) : Macro :=
  (m.withCross (pathCrossings fs)).replaceRegion (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
    (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
    (bundlePassFresh (m.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
      (m.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs))

/-- **The corner pass step**: its value, its well-formedness and its nodes (Section 14). -/
theorem passStep_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (wh₀ : macroWord m h₀ = [(T.L.host,false)]) (wa : macroWord m a = [(T.L.host,false)])
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (wℓ : macroWord m ℓ = [(T.L.strand s,false)]) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ e ∈ fs.flatMap leafOld, T.MatesOn (macroWord m e)) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) ∧
      (T.passStep m s σ fs ℓ a b h₀ g B B' e₀).WellFormed ∧
      (T.passStep m s σ fs ℓ a b h₀ g B B' e₀).2.2.Perm
        (X ++ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))) := by
  set m₀ := m.withCross (pathCrossings fs) with hm₀
  set w := m.crossAt (pathCrossings fs) with hw
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have sub : (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)).Subperm m₀.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have names₀ : m₀.2.1 = m.2.1 := rfl
  have regionIn : ∀ x ∈ portList (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)),
      x ∈ m.2.1.map Prod.fst := fun x hx => m₀.portList_mem wf₀ sub hx
  have ribIn : ∀ x ∈ h₀ :: fs.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    refine regionIn x ?_
    rw [portList_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [cornerNode]
    · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
      refine List.mem_append_right _ ?_
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
  have same : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₀ x = macroWord m x := fun x hx =>
    m.macroWord_withCross wf _ x hx
  have crossIn : ∀ e ∈ (pathCrossings fs).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
    intro e he
    have : e ∈ fs.flatMap leafOld := (pathCrossings_perm fs).subset he
    obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp this
    exact ribIn e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
  have hwWord : m₀.1.word w = crossWord (macroWord m₀) (pathCrossings fs) := by
    rw [m.word_crossAt wf _ crossIn,crossWord_congr _ _ _ fun e he => same e (crossIn e he)]
  have internal := cornerPath_internal_count T (T.L.corner s) ℓ a h₀ b fs pathOld fsne ndOld ℓOld aOld
  have value := T.macroDenote_bundlePass m₀ wf₀ s σ fs ℓ a b h₀ g B B' e₀ w sub internal fsne pathOld ndOld
    (fun f hf => (shapes f hf).congr T fun x hx => same x (ribIn x (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨f,hf,hx⟩))))
    (fun f hf => by
      rw [same _ (ribIn _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩)))]
      exact hostsOld f hf)
    (by rw [same _ (ribIn _ List.mem_cons_self)]; exact wh₀)
    (by rw [same a (regionIn a (by simp [portList,cornerNode]))]; exact wa) ℓOld aOld freshNew ndFresh
    (by rw [same ℓ (regionIn ℓ (by simp [portList,cornerNode]))]; exact wℓ) hwWord
    (by rw [m.word_withCross_lt _ e₀ helen]; exact empty)
    (fun e he => by
      obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      rw [same e (ribIn e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩)))]
      exact mates e he)
  refine ⟨?_,T.wellFormed_bundlePass m₀ wf₀ s σ fs ℓ a b h₀ g B B' e₀ w sub fsne pathOld ndOld ℓOld aOld freshNew
    ndFresh (m.crossAt_lt _) (lt_of_lt_of_le helen (m.length_le_withCross _)),?_⟩
  · rw [← macroDenote_extendWords T.alphabet m wf (crossNodes m.address m.1.length (pathCrossings fs))]
    exact value
  · simp only [passStep,Macro.replaceRegion]
    have := eraseAll_perm (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) hn
    rw [eraseAll_append_left] at this
    exact this.append_right _

end ReplayTable

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Replacing a region of a permutation `R ++ X` of the nodes gives a permutation of `X ++ R'`. -/
theorem Macro.replaceRegion_nodes (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (X : List MacroVertex) (hn : m.2.2.Perm (R ++ X)) : (m.replaceRegion R R' I fresh).2.2.Perm (X ++ R') := by
  simp only [Macro.replaceRegion]
  have := eraseAll_perm R hn
  rw [eraseAll_append_left] at this
  exact this.append_right _

/-- The names after replacing a region are the old names outside the interior and the fresh names. -/
theorem mem_names_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) (e : ℕ) :
    e ∈ (m.replaceRegion R R' I fresh).2.1.map Prod.fst ↔ (e ∈ m.2.1.map Prod.fst ∧ e ∉ I) ∨ e ∈ fresh.map Prod.fst := by
  simp only [Macro.replaceRegion,List.map_append,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨r,⟨hr,hI⟩,rfl⟩ | h)
    · exact Or.inl ⟨⟨r,hr,rfl⟩,hI⟩
    · exact Or.inr h
  · rintro (⟨⟨r,hr,rfl⟩,hI⟩ | h)
    · exact Or.inl ⟨r,⟨hr,hI⟩,rfl⟩
    · exact Or.inr h

/-- The letters of the concatenated word of the crossings are letters of the crossed ribbons. -/
theorem mem_crossWord (word : ℕ → Word) (ξ : List (ℕ × Bool)) (x : Letter) (hx : x ∈ crossWord word ξ) :
    ∃ p ∈ ξ, ∃ y ∈ word p.1, y.1 = x.1 := by
  simp only [crossWord,List.mem_flatMap] at hx
  obtain ⟨p,hp,hx⟩ := hx
  refine ⟨p,hp,?_⟩
  unfold portWord at hx
  split at hx
  · simp only [WordNode.dualWord,List.mem_map,List.mem_reverse] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,hy,rfl⟩
  · exact ⟨x,hx,rfl⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The end of a nonempty link chain is one of its next legs. -/
theorem linkEnd_mem_tail : ∀ (prev : ℕ) (links : List StripLink), links ≠ [] →
    linkEnd prev links ∈ links.map (·.2.2.1)
  | _, [], ne => absurd rfl ne
  | _, [(_,_,next,_)], _ => by simp [linkEnd]
  | _, (_,_,next,_) :: l :: rest, _ => List.mem_cons_of_mem _ (linkEnd_mem_tail next (l :: rest) (List.cons_ne_nil _ _))

/-- The leg ribbons of a nonempty chain are ports of its strips. -/
theorem linkLegs_mem_portList (label : ℕ) (prev : ℕ) (links : List StripLink) (ne : links ≠ []) :
    ∀ x ∈ linkLegs prev links, x ∈ portList (linkNodes label prev links) := by
  intro x hx
  refine (linkNodes_portList label prev links).symm.subset ?_
  rw [linkLegs_eq_cons_tail] at hx
  rcases List.mem_cons.mp hx with rfl | h
  · refine List.mem_append_left _ ?_
    rw [linkLegs_eq_cons_tail,linkLegs_tail_map]
    obtain ⟨l,rest,rfl⟩ := List.exists_cons_of_ne_nil ne
    simp
  · exact List.mem_append_right _ (List.mem_append_left _ h)

/-- The bundled chain of a stem, before it is moved through the COPY node. -/
def bundleChainStep (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) : Macro :=
  (m.withCross (chainCross links)).replaceRegion (linkNodes (T.strip s) root links)
    [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
      stripNode (T.strip s) root B B' (linkEnd root links),
      unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]
    (linkLegs root links).tail.dropLast [(B,m.crossAt (chainCross links)),(B',m.crossAt (chainCross links))]

/-- **The clearing of a stem as a writer step** (Section 14): the concatenated word of the
chain is appended, the chain becomes one bundled strip, which is moved through the COPY node onto its
other legs along `ts`. -/
def clearStep (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    Macro :=
  (T.bundleChainStep m s root links B B' e₀).replaceRegion
    [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) (linkEnd root links)]
    (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root]
    (moveStripFresh (T.bundleChainStep m s root links B B' e₀) root B ts)

/-- **The clearing step**: its value, its well-formedness and its nodes (Section 14). -/
theorem clearStep_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (ne : links ≠ []) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ others, macroWord m o = [(T.L.strand s,false)])
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord m l.1))
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.clearStep m s root links ts B B' e₀) ∧
      (T.clearStep m s root links ts B B' e₀).WellFormed ∧
      (T.clearStep m s root links ts B B' e₀).2.2.Perm
        (X ++ ([bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
          unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] ++
          (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts))) := by
  set m₀ := m.withCross (chainCross links) with hm₀
  set w := m.crossAt (chainCross links) with hw
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have sub : (copyNode T.L (root :: others) :: linkNodes (T.strip s) root links).Subperm m₀.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have subR : (linkNodes (T.strip s) root links).Subperm m₀.2.2 := (List.sublist_cons_self _ _).subperm.trans sub
  have chainIn : ∀ x ∈ linkLegs root links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR (linkLegs_mem_portList _ _ _ ne x hx)
  have ysIn : ∀ x ∈ chainYs links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR ((linkNodes_portList (T.strip s) root links).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hx)))
  have same : ∀ x ∈ m.2.1.map Prod.fst, macroWord m₀ x = macroWord m x := fun x hx =>
    m.macroWord_withCross wf _ x hx
  have lY : ∀ l ∈ links, l.1 ∈ chainYs links ∧ l.2.1 ∈ chainYs links := fun l hl =>
    ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,List.mem_flatMap.mpr ⟨l,hl,by simp⟩⟩
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact ysIn _ (lY l hl).1
    · exact ysIn _ (lY l hl).2
  have hwWord : m₀.1.word w = crossWord (macroWord m₀) (chainCross links) := by
    rw [m.word_crossAt wf _ crossIn,crossWord_congr _ _ _ fun e he => same e (crossIn e he)]
  have oldV : ∀ x ∈ m₀.1.word w, x.1 ∈ T.oldLetters := by
    intro x hx
    rw [m.word_crossAt wf _ crossIn] at hx
    obtain ⟨p,hp,y,hy,hyx⟩ := mem_crossWord _ _ x hx
    simp only [chainCross,List.mem_map] at hp
    obtain ⟨l,hl,rfl⟩ := hp
    rw [← hyx]
    have c := cw.2 l hl
    rcases linkOuter_mem l with h | h <;> simp only [h] at hy
    · exact c.2.1 y hy
    · rw [c.1] at hy; exact c.2.1 y hy
  have cw₀ : ChainWords (macroWord m₀) T.oldLetters T.letterPath (T.L.strand s) root links :=
    ⟨fun e he => by rw [same e (chainIn e he)]; exact cw.1 e he,fun l hl => by
      rw [same _ (ysIn _ (lY l hl).1),same _ (ysIn _ (lY l hl).2)]; exact cw.2 l hl⟩
  have copyIn : ∀ x ∈ root :: others, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ sub (x := x) (by
      simp only [portList_cons,copyNode,List.map_map]
      rcases List.mem_cons.mp hx with h | h
      · simp [h]
      · simp [h])
  have empty₀ : m₀.1.word e₀ = [] := by rw [m.word_withCross_lt _ e₀ helen]; exact empty
  have helen₀ : e₀ < m₀.1.length := lt_of_lt_of_le helen (m.length_le_withCross _)
  have value := T.macroDenote_clearStem m₀ wf₀ s root others links ne sub nd cw₀
    (fun o ho => by rw [same o (copyIn o (List.mem_cons_of_mem _ ho))]; exact wOthers o ho) B B' e₀ w BNew B'New BB'
    hwWord (m.crossAt_lt _) empty₀ helen₀
    (fun l hl => by rw [same _ (ysIn _ (lY l hl).1)]; exact mates l hl) oldV ts tsne tsOthers tsOut tsFresh ndts
  -- the bundled drawing
  obtain ⟨ndO,ndC,-⟩ := List.nodup_append.mp nd
  have disOC := nodup_append_disj nd
  set m₁ := T.bundleChainStep m s root links B B' e₀ with hm₁
  have wf₁ : m₁.WellFormed :=
    T.wellFormed_chainBundle m₀ wf₀ s root B B' e₀ w links ne subR ndC BNew B'New BB' (m.crossAt_lt _) helen₀
  set L := linkLegs root links with hL
  set I := L.tail.dropLast with hI
  set ℓ := linkEnd root links with hℓ
  obtain ⟨ndL,ndY,-⟩ := List.nodup_append.mp ndC
  have Ltail : L = root :: L.tail := linkLegs_eq_cons_tail root links
  have tailNe : L.tail ≠ [] := by rw [hL,linkLegs_tail_map]; simpa using ne
  have tailEq : L.tail = I ++ [ℓ] := by
    have e := linkEnd_getLastD root links
    rw [← hL,Ltail,List.getLastD_cons] at e
    obtain ⟨g₀,gs₀,eq⟩ := List.exists_cons_of_ne_nil tailNe
    rw [hI,hℓ,e,eq]
    exact cons_eq_dropLast_getLastD g₀ gs₀ root
  have Lfull : L = root :: (I ++ [ℓ]) := by rw [Ltail,tailEq]
  have ndL' := ndL
  rw [Lfull] at ndL'
  have rootI : root ∉ I := fun h => (List.nodup_cons.mp ndL').1 (List.mem_append_left _ h)
  have rootℓ : root ≠ ℓ := fun h => (List.nodup_cons.mp ndL').1 (by rw [h]; simp)
  have rootN := chainIn root (by rw [Lfull]; exact List.mem_cons_self)
  have ℓN := chainIn ℓ (by rw [Lfull]; simp)
  have names₁ : m₁.2.1.map Prod.fst = (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) ++ [B,B'] := by
    simp [hm₁,bundleChainStep,Macro.replaceRegion,Macro.withCross,Macro.extendWords,List.filter_map,
      Function.comp_def,hI,hL]
  have hn₀ : m₀.2.2.Perm (linkNodes (T.strip s) root links ++ (copyNode T.L (root :: others) :: X)) := by
    refine hn.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons]
    omega
  have nodes₁ := Macro.replaceRegion_nodes m₀ _ [bundleNode e₀ w B' (chainCross links),
      stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) (chainCross links)] I
      [(B,w),(B',w)] _ hn₀
  have outs := chainOuts_eq B ts tsne
  rw [tsOut] at outs
  have namesPerm : (root :: ℓ :: B :: chainNames ts).Perm
      (root :: ℓ :: B :: (others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B']))) := by
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
    refine (chainNames_perm ts).trans ?_
    rw [tsOthers,outs,List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  have othersN : ∀ o ∈ others, o ∈ m.2.1.map Prod.fst := fun o ho => copyIn o (List.mem_cons_of_mem _ ho)
  have distinct : (root :: ℓ :: B :: chainNames ts).Nodup := by
    refine namesPerm.nodup_iff.mpr ?_
    have freshN : ∀ x ∈ (ts.map (·.2.1) ++ chainMiddles ts), x ∉ m.2.1.map Prod.fst := fun x hx => (tsFresh x hx).1
    have avoid : ∀ y ∈ m.2.1.map Prod.fst, y ∉ (ts.map (·.2.1) ++ chainMiddles ts) ++ [B'] := by
      intro y hy h
      rcases List.mem_append.mp h with h | h
      · exact freshN _ h hy
      · rw [List.mem_singleton] at h
        exact B'New (h ▸ hy)
    have rootOthers : root ∉ others := fun h => disOC h (List.mem_append_left _ (by rw [Lfull]; exact List.mem_cons_self)) rfl
    have ℓOthers : ℓ ∉ others := fun h => disOC h (List.mem_append_left _ (by rw [Lfull]; simp)) rfl
    have tailNd : (others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B'])).Nodup := by
      refine List.nodup_append.mpr ⟨ndO,List.nodup_append.mpr ⟨ndts,List.nodup_singleton _,?_⟩,?_⟩
      · intro x hx y hy e
        rw [List.mem_singleton] at hy
        subst e; subst hy
        exact (tsFresh _ hx).2.2 rfl
      · intro x hx y hy e
        subst e
        exact avoid x (othersN _ hx) hy
    have notTail : ∀ y ∈ m.2.1.map Prod.fst, y ∉ others → y ∉ others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B']) :=
      fun y hy ho h => by
        rcases List.mem_append.mp h with h | h
        · exact ho h
        · exact avoid y hy h
    have BTail : B ∉ others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B']) := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact BNew (othersN _ h)
      · rcases List.mem_append.mp h with h | h
        · exact (tsFresh _ h).2.1 rfl
        · rw [List.mem_singleton] at h
          exact BB' h
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨BTail,tailNd⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact rootℓ h
      rcases List.mem_cons.mp h with h | h
      · exact BNew (h ▸ rootN)
      exact notTail root rootN rootOthers h
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact BNew (h ▸ ℓN)
      exact notTail ℓ ℓN ℓOthers h
  have hn₁ : m₁.2.2.Perm ([copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ] ++
      (X ++ [bundleNode e₀ w B' (chainCross links),unbundleNode e₀ w B (chainPartner links) (chainCross links)])) := by
    refine nodes₁.trans ?_
    rw [tsOthers,tsOut,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have sub₁ : [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ].Subperm m₁.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn₁.symm.subperm
  refine ⟨?_,?_,?_⟩
  · rw [← macroDenote_extendWords T.alphabet m wf (crossNodes m.address m.1.length (chainCross links))]
    exact value
  · refine T.wellFormed_moveStrip m₁ wf₁ s root ℓ B ts tsne sub₁ distinct ?_ ndts ?_ ?_
    · intro x hx h₁
      rw [names₁] at h₁
      rcases List.mem_append.mp h₁ with h | h
      · exact (tsFresh x hx).1 (List.mem_filter.mp h).1
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact (tsFresh _ hx).2.1 rfl
        · exact (tsFresh _ hx).2.2 rfl
    · rw [names₁]; exact List.mem_append_left _ (List.mem_filter.mpr ⟨rootN,by simpa using rootI⟩)
    · rw [names₁]; simp
  · refine (Macro.replaceRegion_nodes m₁ _ _ _ _ _ hn₁).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.refl _

end ReplayTable

end SymPlGH.Record.Direct
