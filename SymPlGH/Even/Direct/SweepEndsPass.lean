module

public import SymPlGH.Even.Direct.Bigon.BigonSweepCorePass

/-!
# A sweep whose two ends are given by their nodes, and a pass over the rest of the interval

See Lemma 14.9. A state of a sweep is read here with both of its ends given only
by their nodes `EN`: their ports are the named ribbons `ENames`, the other legs `EOthers` of their COPY nodes, the
ribbon `uOut` written by the first corner and the ribbon `vIn` read by the second (`SweepEnds`). Between them lies the
host interval `fs`. When the first leaf `f` of the interval passes the rest of it (`passStep`), the value is kept and
the
drawing is again such a state with the same ends, on the renamed rest followed by `f`, and the words of the named
ribbons and of the other legs of the ends are kept (`sweepEnds_pass_next`). The pass is local to the interval, so the
ends play no part in it; this is the pass of `sweepCore_pass_next` with the first end read as nodes as well.

* `ReplayTable.SweepEnds`, `SweepEnds.portNames`, `SweepEnds.namesIn`, `SweepEnds.othersIn`.
* `sweepEnds_pass_data`, `sweepEnds_pass_value`, `sweepEnds_pass_nodes`, `sweepEnds_pass_words`,
  `sweepEnds_pass_names`, `sweepEnds_pass_next`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state of a sweep with both ends given by their nodes** (Lemma 14.9): the drawing holds the nodes `EN` of the
two ends, the host interval `fs` from the ribbon `uOut` written by the first corner to the ribbon `vIn` read by the
second, and other nodes `X`; the named ribbons of the ends, `uOut` and the ribbons of the leaves are distinct, the other
legs of the COPY nodes of the ends are apart from them, every name is below the base or was written by an earlier step,
and `e₀` is an empty word. -/
structure SweepEnds (m : Macro) (EN : List MacroVertex) (ENames EOthers : List ℕ) (uOut vIn : ℕ)
    (fs : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex) : Prop where
  wf : m.WellFormed
  nodes : m.2.2.Perm (EN ++ fs.flatMap (FringeLeaf.nodes T) ++ X)
  path : HostPath uOut fs vIn
  hosts : ∀ e ∈ [uOut,vIn], macroWord m e = [(T.L.host,false)]
  leafHosts : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)]
  leaves : ∀ f ∈ fs, T.LeafShape (macroWord m) f ∧ PathChain T.letterPath 1 (macroWord m f.input)
  nd : (ENames ++ (uOut :: fs.flatMap leafRibbons)).Nodup
  others : ∀ o ∈ EOthers, o ∉ ENames ++ (uOut :: fs.flatMap leafRibbons)
  fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j
  empty : m.1.word e₀ = [] ∧ e₀ < m.1.length
  eports : ∀ x ∈ portList EN, x ∈ ENames ∨ x ∈ EOthers ∨ x = uOut ∨ x = vIn
  enames : ∀ x ∈ ENames ++ EOthers, x ∈ portList EN
  uOutIn : uOut ∈ portList EN

/-- The ports of the nodes of a state are ribbons of the drawing. -/
theorem SweepEnds.portNames {m : Macro} {EN : List MacroVertex} {ENames EOthers : List ℕ} {uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepEnds m EN ENames EOthers uOut vIn fs base e₀ k X) :
    ∀ x ∈ portList (EN ++ fs.flatMap (FringeLeaf.nodes T) ++ X), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact St.wf.ports v (St.nodes.symm.subset hv) p hp'

/-- The named ribbons of a state are ribbons of the drawing. -/
theorem SweepEnds.namesIn {m : Macro} {EN : List MacroVertex} {ENames EOthers : List ℕ} {uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepEnds m EN ENames EOthers uOut vIn fs base e₀ k X) :
    ∀ x ∈ ENames ++ (uOut :: fs.flatMap leafRibbons), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  refine St.portNames T x ?_
  rw [portList_append,portList_append]
  simp only [List.mem_append]
  rcases List.mem_append.mp hx with h | h
  · exact Or.inl (Or.inl (St.enames x (List.mem_append_left _ h)))
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (Or.inl St.uOutIn)
    · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp h
      left; right
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩

/-- The other legs of the COPY nodes of the ends are ribbons of the drawing. -/
theorem SweepEnds.othersIn {m : Macro} {EN : List MacroVertex} {ENames EOthers : List ℕ} {uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepEnds m EN ENames EOthers uOut vIn fs base e₀ k X) :
    ∀ x ∈ EOthers, x ∈ m.2.1.map Prod.fst := by
  intro x hx
  refine St.portNames T x ?_
  rw [portList_append,portList_append]
  exact List.mem_append_left _ (List.mem_append_left _ (St.enames x (List.mem_append_right _ hx)))

/-- The data of the pass of the first leaf of a state over the rest of the interval. -/
theorem sweepEnds_pass_data (m : Macro) (t : Bool) (EN : List MacroVertex) (ENames EOthers : List ℕ) (vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepEnds m EN ENames EOthers f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = t) :
    m.2.2.Perm ((cornerNode (T.L.corner t) (linkEnd f.leg f.links) f.hostIn f.hostOut ::
        rest.flatMap (FringeLeaf.nodes T)) ++ (decoderNode f.decoder f.input f.leg ::
        linkNodes (T.strip t) f.leg f.links ++ (EN ++ X))) ∧
    (f.hostOut :: rest.flatMap leafRibbons).Nodup ∧
    linkEnd f.leg f.links ∉ f.hostOut :: rest.flatMap leafRibbons ∧
    f.hostIn ∉ f.hostOut :: rest.flatMap leafRibbons ∧
    (∀ x ∈ (rest.flatMap leafOld).map (sweepPassName base k rest) ++
      [sweepName base k 3,sweepName base k 4,sweepName base k 5], x ∉ m.2.1.map Prod.fst) ∧
    ((rest.flatMap leafOld).map (sweepPassName base k rest) ++ (sweepName base k 3 :: sweepName base k 4 ::
      sweepName base k 5 :: (f.hostOut :: pathInternal rest))).Nodup := by
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have hn : m.2.2.Perm ((cornerNode (T.L.corner t) (linkEnd f.leg f.links) f.hostIn f.hostOut ::
        rest.flatMap (FringeLeaf.nodes T)) ++ (decoderNode f.decoder f.input f.leg ::
        linkNodes (T.strip t) f.leg f.links ++ (EN ++ X))) := by
    refine St.nodes.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.flatMap_cons,FringeLeaf.nodes,hf,List.count_append,List.count_cons,List.cons_append,
      List.nil_append,List.count_nil]
    omega
  have ndRest : (f.hostOut :: rest.flatMap leafRibbons).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have endMem : linkEnd f.leg f.links ∈ linkLegs f.leg f.links := linkEnd_mem _ _
  have ndL : (linkEnd f.leg f.links :: f.hostIn :: f.hostOut :: rest.flatMap leafRibbons).Nodup := by
    have h := nodup_of_count_le ndAll
      (l' := linkLegs f.leg f.links ++ (f.hostIn :: f.hostOut :: rest.flatMap leafRibbons))
      fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    obtain ⟨-,nd₂,dis⟩ := List.nodup_append.mp h
    exact List.nodup_cons.mpr ⟨fun hm => dis _ endMem _ hm rfl,nd₂⟩
  have restNames : ∀ x ∈ f.hostOut :: rest.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (by
      simp only [List.mem_append,List.mem_cons,List.flatMap_cons] at hx ⊢
      rcases hx with h | h
      · exact Or.inr (Or.inr (Or.inl (by simp [leafRibbons,h])))
      · exact Or.inr (Or.inr (Or.inr h)))
  have oldsNd : (rest.flatMap leafOld).Nodup := by
    have p := leafRibbons_perm rest f.hostOut
    by_cases ne : rest = []
    · subst ne; simp
    have h := (p ne).nodup_iff.mp (List.nodup_cons.mp ndRest).2
    exact (List.nodup_append.mp (List.nodup_cons.mp h).2).2.1
  have freshNew : ∀ x ∈ (rest.flatMap leafOld).map (sweepPassName base k rest) ++
      [sweepName base k 3,sweepName base k 4,sweepName base k 5], x ∉ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨e,-,rfl⟩ := List.mem_map.mp h; exact new _
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact new _
  refine ⟨hn,ndRest,fun h => (List.nodup_cons.mp ndL).1 (List.mem_cons_of_mem _ h),
    (List.nodup_cons.mp (List.nodup_cons.mp ndL).2).1,freshNew,?_⟩
  have ndσ : ((rest.flatMap leafOld).map (sweepPassName base k rest) ++
      [sweepName base k 3,sweepName base k 4,sweepName base k 5]).Nodup := by
    refine List.nodup_append.mpr ⟨oldsNd.map_on fun a ha b _ h => passName_injOn base k 6 _ ha h,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      all_goals first
        | exact not_false
        | (intro h; have := (sweepName_injective base h).2; omega)
    · intro a ha b hb e
      obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl <;> have := (sweepName_injective base e).2 <;> omega
  have ndI : (f.hostOut :: pathInternal rest).Nodup :=
    List.Nodup.sublist ((pathInternal_sublist rest).cons_cons _) ndRest
  have p : ((rest.flatMap leafOld).map (sweepPassName base k rest) ++ (sweepName base k 3 ::
      sweepName base k 4 :: sweepName base k 5 :: (f.hostOut :: pathInternal rest))).Perm
      (((rest.flatMap leafOld).map (sweepPassName base k rest) ++
        [sweepName base k 3,sweepName base k 4,sweepName base k 5]) ++ (f.hostOut :: pathInternal rest)) := by
    simp
  refine p.nodup_iff.mpr (List.nodup_append.mpr ⟨ndσ,ndI,fun a ha b hb e => ?_⟩)
  subst e
  have bIn : a ∈ m.2.1.map Prod.fst := by
    rcases List.mem_cons.mp hb with h | h
    · rw [h]; exact restNames _ List.mem_cons_self
    · exact restNames _ (List.mem_cons_of_mem _ ((pathInternal_sublist rest).subset h))
  exact freshNew a ha bIn

/-- The pass of the first leaf as the corner pass of `passOpt_spec`: all its conclusions, at a state. -/
theorem sweepEnds_pass_spec (m : Macro) (t : Bool) (EN : List MacroVertex) (ENames EOthers : List ℕ) (vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepEnds m EN ENames EOthers f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = t) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
      m'.2.2.Perm ((decoderNode f.decoder f.input f.leg :: linkNodes (T.strip t) f.leg f.links ++ (EN ++ X)) ++
        (T.passExtra m (sweepPassName base k rest) rest f.hostIn f.hostOut (sweepName base k 4)
          (sweepName base k 5) e₀ ++ (T.passStrip t rest (linkEnd f.leg f.links) (sweepName base k 3)
            (sweepName base k 4) (sweepName base k 5) ++
          [cornerNode (T.L.corner t) (linkEnd f.leg (passLinks rest f.links (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5))) (passIn rest f.hostIn f.hostOut) vIn]))) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ f.hostOut :: pathInternal rest →
        e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
      (∀ e ∈ m'.2.1.map Prod.fst,
        e ∈ m.2.1.map Prod.fst ∨ e ∈ (rest.flatMap leafOld).map (sweepPassName base k rest) ++
          [sweepName base k 3,sweepName base k 4,sweepName base k 5]) ∧
      ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand t) f.leg
        (passLinks rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)) ∧
      m'.1.length ≥ m.1.length ∧ (∀ a < m.1.length, m'.1.word a = m.1.word a) := by
  intro m'
  obtain ⟨fin,rpath⟩ := St.path
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ :=
    T.sweepEnds_pass_data m t EN ENames EOthers vIn f rest base e₀ k X St hf
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have fNames : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
    exact Or.inr (Or.inr (Or.inl hx)))
  have chainApart : (linkLegs f.leg f.links ++ chainYs f.links ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le ndAll fun x => by
      simp only [chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have chainOut : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∉ f.hostOut :: pathInternal rest := by
    intro e he h
    refine List.disjoint_of_nodup_append chainApart he ?_
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((pathInternal_sublist rest).subset h)
  have legsIn : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ m.2.1.map Prod.fst := fun e he => fNames e (by
    simp only [leafRibbons,List.mem_cons,List.mem_append]
    rcases List.mem_append.mp he with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  have ndσ : ((rest.flatMap leafOld).map (sweepPassName base k rest) ++
      [sweepName base k 3,sweepName base k 4,sweepName base k 5]).Nodup := by
    refine List.Nodup.sublist ?_ ndFresh
    exact List.Sublist.append_left ((((List.nil_sublist _).cons_cons _).cons_cons _).cons_cons _) _
  have cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f.leg f.links := by
    rw [← hf]; exact shape.chain
  have spec := T.passOpt_spec m St.wf t (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ hn rpath ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).2) (St.leafHosts f List.mem_cons_self)
    (St.hosts _ List.mem_cons_self) ℓOld aOld freshNew ndσ cw legsIn chainOut St.empty.1
    St.empty.2 mates
  have hm₁ : T.passOpt m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m' := by
    simp only [passOpt,ne,↓reduceIte]; rfl
  rw [hm₁] at spec
  exact ⟨spec.1,spec.2.1,spec.2.2.1,spec.2.2.2.1,spec.2.2.2.2.1,spec.2.2.2.2.2.1,spec.2.2.2.2.2.2.2.1,
    spec.2.2.2.2.2.2.2.2⟩

/-- **The first leaf passes the rest of the interval** (Lemma 14.9): the value is kept, the drawing is well formed,
and its nodes are the ends, the renamed rest followed by the passed leaf, and the other nodes with the two junctions of
the pass. -/
theorem sweepEnds_pass_nodes (m : Macro) (t : Bool) (EN : List MacroVertex) (ENames EOthers : List ℕ) (uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepEnds m EN ENames EOthers uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = t) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    m'.2.2.Perm (EN ++
      (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
        [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]).flatMap
          (FringeLeaf.nodes T) ++
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)])) := by
  intro m'
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨val,wf',nodes',-⟩ := T.sweepEnds_pass_spec m t EN ENames EOthers vIn f rest base e₀ k X St hf ne mates
  refine ⟨val,wf',nodes'.trans ?_⟩
  simp only [passExtra,passStrip,passLinks,passIn,ne,↓reduceIte,linkEnd_append_single]
  have lf : FringeLeaf.nodes T (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) =
      decoderNode f.decoder f.input f.leg :: (linkNodes (T.strip t) f.leg f.links ++
        [stripNode (T.strip t) (linkEnd f.leg f.links) (sweepName base k 4) (sweepName base k 5)
          (sweepName base k 3)] ++
        [cornerNode (T.L.corner t) (sweepName base k 3) f.hostOut vIn]) := by
    simp only [FringeLeaf.nodes,passedLeaf,passLinks,passIn,ne,↓reduceIte,hf,linkNodes_append_single,
      linkEnd_append_single,List.append_assoc]
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,lf]
  rw [List.perm_iff_count]; intro v
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega

/-- The words after the pass of the first leaf: the named ribbons and the other legs of the ends keep their words, the
host ribbons stay host ribbons, and the leaves of the new interval keep their shape. -/
theorem sweepEnds_pass_words (m : Macro) (t : Bool) (EN : List MacroVertex) (ENames EOthers : List ℕ) (uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepEnds m EN ENames EOthers uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = t) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    let fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]
    (∀ x ∈ ENames ++ EOthers, macroWord m' x = macroWord m x) ∧
    (∀ e ∈ [f.hostIn,vIn], macroWord m' e = [(T.L.host,false)]) ∧
    (∀ g ∈ fs', macroWord m' g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ fs', T.LeafShape (macroWord m') g ∧ PathChain T.letterPath 1 (macroWord m' g.input)) := by
  intro m' fs'
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ :=
    T.sweepEnds_pass_data m t EN ENames EOthers vIn f rest base e₀ k X St hf
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have fNames : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
    exact Or.inr (Or.inr (Or.inl hx)))
  obtain ⟨-,-,-,keep,-,cwProgram,-,-⟩ := T.sweepEnds_pass_spec m t EN ENames EOthers vIn f rest base e₀ k X St hf ne mates
  obtain ⟨wInt,wσ,-,-⟩ := T.passStep_words m St.wf t (sweepPassName base k rest) rest (linkEnd f.leg f.links)
    f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ ndFresh freshNew
    (fun e he => names e (by
      simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
      rcases List.mem_cons.mp he with h | h
      · exact Or.inr (Or.inr (Or.inl (by simp [leafRibbons,h])))
      · exact Or.inr (Or.inr (Or.inr ((pathInternal_sublist rest).subset h)))))
    (fNames _ (by simp [leafRibbons,linkEnd_mem]))
    (fun e he => names e (by
      simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
      obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
      exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g e he⟩)))))
  set OK := ENames ++ (f.hostIn :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)) with hOK
  have ndOK : (OK ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hOK,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have kOK : ∀ e ∈ OK, macroWord m' e = macroWord m e := fun e he =>
    (keep e (names e (by
      simp only [hOK,List.mem_append,List.mem_cons] at he
      simp only [List.mem_append,List.mem_cons,List.flatMap_cons,leafRibbons]
      tauto)) (fun h => List.disjoint_of_nodup_append ndOK he (by
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((pathInternal_sublist rest).subset h)))).2
  have vInKept : macroWord m' vIn = macroWord m vIn := by
    have p2 := leafRibbons_perm rest f.hostOut ne
    rw [pathFinish_of_hostPath rest f.hostOut vIn rpath] at p2
    have nd2 := (p2.cons f.hostOut).nodup_iff.mp ndOld
    have vInMem : vIn ∈ rest.flatMap leafRibbons := p2.symm.subset List.mem_cons_self
    refine (keep vIn (names vIn (by simp only [List.mem_append,List.mem_cons,List.flatMap_cons]; tauto))
      (fun h => ?_)).2
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd2
    rcases List.mem_cons.mp h with h | h
    · exact nd2.1.1 h.symm
    · exact nd2.2.1.1 h
  refine ⟨fun x hx => ?_,?_,fun g hg => ?_,fun g hg => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact kOK x (List.mem_append_left _ h)
    · have oOut := St.others x h
      refine (keep x (St.othersIn T x h) (fun h' => oOut ?_)).2
      rcases List.mem_cons.mp h' with h' | h'
      · rw [h']; simp [leafRibbons]
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (by
          rw [List.flatMap_cons]; exact List.mem_append_right _ ((pathInternal_sublist rest).subset h')))
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · rw [kOK _ (by simp [hOK])]; exact St.hosts _ List.mem_cons_self
    · rw [vInKept]; exact St.hosts _ (by simp)
  · rcases List.mem_append.mp hg with hg | hg
    · rcases shift_hostOut' _ f.hostOut rest f.hostIn g hg with e | ⟨g₀,hg₀,e⟩
      · rw [e,wInt _ List.mem_cons_self]; exact St.leafHosts f List.mem_cons_self
      · have mem : g.hostOut ∈ f.hostOut :: pathInternal rest := shift_hostOut _ f.hostOut rest f.hostIn g hg
        rw [wInt _ mem,e]; exact St.leafHosts g₀ (List.mem_cons_of_mem _ hg₀)
    · rw [List.mem_singleton.mp hg]
      show macroWord _ vIn = _
      rw [vInKept]; exact St.hosts _ (by simp)
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g₀,hg₀,e⟩ := shift_mem _ f.hostOut rest f.hostIn g hg
      obtain ⟨sh₀,based₀⟩ := St.leaves g₀ (List.mem_cons_of_mem _ hg₀)
      have legs : ∀ e ∈ linkLegs g₀.leg g₀.links, macroWord m' e = macroWord m e := fun e he =>
        wInt e (List.mem_cons_of_mem _ (legs_internal rest g₀ hg₀ e he))
      have olds : ∀ e ∈ leafOld g₀, macroWord m' (sweepPassName base k rest e) = macroWord m e :=
        fun e he => wσ e (List.mem_flatMap.mpr ⟨g₀,hg₀,he⟩)
      have sh := LeafShape.rename T sh₀ (sweepPassName base k rest) g.hostIn g.hostOut legs olds
      rw [e]
      refine ⟨sh,?_⟩
      show PathChain T.letterPath 1 (macroWord _ (sweepPassName base k rest g₀.input))
      rw [olds _ List.mem_cons_self]; exact based₀
    · rw [List.mem_singleton.mp hg]
      refine ⟨⟨shape.member,fun l hl => ?_,?_,?_⟩,?_⟩
      · simp only [passedLeaf,passLinks,ne,↓reduceIte,List.mem_append,List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact shape.flags l hl
        · rfl
      · show ChainWords _ _ _ (T.L.strand f.shore) f.leg (passLinks rest f.links _ _ _)
        rw [hf]; exact cwProgram
      · show ∀ a ∈ macroWord _ f.input, _
        rw [kOK _ (by simp [hOK])]; exact shape.oldInput
      · show PathChain _ _ (macroWord _ f.input)
        rw [kOK _ (by simp [hOK])]; exact based

/-- The names after the pass of the first leaf. -/
theorem sweepEnds_pass_names (m : Macro) (t : Bool) (EN : List MacroVertex) (ENames EOthers : List ℕ) (uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepEnds m EN ENames EOthers uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = t) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
    let fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]
    (ENames ++ (f.hostIn :: fs'.flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ EOthers, o ∉ ENames ++ (f.hostIn :: fs'.flatMap leafRibbons)) ∧
    (∀ e ∈ m'.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  intro m' fs'
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ :=
    T.sweepEnds_pass_data m t EN ENames EOthers vIn f rest base e₀ k X St hf
  have names := St.namesIn T
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  obtain ⟨-,-,-,-,newNames,-,-,-⟩ := T.sweepEnds_pass_spec m t EN ENames EOthers vIn f rest base e₀ k X St hf ne mates
  have ndσ : ((rest.flatMap leafOld).map (sweepPassName base k rest) ++
      [sweepName base k 3,sweepName base k 4,sweepName base k 5]).Nodup := by
    refine List.Nodup.sublist ?_ ndFresh
    exact List.Sublist.append_left ((((List.nil_sublist _).cons_cons _).cons_cons _).cons_cons _) _
  set fresh := (rest.flatMap leafOld).map (sweepPassName base k rest) ++
    [sweepName base k 3,sweepName base k 4,sweepName base k 5] with hfresh
  set OL := ENames ++ (f.hostIn :: ((f.hostOut :: f.input :: (linkLegs f.leg f.links ++
    f.links.flatMap fun l => [l.1,l.2.1])) ++ rest.flatMap leafRibbons)) with hOL
  have OLnames : ∀ x ∈ OL, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by simpa [hOL,leafRibbons] using hx)
  have ndBig : (fresh ++ OL).Nodup :=
    List.nodup_append.mpr ⟨ndσ,ndAll,fun a ha b hb e => freshNew a ha (e ▸ OLnames b hb)⟩
  have p1 := shift_ribbons_perm (sweepPassName base k rest) f.hostOut f.hostIn rest ne
  have p2 := leafRibbons_perm rest f.hostOut ne
  rw [pathFinish_of_hostPath rest f.hostOut vIn rpath] at p2
  have cnt : ∀ x, (ENames ++ (f.hostIn :: fs'.flatMap leafRibbons)).count x ≤ (fresh ++ OL).count x := by
    intro x
    have c1 := p1.count_eq x
    have c2 := p2.count_eq x
    simp only [fs',List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,passedLeaf,
      passLinks,passIn,ne,↓reduceIte,linkLegs_append_single] at c1 c2 ⊢
    simp only [hfresh,hOL,List.flatMap_append,List.count_cons,List.count_append,List.count_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at c1 c2 ⊢
    omega
  refine ⟨nodup_of_count_le ndBig cnt,fun o ho h => ?_,fun e he => ?_⟩
  · have oN : o ∈ m.2.1.map Prod.fst := St.othersIn T o ho
    rcases List.mem_append.mp (mem_of_count_le cnt o h) with h' | h'
    · exact freshNew o h' oN
    · exact St.others o ho (by simpa [hOL,leafRibbons] using h')
  · rcases newNames e he with h | h
    · rcases St.fresh e h with h | ⟨k',j,hk,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨x,-,rfl⟩ := List.mem_map.mp h
        exact Or.inr ⟨k,6 + (rest.flatMap leafOld).idxOf x,Nat.lt_succ_self k,rfl⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl
        · exact Or.inr ⟨k,3,Nat.lt_succ_self k,rfl⟩
        · exact Or.inr ⟨k,4,Nat.lt_succ_self k,rfl⟩
        · exact Or.inr ⟨k,5,Nat.lt_succ_self k,rfl⟩

/-- **The first leaf passes the rest of the interval** (Lemma 14.9): the drawing after the pass is again a state with
the same ends, on the renamed rest followed by the leaf, and the words of the named ribbons and of the other legs of the
ends are kept. -/
theorem sweepEnds_pass_next (m : Macro) (t : Bool) (EN : List MacroVertex) (ENames EOthers : List ℕ) (uOut vIn : ℕ)
    (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepEnds m EN ENames EOthers uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = t) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.SweepEnds (T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) EN ENames EOthers f.hostIn
      vIn (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) base e₀ (k+1)
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)]) ∧
    ∀ x ∈ ENames ++ EOthers, macroWord (T.passStep m t (sweepPassName base k rest) rest
      (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
      e₀) x =
      macroWord m x := by
  obtain ⟨-,wf',nodes'⟩ := T.sweepEnds_pass_nodes m t EN ENames EOthers uOut vIn f rest base e₀ k X St hf ne mates
  obtain ⟨wE,hs,lh,lv⟩ := T.sweepEnds_pass_words m t EN ENames EOthers uOut vIn f rest base e₀ k X St hf ne mates
  obtain ⟨nd',oth,fr'⟩ := T.sweepEnds_pass_names m t EN ENames EOthers uOut vIn f rest base e₀ k X St hf ne mates
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨-,-,-,-,-,-,len,prog⟩ := T.sweepEnds_pass_spec m t EN ENames EOthers vIn f rest base e₀ k X St hf ne mates
  have path : HostPath f.hostIn (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) vIn := by
    refine (hostPath_append_single _ _ _ _).mpr ⟨?_,rfl⟩
    show HostPath f.hostIn _ (passIn rest f.hostIn f.hostOut)
    simp only [passIn,ne,↓reduceIte]
    exact hostPath_shift f.hostOut _ f.hostOut vIn f.hostIn (by simpa using ne)
      (hostPath_rename _ rest f.hostOut vIn rpath)
  have emp : (T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).1.word e₀ = [] ∧
      e₀ < (T.passStep m t (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).1.length :=
    ⟨(prog e₀ St.empty.2).trans St.empty.1,lt_of_lt_of_le St.empty.2 len⟩
  exact ⟨⟨wf',nodes',path,hs,lh,lv,nd',oth,fr',emp,St.eports,St.enames,St.uOutIn⟩,wE⟩

end ReplayTable

end SymPlGH.Record.Direct
