module

public import SymPlGH.Even.Direct.Bigon.BigonSweepBefore

/-!
# A pass over the rest of the interval from a state with its far end given by its nodes

See Lemma 14.9. In a state `SweepCore` whose first leaf `f` has the shore `!s`
of the far end, the corner of `f` passes the rest of the interval (`passStep`): the value is kept and the drawing is
again such a state, with the same far end, on the renamed rest followed by `f`; the words of the named ribbons and of
the other legs of the far end are kept.

* `ReplayTable.passStep_words`: the words of the ribbons after a corner pass.
* `sweepCore_pass_data`, `sweepCore_pass_value`, `sweepCore_pass_nodes`, `sweepCore_pass_words`,
  `sweepCore_pass_names`, `sweepCore_pass_next`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
/-- Every leaf of a shifted renamed path is a renamed leaf of the original path with a new host
input. -/
theorem shift_mem (σ : ℕ → ℕ) (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ),
    ∀ g ∈ shiftPath a h (fs.map (renameLeaf σ)), ∃ g₀ ∈ fs,
      g = { renameLeaf σ g₀ with hostIn := g.hostIn, hostOut := g.hostOut }
  | [], _, g, hg => absurd hg List.not_mem_nil
  | [f], a, g, hg => by
      simp only [List.map_cons,List.map_nil,shiftPath,List.mem_singleton] at hg
      subst hg
      exact ⟨f,List.mem_singleton_self _,rfl⟩
  | f :: f' :: rest, a, g, hg => by
      simp only [List.map_cons,shiftPath,List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨f,List.mem_cons_self,rfl⟩
      · obtain ⟨g₀,hg₀,e⟩ := shift_mem σ h (f' :: rest) (renameLeaf σ f').hostIn g (by simpa using hg)
        exact ⟨g₀,List.mem_cons_of_mem _ hg₀,e⟩

/-- Every host output of a shifted renamed path is the new end or an internal ribbon of the path. -/
theorem shift_hostOut (σ : ℕ → ℕ) (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ),
    ∀ g ∈ shiftPath a h (fs.map (renameLeaf σ)), g.hostOut ∈ h :: pathInternal fs
  | [], _, g, hg => absurd hg List.not_mem_nil
  | [f], a, g, hg => by
      simp only [List.map_cons,List.map_nil,shiftPath,List.mem_singleton] at hg
      subst hg; exact List.mem_cons_self
  | f :: f' :: rest, a, g, hg => by
      simp only [List.map_cons,shiftPath,List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp [pathInternal,renameLeaf]
      · have := shift_hostOut σ h (f' :: rest) (renameLeaf σ f').hostIn g (by simpa using hg)
        simp only [pathInternal,List.mem_cons,List.mem_append] at this ⊢
        tauto

/-- Every leg of a leaf of a path is an internal ribbon of the path. -/
theorem legs_internal : ∀ (fs : List FringeLeaf), ∀ g ∈ fs, ∀ e ∈ linkLegs g.leg g.links, e ∈ pathInternal fs
  | [], _, hg, _, _ => absurd hg List.not_mem_nil
  | [f], g, hg, e, he => by
      rw [List.mem_singleton.mp hg] at he; exact he
  | f :: f' :: rest, g, hg, e, he => by
      simp only [pathInternal,List.mem_cons,List.mem_append]
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (legs_internal (f' :: rest) g hg e he))

/-- The ribbons of a shifted renamed path are the new end, the internal ribbons and the renamed old
ribbons. -/
theorem shift_ribbons_perm (σ : ℕ → ℕ) (h a : ℕ) (fs : List FringeLeaf) (ne : fs ≠ []) :
    ((shiftPath a h (fs.map (renameLeaf σ))).flatMap leafRibbons).Perm
      (h :: (pathInternal fs ++ (fs.flatMap leafOld).map σ)) := by
  have ne' : shiftPath a h (fs.map (renameLeaf σ)) ≠ [] := shiftPath_ne_nil h a _ (by simpa using ne)
  have p := leafRibbons_perm (shiftPath a h (fs.map (renameLeaf σ))) a ne'
  rw [pathFinish_shift h _ a (by simpa using ne),pathInternal_shift,pathInternal_rename,leafOld_shift,
    leafOld_rename] at p
  exact p

/-- Every host output of a shifted renamed path is the new end or the host output of an original
leaf. -/
theorem shift_hostOut' (σ : ℕ → ℕ) (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ),
    ∀ g ∈ shiftPath a h (fs.map (renameLeaf σ)), g.hostOut = h ∨ ∃ g₀ ∈ fs, g.hostOut = g₀.hostOut
  | [], _, g, hg => absurd hg List.not_mem_nil
  | [f], a, g, hg => by
      simp only [List.map_cons,List.map_nil,shiftPath,List.mem_singleton] at hg
      subst hg; exact Or.inl rfl
  | f :: f' :: rest, a, g, hg => by
      simp only [List.map_cons,shiftPath,List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact Or.inr ⟨f,List.mem_cons_self,rfl⟩
      · rcases shift_hostOut' σ h (f' :: rest) (renameLeaf σ f').hostIn g (by simpa using hg) with e | ⟨g₀,hg₀,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨g₀,List.mem_cons_of_mem _ hg₀,e⟩

/-- **The words after a corner pass** (Section 14): the internal ribbons of the passed path keep their words, the
leaf part `σ e` of an old ribbon `e` of the path takes its word, the new leg `g` that of the old leg `ℓ`, and every
other ribbon of the drawing keeps its word. -/
theorem passStep_words (m : Macro) (wf : m.WellFormed) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (internalIn : ∀ e ∈ h₀ :: pathInternal fs, e ∈ m.2.1.map Prod.fst) (ℓIn : ℓ ∈ m.2.1.map Prod.fst)
    (oldsIn : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) :
    (∀ e ∈ h₀ :: pathInternal fs, macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) e = macroWord m e) ∧
    (∀ e ∈ fs.flatMap leafOld, macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) (σ e) = macroWord m e) ∧
    macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) g = macroWord m ℓ ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ h₀ :: pathInternal fs →
      macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) e = macroWord m e) := by
  set m₀ := m.withCross (pathCrossings fs) with hm₀
  set fr := bundlePassFresh m₀ σ (fs.flatMap leafOld) ℓ g B B' (m.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)
    with hfr
  have nd : (fr.map Prod.fst).Nodup := by rw [hfr,bundlePassFresh_names]; exact ndFresh
  have same : ∀ x ∈ m.2.1.map Prod.fst, m₀.1.word (m₀.address x) = macroWord m x := fun x hx =>
    m.macroWord_withCross wf _ x hx
  have names₀ : m₀.2.1 = m.2.1 := rfl
  have hp : T.passStep m s σ fs ℓ a b h₀ g B B' e₀ = m₀.replaceRegion
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs) fr := rfl
  rw [hp]
  refine ⟨fun e he => ?_,fun e he => ?_,?_,fun e he hI => ?_⟩
  · rw [macroWord_replaceRegion_fresh m₀ _ _ _ fr nd e (m₀.address e) (by
      simp only [hfr,bundlePassFresh,List.mem_append]
      right; right; exact List.mem_map.mpr ⟨e,he,rfl⟩) (fun _ => he)]
    exact same e (internalIn e he)
  · rw [macroWord_replaceRegion_fresh m₀ _ _ _ fr nd (σ e) (m₀.address e) (by
      simp only [hfr,bundlePassFresh,List.mem_append,List.mem_map]
      left; exact ⟨e,he,rfl⟩) (fun h => absurd h (freshNew (σ e) (List.mem_append_left _ (List.mem_map_of_mem he))))]
    exact same e (oldsIn e he)
  · rw [macroWord_replaceRegion_fresh m₀ _ _ _ fr nd g (m₀.address ℓ) (by simp [hfr,bundlePassFresh])
      (fun h => absurd h (freshNew g (by simp)))]
    exact same ℓ ℓIn
  · rw [macroWord_replaceRegion m₀ _ _ _ fr e hI (fun hf => by
      rw [hfr,bundlePassFresh_names] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact freshNew e (List.mem_append_left _ hf) he
      · rcases List.mem_cons.mp hf with h | hf
        · exact freshNew e (by simp [h]) he
        rcases List.mem_cons.mp hf with h | hf
        · exact freshNew e (by simp [h]) he
        rcases List.mem_cons.mp hf with h | hf
        · exact freshNew e (by simp [h]) he
        · exact hI hf)]
    exact m.macroWord_withCross wf _ e he



/-- The data of the pass of the first leaf of a state of the sweep over the rest of the interval. -/
theorem sweepCore_pass_data (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) :
    m.2.2.Perm ((cornerNode (T.L.corner (!s)) (linkEnd f.leg f.links) f.hostIn f.hostOut ::
        rest.flatMap (FringeLeaf.nodes T)) ++ (decoderNode f.decoder f.input f.leg ::
        linkNodes (T.strip (!s)) f.leg f.links ++ (T.sideNodes s U uIn f.hostIn ++ VN ++ X))) ∧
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
  have hn : m.2.2.Perm ((cornerNode (T.L.corner (!s)) (linkEnd f.leg f.links) f.hostIn f.hostOut ::
        rest.flatMap (FringeLeaf.nodes T)) ++ (decoderNode f.decoder f.input f.leg ::
        linkNodes (T.strip (!s)) f.leg f.links ++ (T.sideNodes s U uIn f.hostIn ++ VN ++ X))) := by
    refine St.nodes.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.flatMap_cons,FringeLeaf.nodes,hf,List.count_append,List.count_cons,List.cons_append,
      List.nil_append,List.count_nil]
    omega
  have ndRest : (f.hostOut :: rest.flatMap leafRibbons).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
  have endMem : linkEnd f.leg f.links ∈ linkLegs f.leg f.links := linkEnd_mem _ _
  have ndL : (linkEnd f.leg f.links :: f.hostIn :: f.hostOut :: rest.flatMap leafRibbons).Nodup := by
    have h := nodup_of_count_le ndAll (l' := linkLegs f.leg f.links ++ (f.hostIn :: f.hostOut :: rest.flatMap leafRibbons))
      fun x => by simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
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
  have oldsSub : ∀ e ∈ rest.flatMap leafOld, e ∈ rest.flatMap leafRibbons := fun e he => by
    obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨g,hg,leafOld_mem_ribbons g e he⟩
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

/-- **A leaf of the shore of the second corner passes the rest of the interval** (Lemma 14.9): the value is kept
and the drawing is well formed. -/
theorem sweepCore_pass_value (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.passStep m (!s) (sweepPassName base k rest) rest
      (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) ∧
    (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).WellFormed ∧
    (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.2.Perm
      ((decoderNode f.decoder f.input f.leg :: linkNodes (T.strip (!s)) f.leg f.links ++
        (T.sideNodes s U uIn f.hostIn ++ VN ++ X)) ++
        bundlePassNodes T (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
          (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ (m.crossAt (pathCrossings rest))) := by
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  obtain ⟨shape,-⟩ := St.leaves f List.mem_cons_self
  have wℓ : macroWord m (linkEnd f.leg f.links) = [(T.L.strand (!s),false)] := by
    rw [shape.chain.1 _ (linkEnd_mem _ _),hf]
  exact T.passStep_spec m St.wf (!s) _ rest _ f.hostIn vIn f.hostOut _ _ _ e₀ _ hn ne rpath ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    (St.leafHosts f List.mem_cons_self) (St.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndFresh wℓ St.empty.1
    St.empty.2 (fun e he => mates _ (by
      obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
      have sh := (St.leaves g (List.mem_cons_of_mem _ hg)).1
      simp only [leafOld,List.mem_cons] at he
      rcases he with rfl | he
      · exact sh.oldInput
      · obtain ⟨l,hl,hl'⟩ := List.mem_flatMap.mp he
        obtain ⟨w₂,oldY,-⟩ := sh.chain.2 l hl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl'
        rcases hl' with rfl | rfl
        · exact oldY
        · rw [w₂]; exact oldY))

/-- The nodes after the pass of the first leaf, of the shore of the second corner. -/
theorem sweepCore_pass_nodes (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.2.Perm (T.sideNodes s U uIn f.hostIn ++ VN ++
      (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
        [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]).flatMap (FringeLeaf.nodes T) ++
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)])) := by
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have fNames : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
    exact Or.inr (Or.inr (Or.inl hx)))
  have chainApart : (linkLegs f.leg f.links ++ chainYs f.links ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le ndAll fun x => by
      simp only [coreNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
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
  have cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) f.leg f.links := by
    rw [← hf]; exact shape.chain
  have spec := T.passOpt_spec m St.wf (!s) (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ hn rpath ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).2) (St.leafHosts f List.mem_cons_self)
    (St.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndσ cw legsIn chainOut St.empty.1 St.empty.2 mates
  have hm₁ : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
      T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by simp only [passOpt,ne,↓reduceIte]
  rw [hm₁] at spec
  simp only [passExtra,passStrip,passLinks,passIn,ne,↓reduceIte,linkEnd_append_single] at spec
  refine spec.2.2.1.trans ?_
  have lf : FringeLeaf.nodes T (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) =
      decoderNode f.decoder f.input f.leg :: (linkNodes (T.strip (!s)) f.leg f.links ++
        [stripNode (T.strip (!s)) (linkEnd f.leg f.links) (sweepName base k 4) (sweepName base k 5) (sweepName base k 3)] ++
        [cornerNode (T.L.corner (!s)) (sweepName base k 3) f.hostOut vIn]) := by
    simp only [FringeLeaf.nodes,passedLeaf,passLinks,passIn,ne,↓reduceIte,hf,linkNodes_append_single,
      linkEnd_append_single,List.append_assoc]
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,lf]
  rw [List.perm_iff_count]; intro v
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega

/-- The words after the pass of the first leaf, of the shore of the second corner. -/
theorem sweepCore_pass_words (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.SideWords (macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀)) s U ∧
    (∀ x ∈ VNames ++ VOthers, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest
      (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) x =
      macroWord m x) ∧
    (∀ e ∈ [uIn,f.hostIn,vIn], macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e = [(T.L.host,false)]) ∧
    (∀ g ∈ (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]), macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]), T.LeafShape (macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀)) g ∧ PathChain T.letterPath 1 (macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) g.input)) := by
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have fNames : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
    exact Or.inr (Or.inr (Or.inl hx)))
  have chainApart : (linkLegs f.leg f.links ++ chainYs f.links ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le ndAll fun x => by
      simp only [coreNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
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
  have cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) f.leg f.links := by
    rw [← hf]; exact shape.chain
  have spec := T.passOpt_spec m St.wf (!s) (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ hn rpath ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).2) (St.leafHosts f List.mem_cons_self)
    (St.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndσ cw legsIn chainOut St.empty.1 St.empty.2 mates
  have hm₁ : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
      T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by simp only [passOpt,ne,↓reduceIte]
  rw [hm₁] at spec
  simp only [passExtra,passStrip,passLinks,passIn,ne,↓reduceIte,linkEnd_append_single] at spec
  obtain ⟨wInt,wσ,wg,-⟩ := T.passStep_words m St.wf (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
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
  set OK := coreNames U VNames uIn ++ (f.hostIn :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)) with hOK
  have ndOK : (OK ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hOK,coreNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have kept : ∀ e ∈ OK, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e = macroWord m e := fun e he =>
    (spec.2.2.2.1 e (names e (by
      simp only [hOK,List.mem_append,List.mem_cons] at he
      simp only [List.mem_append,List.mem_cons,List.flatMap_cons,leafRibbons]
      tauto)) (fun h => List.disjoint_of_nodup_append ndOK he (by
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((pathInternal_sublist rest).subset h)))).2
  have vInKept : macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn
      vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) vIn = macroWord m vIn := by
    have p2 := leafRibbons_perm rest f.hostOut ne
    rw [pathFinish_of_hostPath rest f.hostOut vIn rpath] at p2
    have nd2 := (p2.cons f.hostOut).nodup_iff.mp ndOld
    have vInMem : vIn ∈ rest.flatMap leafRibbons := p2.symm.subset List.mem_cons_self
    refine (spec.2.2.2.1 vIn (names vIn (by simp only [List.mem_append,List.mem_cons,List.flatMap_cons]; tauto))
      (fun h => ?_)).2
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd2
    rcases List.mem_cons.mp h with h | h
    · exact nd2.1.1 h.symm
    · exact nd2.2.1.1 h
  have kOK : ∀ e, e ∈ OK → macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e = macroWord m e := kept
  obtain ⟨wℓ,wn,wr,wy,oldW,basedW,wbin,wbout⟩ := St.wordsU
  refine ⟨?_,?_,?_,fun g hg => ?_,fun g hg => ?_⟩
  · exact ⟨by rw [kOK U.ℓ (by simp [hOK,coreNames])]; exact wℓ,by rw [kOK U.n (by simp [hOK,coreNames])]; exact wn,
      by rw [kOK U.r (by simp [hOK,coreNames])]; exact wr,
      by rw [kOK U.y₂ (by simp [hOK,coreNames]),kOK U.y₁ (by simp [hOK,coreNames])]; exact wy,
      by rw [kOK U.y₁ (by simp [hOK,coreNames])]; exact oldW,by rw [kOK U.y₁ (by simp [hOK,coreNames])]; exact basedW,
      by rw [kOK U.bin (by simp [hOK,coreNames])]; exact wbin,by rw [kOK U.bout (by simp [hOK,coreNames])]; exact wbout⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact kOK x (by simp [hOK,coreNames,h])
    · have oOut := St.others x (List.mem_append_right _ h)
      refine (spec.2.2.2.1 x (St.othersIn T x (List.mem_append_right _ h)) (fun h' => oOut ?_)).2
      rcases List.mem_cons.mp h' with h' | h'
      · rw [h']; simp [leafRibbons]
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (by
          rw [List.flatMap_cons]; exact List.mem_append_right _ ((pathInternal_sublist rest).subset h')))
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [kOK _ (by simp [hOK,coreNames])]; exact St.hosts _ (by simp)
    · rw [kOK _ (by simp [hOK])]; exact St.hosts _ (by simp)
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
      have legs : ∀ e ∈ linkLegs g₀.leg g₀.links, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) e = macroWord m e := fun e he =>
        wInt e (List.mem_cons_of_mem _ (legs_internal rest g₀ hg₀ e he))
      have olds : ∀ e ∈ leafOld g₀, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (sweepPassName base k rest e) = macroWord m e :=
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
      · have c := spec.2.2.2.2.2.1
        show ChainWords _ _ _ (T.L.strand f.shore) f.leg (passLinks rest f.links _ _ _)
        rw [hf]; simpa [passLinks,ne] using c
      · show ∀ a ∈ macroWord _ f.input, _
        rw [kOK _ (by simp [hOK])]; exact shape.oldInput
      · show PathChain _ _ (macroWord _ f.input)
        rw [kOK _ (by simp [hOK])]; exact based

/-- The names after the pass of the first leaf, of the shore of the second corner. -/
theorem sweepCore_pass_names (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    (coreNames U VNames uIn ++ (f.hostIn :: (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]).flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ U.others ++ VOthers, o ∉ coreNames U VNames uIn ++ (f.hostIn :: (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]).flatMap leafRibbons)) ∧
    (∀ e ∈ (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have fNames : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
    exact Or.inr (Or.inr (Or.inl hx)))
  have chainApart : (linkLegs f.leg f.links ++ chainYs f.links ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le ndAll fun x => by
      simp only [coreNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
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
  have cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) f.leg f.links := by
    rw [← hf]; exact shape.chain
  have spec := T.passOpt_spec m St.wf (!s) (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ hn rpath ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).2) (St.leafHosts f List.mem_cons_self)
    (St.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndσ cw legsIn chainOut St.empty.1 St.empty.2 mates
  have hm₁ : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
      T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by simp only [passOpt,ne,↓reduceIte]
  rw [hm₁] at spec
  simp only [passExtra,passStrip,passLinks,passIn,ne,↓reduceIte,linkEnd_append_single] at spec
  set fresh := (rest.flatMap leafOld).map (sweepPassName base k rest) ++ [sweepName base k 3,sweepName base k 4,sweepName base k 5] with hfresh
  set OL := coreNames U VNames uIn ++ (f.hostIn :: ((f.hostOut :: f.input :: (linkLegs f.leg f.links ++
    f.links.flatMap fun l => [l.1,l.2.1])) ++ rest.flatMap leafRibbons)) with hOL
  have OLnames : ∀ x ∈ OL, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by simpa [hOL,leafRibbons] using hx)
  have ndBig : (fresh ++ OL).Nodup :=
    List.nodup_append.mpr ⟨ndσ,ndAll,fun a ha b hb e => freshNew a ha (e ▸ OLnames b hb)⟩
  have p1 := shift_ribbons_perm (sweepPassName base k rest) f.hostOut f.hostIn rest ne
  have p2 := leafRibbons_perm rest f.hostOut ne
  rw [pathFinish_of_hostPath rest f.hostOut vIn rpath] at p2
  have cnt : ∀ x, (coreNames U VNames uIn ++ (f.hostIn :: (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]).flatMap leafRibbons)).count x ≤ (fresh ++ OL).count x := by
    intro x
    have c1 := p1.count_eq x
    have c2 := p2.count_eq x
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,passedLeaf,
      passLinks,passIn,ne,↓reduceIte,linkLegs_append_single] at c1 c2 ⊢
    simp only [hfresh,hOL,coreNames,List.flatMap_append,List.count_cons,List.count_append,List.count_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] at c1 c2 ⊢
    omega
  refine ⟨nodup_of_count_le ndBig cnt,fun o ho h => ?_,fun e he => ?_⟩
  · have oN : o ∈ m.2.1.map Prod.fst := St.othersIn T o ho
    rcases List.mem_append.mp (mem_of_count_le cnt o h) with h' | h'
    · exact freshNew o h' oN
    · exact St.others o ho (by simpa [hOL,leafRibbons] using h')
  · rcases spec.2.2.2.2.1 e he with h | h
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

/-- **A leaf of the shore of the far end passes the rest of the interval** (Lemma 14.9): the drawing after the pass is
again a state with the same far end, on the renamed rest followed by the leaf, and the words of the far end are
kept. -/
theorem sweepCore_pass_next (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.SweepCore (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s U VN VNames VOthers uIn f.hostIn
      vIn (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) base e₀ (k+1)
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)]) ∧
    ∀ x ∈ VNames ++ VOthers, macroWord (T.passStep m (!s) (sweepPassName base k rest) rest
      (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) x =
      macroWord m x := by
  have val := T.sweepCore_pass_value m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf ne mates
  have nodes := T.sweepCore_pass_nodes m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf ne mates
  obtain ⟨wU,wV,hs,lh,lv⟩ := T.sweepCore_pass_words m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf ne mates
  obtain ⟨nd',oth,fr'⟩ := T.sweepCore_pass_names m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf ne mates
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St hf
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have fNames : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
    exact Or.inr (Or.inr (Or.inl hx)))
  have chainApart : (linkLegs f.leg f.links ++ chainYs f.links ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le ndAll fun x => by
      simp only [coreNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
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
  have cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) f.leg f.links := by
    rw [← hf]; exact shape.chain
  have spec := T.passOpt_spec m St.wf (!s) (sweepPassName base k rest) rest f.leg f.links f.hostIn f.hostOut vIn
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ hn rpath ndOld
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).1) (fun g hg => St.leafHosts g (List.mem_cons_of_mem _ hg))
    (fun g hg => (St.leaves g (List.mem_cons_of_mem _ hg)).2) (St.leafHosts f List.mem_cons_self)
    (St.hosts f.hostIn (by simp)) ℓOld aOld freshNew ndσ cw legsIn chainOut St.empty.1 St.empty.2 mates
  have hm₁ : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
      T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by simp only [passOpt,ne,↓reduceIte]
  rw [hm₁] at spec
  simp only [passExtra,passStrip,passLinks,passIn,ne,↓reduceIte,linkEnd_append_single] at spec
  have path : HostPath f.hostIn (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
      [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) vIn := by
    refine (hostPath_append_single _ _ _ _).mpr ⟨?_,rfl⟩
    show HostPath f.hostIn _ (passIn rest f.hostIn f.hostOut)
    simp only [passIn,ne,↓reduceIte]
    exact hostPath_shift f.hostOut _ f.hostOut vIn f.hostIn (by simpa using ne) (hostPath_rename _ rest f.hostOut vIn rpath)
  have emp : (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).1.word e₀ = [] ∧ e₀ < (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
      (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).1.length :=
    ⟨(spec.2.2.2.2.2.2.2.2 e₀ St.empty.2).trans St.empty.1,lt_of_lt_of_le St.empty.2 spec.2.2.2.2.2.2.2.1⟩
  exact ⟨⟨val.2.1,nodes,path,wU,hs,lh,lv,nd',oth,fr',emp,St.vports,St.vnames⟩,wV⟩

end ReplayTable

end SymPlGH.Record.Direct
