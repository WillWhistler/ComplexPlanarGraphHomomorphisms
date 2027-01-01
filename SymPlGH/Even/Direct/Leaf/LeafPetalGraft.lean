module

public import SymPlGH.Even.Direct.Leaf.LeafPetalSweep
public import SymPlGH.Even.Direct.Bigon.BigonSweepSpec

/-!
# One step of the sweep of the black leaf petal: the last leaf is grafted

Lemma 14.9. In a state
of the sweep of the black leaf petal whose last leaf `f` has the shore of the endpoint of degree two, `f` is grafted
onto the COPY node of the endpoint just before the corner of the face (`graftBefore`): the value is kept and the
drawing is again a state of the sweep, on the leaves before `f`, the strip of the endpoint cut at the new ribbon `y_m`,
the new leg `g` among the other legs of its COPY node and the grafted decoder among the other nodes.

* `sweepState2_graft_data`, `sweepState2_graft_value`, `sweepState2_graft_nodes`, `sweepState2_graft_words`,
  `sweepState2_graft_names`, `sweepState2_graft_next`.
* `sweep2_spec`: the sweep of the black leaf petal keeps the value and ends in a state with an empty interval.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The data of the graft of the last leaf of a state of the sweep of the black leaf petal. -/
theorem sweepState2_graft_data (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    (V.n :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: sweepName base k 1 :: f.hostIn :: f.hostOut ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup ∧
    (∀ o ∈ V.others, o ∉ V.n :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: sweepName base k 1 :: f.hostIn ::
      f.hostOut :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)) ∧
    (T.graftBeforeOld (!s) f V.ℓ V.n V.y₁ V.y₂ f.hostOut uIn V.others).Subperm m.2.2 := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  have path := ((hostPath_append_single fs f uOut f.hostOut).mp C.path).1
  obtain ⟨Rest,pRest⟩ := lastIn_perm fs f uOut path
  have pBig : (coreNames U (graftNames V) uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons)).Perm
      (coreNames U (graftNames V) uIn ++ ((f.hostIn :: Rest) ++ leafRibbons f)) := by
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.cons_append]
    exact List.Perm.append_left _ (pRest.append_right _)
  have ndAll := pBig.nodup_iff.mp C.nd
  simp only [leafRibbons] at ndAll
  have cnt : ∀ x, ([V.n,V.ℓ,V.y₁,V.y₂,uIn,f.hostIn,f.hostOut,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (coreNames U (graftNames V) uIn ++ ((f.hostIn :: Rest) ++ (f.hostOut :: f.input :: (linkLegs f.leg f.links ++
        f.links.flatMap fun l => [l.1,l.2.1])))).count x := fun x => by
    simp only [coreNames,graftNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have ndL0 := nodup_of_count_le ndAll cnt
  have memBig : ∀ x ∈ coreNames U (graftNames V) uIn ++ ((f.hostIn :: Rest) ++ (f.hostOut :: f.input ::
      (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]))), x ∈ m.2.1.map Prod.fst := fun x hx => by
    refine names x (pBig.symm.subset ?_)
    simpa [leafRibbons] using hx
  have L0names : ∀ x ∈ [V.n,V.ℓ,V.y₁,V.y₂,uIn,f.hostIn,f.hostOut,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links), x ∈ m.2.1.map Prod.fst := fun x hx =>
    memBig x (mem_of_count_le cnt x hx)
  have s01 : sweepName base k 0 ≠ sweepName base k 1 := fun e => by
    have := (sweepName_injective base e).2; omega
  have ndBig : (sweepName base k 0 :: sweepName base k 1 :: ([V.n,V.ℓ,V.y₁,V.y₂,uIn,f.hostIn,f.hostOut,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links))).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨s01,fun h => new 0 (L0names _ h)⟩,fun h => new 1 (L0names _ h),ndL0⟩
  have cnt' : ∀ x, (V.n :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: sweepName base k 1 :: f.hostIn ::
      f.hostOut :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (sweepName base k 0 :: sweepName base k 1 :: ([V.n,V.ℓ,V.y₁,V.y₂,uIn,f.hostIn,f.hostOut,f.input] ++
        (linkLegs f.leg f.links ++ chainYs f.links))).count x := fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨nodup_of_count_le ndBig cnt',fun o ho h => ?_,?_⟩
  · have oN : o ∈ m.2.1.map Prod.fst := C.othersIn T o (List.mem_append_right _ ho)
    have oOut := C.others o (List.mem_append_right _ ho)
    have h' := mem_of_count_le cnt' o h
    simp only [List.mem_cons] at h'
    rcases h' with e | e | h'
    · exact new 0 (e ▸ oN)
    · exact new 1 (e ▸ oN)
    · exact oOut (pBig.symm.subset (by simpa [leafRibbons] using mem_of_count_le cnt o h'))
  · have p : (T.graftBeforeOld (!s) f V.ℓ V.n V.y₁ V.y₂ f.hostOut uIn V.others ++
        (T.sideNodes s U uIn uOut ++ fs.flatMap (FringeLeaf.nodes T) ++ X)).Perm
        (T.sideNodes s U uIn uOut ++ T.graftSideNodes (!s) V f.hostOut uIn ++
            (fs ++ [f]).flatMap (FringeLeaf.nodes T) ++
          X) := by
      rw [List.perm_iff_count]; intro v
      simp only [graftBeforeOld,sideNodes,graftSideNodes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.count_append,List.count_cons,List.cons_append,List.nil_append,List.count_nil]; omega
    exact (List.sublist_append_left _ _).subperm.trans (p.trans C.nodes.symm).subperm

/-- **The last leaf, of the shore of the endpoint of degree two, is grafted** (Lemma 14.9): the value is kept and the
drawing is well formed. -/
theorem sweepState2_graft_value (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0)
      f.hostIn vIn uIn (sweepName base k 1) V.others) ∧
    (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
      V.others).WellFormed := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨nd,othersOut,sub⟩ := T.sweepState2_graft_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨wℓ,wn,wy,oldW,-⟩ := St.wordsV
  have shape := (C.leaves f (by simp)).1
  have path := ((hostPath_append_single fs f uOut f.hostOut).mp C.path).1
  have hin_host : macroWord m f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord m) _ _ (fs ++ [f]) uOut C.path (C.hosts uOut (by simp)) C.leafHosts f (by simp)
  exact T.macroDenote_graftBefore m C.wf (!s) f hf V.ℓ V.n V.y₁ V.y₂ _ f.hostIn f.hostOut uIn _ (macroWord m V.y₁)
    V.others sub rfl rfl nd othersOut (new 0) (new 1) wℓ wn hin_host (C.hosts _ (by simp)) (C.hosts uIn (by simp))
    rfl wy oldW shape.member shape.flags shape.chain shape.oldInput

/-- The endpoint of degree two after the graft of a leaf at the step `k`: its strip cut at `y_m`, the new leg `g` last
among the other legs of its COPY node. -/
def graftNext (V : GraftSide) (base k : ℕ) : GraftSide :=
  { V with y₂ := sweepName base k 0, others := V.others ++ [sweepName base k 1] }

/-- The nodes after the graft of the last leaf. -/
theorem sweepState2_graft_nodes (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
      V.others).2.2.Perm (T.sideNodes s U uIn uOut ++ T.graftSideNodes (!s) (graftNext V base k) f.hostIn uIn ++
        fs.flatMap (FringeLeaf.nodes T) ++ (X ++ T.graftNodes f (sweepName base k 0) V.y₂ (sweepName base k 1))) := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨-,-,sub⟩ := T.sweepState2_graft_data m s U V uIn uOut fs f base e₀ k X St
  set R := T.graftBeforeOld (!s) f V.ℓ V.n V.y₁ V.y₂ f.hostOut uIn V.others with hR
  set Y := T.sideNodes s U uIn uOut ++ fs.flatMap (FringeLeaf.nodes T) ++ X with hY
  have pR : (R ++ Y).Perm m.2.2 := by
    refine List.Perm.trans ?_ C.nodes.symm
    rw [List.perm_iff_count]; intro v
    simp only [hR,hY,graftBeforeOld,sideNodes,graftSideNodes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_append,List.count_cons,List.cons_append,List.nil_append,List.count_nil]; omega
  have pE : (eraseAll m.2.2 R).Perm Y := (List.perm_append_right_iff R).mp
    (((eraseAll_append_perm m.2.2 R sub).trans pR.symm).trans List.perm_append_comm)
  show (eraseAll m.2.2 R ++ T.graftBeforeNew (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn uIn
    (sweepName base k 1) V.others).Perm _
  refine (pE.append_right _).trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [hY,graftBeforeNew,graftNext,sideNodes,graftSideNodes,List.count_append,List.count_cons,List.cons_append,
    List.nil_append,List.count_nil]; omega

/-- The words after the graft of the last leaf: the strip of the endpoint is cut at `y_m`, which reads the word of
`y₂`, and the new leg `g` reads the strand of the leaf. -/
theorem sweepState2_graft_words (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    let m' := T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
      V.others
    T.SideWords (macroWord m') s U ∧ T.GraftSideWords (macroWord m') (!s) (graftNext V base k) ∧
    (∀ o ∈ (graftNext V base k).others, macroWord m' o = [(T.L.strand (!s),false)]) ∧
    (∀ e ∈ [uIn,uOut,f.hostIn], macroWord m' e = [(T.L.host,false)]) ∧
    (∀ g ∈ fs, macroWord m' g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ fs, T.LeafShape (macroWord m') g ∧ PathChain T.letterPath 1 (macroWord m' g.input)) := by
  intro m'
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  have rpath := ((hostPath_append_single fs f uOut f.hostOut).mp C.path).1
  obtain ⟨nd,othersOut,-⟩ := T.sweepState2_graft_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  set R := T.graftBeforeOld (!s) f V.ℓ V.n V.y₁ V.y₂ f.hostOut uIn V.others with hR
  set R' := T.graftBeforeNew (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn uIn (sweepName base k 1) V.others
    with hR'
  set I := V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links with hI
  set fr := graftFresh m f V.n V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1) with hfr
  have hm' : m' = m.replaceRegion R R' I fr := rfl
  rw [hm']
  have ndAll := C.nd
  have frNames : fr.map Prod.fst =
      V.n :: V.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1]) := by
    rw [hfr,graftFresh_names]
  have ndF : (fr.map Prod.fst).Nodup := by
    rw [frNames]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have kept : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I → macroWord (m.replaceRegion R R' I fr) e = macroWord m e := by
    intro e he eI
    refine macroWord_replaceRegion m R R' I fr e eI fun hf => ?_
    rw [frNames] at hf
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hf
    rcases hf with h | h | h | h | h
    · exact eI (by simp [hI,h])
    · exact eI (by simp [hI,h])
    · exact new 0 (h ▸ he)
    · exact eI (by simp [hI,h])
    · exact new 1 (h ▸ he)
  have reused : ∀ e ∈ [V.n,V.ℓ], macroWord (m.replaceRegion R R' I fr) e = macroWord m e := by
    intro e he
    have mem : (e,m.address e) ∈ fr := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      simp only [hfr,graftFresh,List.mem_append,List.mem_cons,Prod.mk.injEq]
      rcases he with rfl | rfl <;> simp
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF e _ mem (fun _ => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he; simp only [hI,List.mem_cons]; tauto)]
    rfl
  have ymWord : macroWord (m.replaceRegion R R' I fr) (sweepName base k 0) = macroWord m V.y₂ := by
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address V.y₂) (by simp [hfr,graftFresh])
      (fun h => absurd h (new 0))]
    rfl
  have gWord : macroWord (m.replaceRegion R R' I fr) (sweepName base k 1) = macroWord m f.leg := by
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address f.leg) (by simp [hfr,graftFresh])
      (fun h => absurd h (new 1))]
    rfl
  obtain ⟨wℓ,wn,wr,wy,oldW,basedW,wbin,wbout⟩ := C.wordsU
  obtain ⟨vℓ,vn,vy,voldW,vbasedW⟩ := St.wordsV
  set E := [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,uIn,uOut,V.y₁] ++ fs.flatMap leafRibbons with hE
  have ndE : (E ++ ([V.n,V.ℓ,f.hostOut] ++ linkLegs f.leg f.links)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hE,coreNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      leafRibbons,List.count_cons,List.count_append,List.count_nil]; omega
  have EsubOL : ∀ x ∈ E, x ∈ coreNames U (graftNames V) uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons) :=
    mem_of_count_le fun x => by
      simp only [hE,coreNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        leafRibbons,List.count_cons,List.count_append,List.count_nil]; omega
  have kE : ∀ x ∈ E, macroWord (m.replaceRegion R R' I fr) x = macroWord m x := fun x hx =>
    kept x (names x (EsubOL x hx)) (fun h => List.disjoint_of_nodup_append ndE hx h)
  have hinKept : macroWord (m.replaceRegion R R' I fr) f.hostIn = macroWord m f.hostIn := by
    rcases hostPath_last' fs uOut f.hostIn rpath with h | h
    · rw [h]; exact kE _ (by simp [hE])
    · exact kE _ (by simp [hE,h])
  have fsKept : ∀ g ∈ fs, ∀ x ∈ leafRibbons g, macroWord (m.replaceRegion R R' I fr) x = macroWord m x :=
    fun g hg x hx => kE x (by simp only [hE,List.mem_append]; right; exact List.mem_flatMap.mpr ⟨g,hg,hx⟩)
  have hin_host : macroWord m f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord m) _ _ (fs ++ [f]) uOut C.path (C.hosts uOut (by simp)) C.leafHosts f (by simp)
  have legStrand : macroWord m f.leg = [(T.L.strand (!s),false)] := by
    have shape := (C.leaves f (by simp)).1
    rw [shape.chain.1 f.leg (head_mem_linkLegs _ _),hf]
  have othKept : ∀ o ∈ V.others, macroWord (m.replaceRegion R R' I fr) o = macroWord m o := fun o ho =>
    kept o (C.othersIn T o (List.mem_append_right _ ho)) (fun h => othersOut o ho (by
      simp only [hI,List.mem_cons] at h
      rcases h with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨by rw [kE U.ℓ (by simp [hE])]; exact wℓ,by rw [kE U.n (by simp [hE])]; exact wn,
      by rw [kE U.r (by simp [hE])]; exact wr,by rw [kE U.y₂ (by simp [hE]),kE U.y₁ (by simp [hE])]; exact wy,
      by rw [kE U.y₁ (by simp [hE])]; exact oldW,by rw [kE U.y₁ (by simp [hE])]; exact basedW,
      by rw [kE U.bin (by simp [hE])]; exact wbin,by rw [kE U.bout (by simp [hE])]; exact wbout⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · show macroWord _ V.ℓ = _; exact (reused V.ℓ (by simp)).trans vℓ
    · show macroWord _ V.n = _; exact (reused V.n (by simp)).trans vn
    · show macroWord _ (sweepName base k 0) = macroWord _ V.y₁
      rw [ymWord,kE V.y₁ (by simp [hE])]; exact vy
    · show ∀ a ∈ macroWord _ V.y₁, _
      rw [kE V.y₁ (by simp [hE])]; exact voldW
    · show PathChain _ _ (macroWord _ V.y₁)
      rw [kE V.y₁ (by simp [hE])]; exact vbasedW
  · intro o ho
    simp only [graftNext,List.mem_append,List.mem_singleton] at ho
    rcases ho with ho | rfl
    · rw [othKept o ho]; exact St.othersWords o ho
    · rw [gWord]; exact legStrand
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [kE _ (by simp [hE])]; exact C.hosts _ (by simp)
    · rw [kE _ (by simp [hE])]; exact C.hosts _ (by simp)
    · rw [hinKept]; exact hin_host
  · intro g hg
    rw [fsKept g hg g.hostOut (by simp [leafRibbons])]
    exact C.leafHosts g (List.mem_append_left _ hg)
  · intro g hg
    obtain ⟨shape,based⟩ := C.leaves g (List.mem_append_left _ hg)
    exact ⟨LeafShape.congr T shape (fsKept g hg),by rw [fsKept g hg g.input (by simp [leafRibbons])]; exact based⟩

/-- The names after the graft of the last leaf. -/
theorem sweepState2_graft_names (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    (coreNames U (graftNames (graftNext V base k)) uIn ++ (uOut :: fs.flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ U.others ++ (graftNext V base k).others,
      o ∉ coreNames U (graftNames (graftNext V base k)) uIn ++ (uOut :: fs.flatMap leafRibbons)) ∧
    (∀ e ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  set OL := coreNames U (graftNames V) uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons) with hOL
  have ndOL : OL.Nodup := C.nd
  have ymOL : sweepName base k 0 ∉ OL := fun h => new 0 (names _ h)
  have ndYm : (sweepName base k 0 :: OL).Nodup := List.nodup_cons.mpr ⟨ymOL,ndOL⟩
  have cntNew : ∀ x, (coreNames U (graftNames (graftNext V base k)) uIn ++ (uOut :: fs.flatMap leafRibbons)).count x ≤
      (sweepName base k 0 :: OL).count x := fun x => by
    simp only [hOL,coreNames,graftNames,graftNext,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_cons,List.count_append,List.count_nil]; omega
  have s01 : sweepName base k 1 ≠ sweepName base k 0 := fun e => by
    have := (sweepName_injective base e).2; omega
  refine ⟨nodup_of_count_le ndYm cntNew,fun o ho h => ?_,fun e he => ?_⟩
  · have h' := mem_of_count_le cntNew o h
    simp only [graftNext,List.mem_append,List.mem_singleton] at ho
    rcases ho with ho | ho | rfl
    · have oN := C.othersIn T o (List.mem_append_left _ ho)
      rcases List.mem_cons.mp h' with e | h'
      · exact new 0 (e ▸ oN)
      · exact C.others o (List.mem_append_left _ ho) h'
    · have oN := C.othersIn T o (List.mem_append_right _ ho)
      rcases List.mem_cons.mp h' with e | h'
      · exact new 0 (e ▸ oN)
      · exact C.others o (List.mem_append_right _ ho) h'
    · rcases List.mem_cons.mp h' with e | h'
      · exact s01 e
      · exact new 1 (names _ h')
  · rcases Macro.names_replaceRegion_sub m _ _ _ _ e he with h | h
    · rcases C.fresh e h with h | ⟨k',j,hk,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
    · rw [graftFresh_names] at h
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
      have old : ∀ y ∈ m.2.1.map Prod.fst, y < base ∨ ∃ k' j, k' < k + 1 ∧ y = sweepName base k' j := fun y hy => by
        rcases C.fresh y hy with h | ⟨k',j,hk,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
      have hvIn := ((hostPath_append_single fs f uOut vIn).mp C.path).2
      subst hvIn
      rcases h with h | h | h | h | h
      · subst h; exact old _ (names _ (by rw [hOL]; simp [coreNames,graftNames]))
      · subst h; exact old _ (names _ (by rw [hOL]; simp [coreNames,graftNames]))
      · subst h; exact Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩
      · have eOL : e ∈ OL := by
          rw [hOL]
          refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,by simp,?_⟩))
          simp [leafRibbons,h]
        exact old e (names e eOL)
      · subst h; exact Or.inr ⟨k,1,Nat.lt_succ_self k,rfl⟩

/-- **The last leaf, of the shore of the endpoint of degree two, is grafted** (Lemma 14.9): the drawing after the graft
is a state of the sweep of the black leaf petal on the leaves before it, the grafted decoder among the other nodes. -/
theorem sweepState2_graft_next (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    T.SweepState2 (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
        V.others) s U (graftNext V base k) uIn uOut f.hostIn fs base e₀ (k+1)
      (X ++ T.graftNodes f (sweepName base k 0) V.y₂ (sweepName base k 1)) := by
  have C := St.core
  obtain ⟨wU,wV,wO,hs,lh,lv⟩ := T.sweepState2_graft_words m s U V uIn uOut vIn fs f base e₀ k X St hf
  obtain ⟨nd',oth,fr'⟩ := T.sweepState2_graft_names m s U V uIn uOut vIn fs f base e₀ k X St
  have rpath := ((hostPath_append_single fs f uOut vIn).mp C.path).1
  exact ⟨⟨(T.sweepState2_graft_value m s U V uIn uOut vIn fs f base e₀ k X St hf).2,
    T.sweepState2_graft_nodes m s U V uIn uOut vIn fs f base e₀ k X St,rpath,wU,hs,lh,lv,nd',oth,fr',C.empty,
    T.graftSide_vports (!s) _ f.hostIn uIn,T.graftSide_vnames (!s) _ f.hostIn uIn⟩,wV,wO⟩

/-- A sweep state holds for every later step bound. -/
theorem SweepState2.mono {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k k' : ℕ} {X : List MacroVertex}
        (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X)
    (hk : k ≤ k') : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k' X := by
  obtain ⟨C,wV,wO⟩ := St
  refine ⟨⟨C.wf,C.nodes,C.path,C.wordsU,C.hosts,C.leafHosts,C.leaves,C.nd,C.others,fun e he => ?_,C.empty,C.vports,
    C.vnames⟩,wV,wO⟩
  rcases C.fresh e he with h | ⟨k₀,j,h₀,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k₀,j,lt_of_lt_of_le h₀ hk,h⟩

/-- **The sweep of the black leaf petal keeps the value** (Lemma 14.9): from a state of the sweep, the sweep of the
interval keeps the value and ends in a state of the sweep with an empty interval. -/
theorem sweep2_spec (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex),
      fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      macroDenote T.alphabet m = macroDenote T.alphabet (T.sweep2 s base e₀ n k fs m U V uIn vIn) ∧
      ∃ (U' : SlideSide) (V' : GraftSide) (w k' : ℕ) (X' : List MacroVertex),
        T.SweepState2 (T.sweep2 s base e₀ n k fs m U V uIn vIn) s U' V' uIn w w [] base e₀ k' X' := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X len St
      have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have hv : vIn = uOut := St.core.path
      subst hv
      exact ⟨rfl,U,V,vIn,k,X,St⟩
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · have hv : vIn = uOut := St.core.path
        subst hv
        exact ⟨rfl,U,V,vIn,k,X,St⟩
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep2]
      split_ifs with hf
      · have val := (T.sweepCore_afterJ_value m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core hf).1
        have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        obtain ⟨v,rest'⟩ := ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St'
        exact ⟨val.trans v,rest'⟩
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          have val := (T.sweepState2_graft_value m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf').1
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          obtain ⟨v,rest'⟩ := ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂
          exact ⟨val.trans v,rest'⟩
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have val₁ := (T.sweepCore_pass_value m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core hf' ne mates).1
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have val₂ := (T.sweepState2_graft_value _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf').1
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          obtain ⟨v,rest'⟩ := ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          exact ⟨val₁.trans (val₂.trans v),rest'⟩

end ReplayTable

end SymPlGH.Record.Direct
