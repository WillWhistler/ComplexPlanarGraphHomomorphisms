module

public import SymPlGH.Even.Direct.Leaf.LeafPetalIdentity
public import SymPlGH.Even.Direct.Leaf.LeafPetalClose
public import SymPlGH.Even.Direct.Bigon.BigonCloseTyped

/-!
# The writer of the black leaf petal keeps the typing of the route

See Section 14. Every step of the writer of the black leaf petal is
a typed step: the graft of a leaf before the corner of the face at the leaf (`typedStep_graftBefore`), the sweep
(`sweep2_typed`), the closing (`close2_typed`) and the preparation (`tag2Prepare_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The graft of a leaf before the corner of `A` is a typed step** (Lemma 14.9): the COPY node, the strip, the
corner and the strips of the grafted decoder are physical, and its decoder node is that of the leaf, with the words at
its input and its leg. -/
theorem typedStep_graftBefore (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (_member : f.decoder ∈ T.decoders f.shore) :
    TypedStep T R m (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  set Rg := T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others with hR
  set I := nA :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := graftFresh m f nA ℓA ym y₂ g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: ℓA :: ym :: (legs ++ [g]) := by rw [hfr,graftFresh_names]
  set Bd := others ++ (y₁ :: y₂ :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have portsR : (portList Rg).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,graftBeforeOld,portList_cons,portList_cons,portList_append]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,portList,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,fin,fout,hI,hBd,
      leafOldEq,hlegs] at c ⊢
    omega
  have ndI : I.Nodup := sub' _ fun x => by
    simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega
  have IBd : ∀ x ∈ I, x ∉ Bd := by
    intro x hx hb
    rcases List.mem_append.mp hb with hb | hb
    · exact othersOut x hb (by
        simp only [hI,List.mem_cons] at hx
        simp only [List.mem_cons,List.mem_append]
        rcases hx with h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have freshOut : ∀ e ∈ fr.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [names]
    intro e he hm
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    simp only [hI,List.mem_cons]
    rcases he with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hm) ymNew
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  have hmemR : decoderNode f.decoder f.input f.leg ∈ Rg := by
    rw [hR]
    simp [graftBeforeOld, FringeLeaf.nodes]
  have inM : f.input ∈ m.2.1.map Prod.fst :=
    wf.ports _ (sub.subset hmemR) (f.input, false) (by simp [decoderNode])
  have inI : f.input ∉ I := fun h => IBd f.input h (by rw [hBd, leafOldEq]; simp)
  have inFr : f.input ∉ fr.map Prod.fst := fun h => inI (freshOut f.input h inM)
  have frNd : (fr.map Prod.fst).Nodup := by
    rw [names]
    exact sub' _ fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have legI : f.leg ∈ I := by
    rw [hI]
    simp [hlegs, head_mem_linkLegs]
  have legFr : (f.leg, m.address f.leg) ∈ fr := by
    rw [hfr]
    simp [graftFresh, head_mem_linkLegs]
  exact typedStep_replaceRegion' T R m wf Rg (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others)
    I fr sub (count_two_of_perm portsR ndI IBd) freshOut fun v hv => by
      simp only [graftBeforeNew,graftNodes,List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | rfl | hv
      · exact Or.inr (P.copy _ _)
      · exact Or.inr (P.strip _ _ _ _ _ _)
      · exact Or.inr (P.corner _ _ _ _ _)
      · refine Or.inl ⟨_, hmemR, rfl, portWords_congr _ fun p hp => ?_⟩
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact macroWord_replaceRegion m Rg _ I fr f.input inI inFr
        · exact (macroWord_replaceRegion_fresh m Rg _ I fr frNd f.leg _ legFr fun _ => legI).trans
            (macroWord_eq_address m f.leg).symm
      · exact Or.inr (P.links _ f.shore f.leg _ v hv)

/-- **The slide of a leaf of the shore of the hub is a typed step.** -/
theorem sweepState2_after_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U : SlideSide)
    (V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    TypedStep T R m (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
      U.bout (sweepName base k 1) (sweepName base k 2) U.others) := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have member := (C.leaves f List.mem_cons_self).1.member
  obtain ⟨hin,-⟩ := C.path
  subst hin
  obtain ⟨nd,oth,sub⟩ := T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X C
  exact T.typedStep_slideAfterPlane R P m C.wf s f _ _ _ _ _ _ _ _ _ _ _ _ _ _ sub rfl rfl nd oth (new 0) (new 1)
    (new 2) member

/-- **The slide of a leaf of the shore of the hub followed by the junction after its visit is a typed step.** -/
theorem sweepState2_afterJ_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U : SlideSide)
    (V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    TypedStep T R m (T.slideAfterJ m s f U uIn base k e₀) := by
  have st₀ := T.sweepState2_after_typed R P m s U V uIn uOut vIn f rest base e₀ k X St
  have C := (T.sweepState2_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf).core
  exact st₀.trans T (C.junction_typed T R P f.shore _ _ _ _ (sweepName base k 3) _
    (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1) U.bin _)
    (T.sweepCore_afterJ_new m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core))

/-- **The pass of the first leaf over the rest of the interval is a typed step.** -/
theorem sweepState2_pass_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U : SlideSide)
    (V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) :
    TypedStep T R m (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) := by
  have C := St.core
  obtain ⟨hin,path⟩ := C.path
  subst hin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ := T.sweepCore_pass_data m s U _ _ _ uIn vIn f rest base e₀ k X C hf
  exact T.typedStep_passOpt R P m C.wf (!s) _ rest _ _ _ _ _ _ _ e₀ _ hn path ndOld
    (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1.member) ℓOld aOld freshNew ndFresh C.empty.1 C.empty.2

/-- **The graft of the last leaf at the leaf is a typed step.** -/
theorem sweepState2_graft_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U : SlideSide)
    (V : GraftSide) (uIn uOut : ℕ) (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState2 m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    TypedStep T R m (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
      (sweepName base k 1) V.others) := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have member := (C.leaves f (List.mem_append_right _ List.mem_cons_self)).1.member
  obtain ⟨nd,oth,sub⟩ := T.sweepState2_graft_data m s U V uIn uOut fs f base e₀ k X St
  exact T.typedStep_graftBefore R P m C.wf (!s) f _ _ _ _ _ _ _ _ _ _ sub rfl rfl nd oth (new 0) (new 1) member

/-- **The sweep of the black leaf petal is a typed step** (Lemmas 14.9 and 14.34). -/
theorem sweep2_typed (R : RouteTyping) (P : T.PhysicalOne R) (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      TypedStep T R m (T.sweep2 s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; exact typedStep_refl T R m
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · exact typedStep_refl T R m
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweep2]
      split_ifs with hf
      · have st₀ := T.sweepState2_afterJ_typed R P m s U V uIn uOut vIn f rest base e₀ k X St hf
        have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        exact st₀.trans T (ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St')
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        have stP := T.sweepState2_pass_typed R P m s U V uIn uOut vIn f rest base e₀ k X St hf'
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have stG := T.sweepState2_graft_typed R P m s U V uIn uOut [] f base e₀ (k+1) X St₁
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          exact stG.trans T (ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          rw [p0] at stP
          simp only [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have stG := T.sweepState2_graft_typed R P _ s U V uIn f.hostIn
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) base e₀ (k+1) _ St₁
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          exact (stP.trans T stG).trans T (ih (k+2) _ _ U _ uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂)

/-- **The closing of the black leaf petal is a typed step** (Lemma 14.9). -/
theorem close2_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide)
    (uIn w base e₀ k : ℕ) (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    TypedStep T R m (T.close2 m s U V uIn w base k e₀) := by
  have C := St.core
  obtain ⟨uℓ,un,ur,uy,uold,ubased,-,-⟩ := C.wordsU
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := St.wordsV
  have names : ∀ x ∈ coreNames U (graftNames V) uIn ++ [w], x ∈ m.2.1.map Prod.fst := fun x hx =>
    C.namesIn T x (by simpa using hx)
  have ndAll : (coreNames U (graftNames V) uIn ++ [w]).Nodup := by simpa using C.nd
  have othOut : ∀ o ∈ U.others ++ V.others, o ∉ coreNames U (graftNames V) uIn ++ [w] := fun o ho h =>
    C.others o ho (by simpa using h)
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (coreNames U (graftNames V) uIn ++ [w]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have ndV : (V.others ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup := by
    have h₁ := sub [V.n,V.ℓ,V.y₁,V.y₂] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOV,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_right _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])
  have ndU : (U.r :: U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.r,U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,(List.nodup_cons.mp h₁).2,fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.nodup_cons.mp h₁).1 hb
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      exact othOut a (List.mem_append_left _ ha) (by rcases hb with rfl | rfl | rfl | rfl <;> simp [coreNames])
  -- the clearing of the stem of `V`
  have hnV : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ (T.sideNodes s U uIn w ++ [cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X)) := by
    refine C.nodes.trans ?_
    simp only [sideNodes,graftSideNodes,GraftSide.asSide,List.flatMap_nil,List.append_nil,List.cons_append,
      List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have st₁ := T.clearSide_typed R P m C.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn vy vold
    vbased C.fresh C.empty.1 C.empty.2
  have spec₁ := T.clearSide_spec m C.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    St.othersWords vy vold vbased C.fresh C.empty.1 C.empty.2 mates
  simp only [GraftSide.asSide] at spec₁ st₁
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,ndox,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ st₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁ ndox
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k C.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (C.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x :=
    fun x hx => keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])) (vnOut x hx)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord m o := fun o ho =>
    (keep₁ o (C.othersIn T o (List.mem_append_left _ ho)) fun e => othOut o (List.mem_append_left _ ho)
      (by rw [e]; simp [coreNames,graftNames])).2
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++ (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [sideNodes,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have w₁ := fun x hx => (k₁ x hx).2
  have wOU' : ∀ o ∈ U.r :: U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [w₁ _ (by simp)]; exact ur
    · rw [kO₁ o ho]; exact wOU o ho
  have st₂ := T.clearSide_typed R P m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
    (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un)
    (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
    (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,ndoy,legsNe₂,-,-⟩ :=
    T.clearSide_spec m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
      (by rw [w₁ U.ℓ (by simp)]; exact uℓ) (by rw [w₁ U.n (by simp)]; exact un) wOU'
      (by rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy)
      (by rw [w₁ U.y₁ (by simp)]; exact uold) (by rw [w₁ U.y₁ (by simp)]; exact ubased) fresh₁ emp₁ len₁ mates
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ st₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂ ndoy
  -- the deletion of the face
  have unOut : ∀ x ∈ [V.ℓ,uIn,w], x ≠ U.n := by
    have h₁ := sub [U.n,V.ℓ,uIn,w] fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => names x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [coreNames,graftNames])
  have away : ∀ o ∈ ox ++ oy, o ∉ [V.ℓ,U.ℓ,uIn,w] := fun o ho h => by
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ four o h)
    · obtain ⟨j,hj⟩ := legsJ₂ o ho
      exact newK₁ j (hj ▸ four o h)
  have nd4 : [V.ℓ,U.ℓ,uIn,w].Nodup := sub _ fun x => by
    simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have subp : (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy).Subperm m₂.2.2 := by
    have p : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++
        ([cornerNode (T.L.corner s) U.r U.bin U.bout] ++ X ++ J₁ ++ J₂)) := by
      refine n₂.trans ?_
      simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil]; omega
    exact (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  have disj : ∀ a ∈ ox, ∀ b ∈ oy, a ≠ b := fun a ha b hb e => by
    obtain ⟨j,hj⟩ := legsJ₁ a ha
    obtain ⟨j',hj'⟩ := legsJ₂ b hb
    have := (sweepName_injective base (hj.symm.trans (e.trans hj'))).1
    omega
  have ndAll' : ([V.ℓ,U.ℓ,uIn,w] ++ (ox ++ oy)).Nodup :=
    List.nodup_append.mpr ⟨nd4,List.nodup_append.mpr ⟨ndox,ndoy,disj⟩,fun a ha b hb e => away b hb (e ▸ ha)⟩
  have e : T.close2 m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  exact (st₁.trans T st₂).trans T (T.typedStep_deleteFace R P m₂ wf₂ (!s) V.ℓ U.ℓ uIn w ox oy subp
    (by simpa using ndAll'))

/-- **The preparation of the black leaf petal keeps the route typing** (Lemmas 14.9 and 14.34). -/
theorem tag2Prepare_typed (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (R : RouteTyping) (P : T.PhysicalOne R) :
    TypedStep T R m (T.tag2Prepare M hostIn legs root stem fringe d b m) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,t₄⟩ :=
    T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,-,-,-,-,-,-,t₅⟩ :=
    T.tag2_leafStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,t₈⟩ :=
    T.tag2_yStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  exact (t₄ R P).trans T ((t₅ R P).trans T (t₈ R P))

end ReplayTable

end SymPlGH.Record.Direct
