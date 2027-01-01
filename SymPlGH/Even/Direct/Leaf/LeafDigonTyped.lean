module

public import SymPlGH.Even.Direct.Leaf.LeafDigonSweepSpec
public import SymPlGH.Even.Direct.Leaf.LeafPetalTyped

/-!
# The sweep of a black leaf petal whose hub has degree two keeps the typing of the route

See Section 14. Every step of the sweep of the digon is a typed
step: the graft of a leaf just after the corner of the hub (`typedStep_graftAfter`), the pass of a leaf over the rest of
the interval and the graft of the passed leaf just before the corner of the leaf (`sweepT_typed`).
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

/-- **The graft of a leaf after the corner of `A` is a typed step** (Lemma 14.9): the COPY node, the strip, the corner
and the strips of the grafted decoder are physical, and its decoder node is that of the leaf, with the words at its
input and its leg. -/
theorem typedStep_graftAfter (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (_member : f.decoder ∈ T.decoders f.shore) :
    TypedStep T R m (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  set Rg := T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others with hR
  set I := nA :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := graftFresh m f nA ℓA ym y₁ g with hfr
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
    rw [hR,graftAfterOld,portList_cons,portList_cons,portList_cons]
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
    simp [graftAfterOld, FringeLeaf.nodes]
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
  exact typedStep_replaceRegion' T R m wf Rg (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others)
    I fr sub (count_two_of_perm portsR ndI IBd) freshOut fun v hv => by
      simp only [graftAfterNew,graftNodes,List.mem_cons] at hv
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

/-- **The graft of the first leaf, of the shore of the hub, just after the corner of the hub is a typed step.** -/
theorem sweepStateT_after_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : GraftSide)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    TypedStep T R m (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
      (sweepName base k 1) U.others) := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have member := (C.leaves f List.mem_cons_self).1.member
  obtain ⟨fin,-⟩ := C.path
  subst fin
  obtain ⟨nd,oth,sub⟩ := T.sweepStateT_after_data m s U V uIn vIn f rest base e₀ k X St
  exact T.typedStep_graftAfter R P m C.wf s f _ _ _ _ _ _ _ _ _ _ sub rfl rfl nd oth (new 0) (new 1) member

/-- **The pass of the first leaf, of the shore of the leaf, over the rest of the interval is a typed step.** -/
theorem sweepStateT_pass_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : GraftSide)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) :
    TypedStep T R m (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) := by
  have C := St.core
  obtain ⟨hin,path⟩ := C.path
  subst hin
  obtain ⟨hn,ndOld,ℓOld,aOld,freshNew,ndFresh⟩ :=
    T.sweepEnds_pass_data m (!s) _ _ _ vIn f rest base e₀ k X C hf
  exact T.typedStep_passOpt R P m C.wf (!s) _ rest _ _ _ _ _ _ _ e₀ _ hn path ndOld
    (fun g hg => (C.leaves g (List.mem_cons_of_mem _ hg)).1.member) ℓOld aOld freshNew ndFresh C.empty.1 C.empty.2

/-- **The graft of the last leaf just before the corner of the leaf is a typed step.** -/
theorem sweepStateT_graft_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (s : Bool) (U V : GraftSide)
    (uIn uOut : ℕ) (fs : List FringeLeaf) (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    TypedStep T R m (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
      (sweepName base k 1) V.others) := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have member := (C.leaves f (List.mem_append_right _ List.mem_cons_self)).1.member
  obtain ⟨nd,oth,sub⟩ := T.sweepStateT_graft_data m s U V uIn uOut fs f base e₀ k X St
  exact T.typedStep_graftBefore R P m C.wf (!s) f _ _ _ _ _ _ _ _ _ _ sub rfl rfl nd oth (new 0) (new 1) member

/-- **The sweep of the digon is a typed step** (Lemmas 14.9 and 14.34). -/
theorem sweepT_typed (R : RouteTyping) (P : T.PhysicalOne R) (s : Bool) (base e₀ : ℕ)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X →
      TypedStep T R m (T.sweepT s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _; exact typedStep_refl T R m
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St
      rcases fs with _ | ⟨f,rest⟩
      · exact typedStep_refl T R m
      have lenRest : rest.length ≤ n := by simpa using len
      simp only [sweepT]
      split_ifs with hf
      · have st₀ := T.sweepStateT_after_typed R P m s U V uIn uOut vIn f rest base e₀ k X St
        have St' := T.sweepStateT_after_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        exact st₀.trans T (ih (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _ lenRest St')
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        have stP := T.sweepStateT_pass_typed R P m s U V uIn uOut vIn f rest base e₀ k X St hf'
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := St.core.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath]
          have St₁ : T.SweepStateT m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          have stG := T.sweepStateT_graft_typed R P m s U V uIn uOut [] f base e₀ (k+1) X St₁
          have St₂ := T.sweepStateT_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          exact stG.trans T (ih (k+2) [] _ U (graftNext V base (k+1)) uIn uOut f.hostIn _ (Nat.zero_le _) St₂)
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          rw [p0] at stP
          simp only [p0]
          obtain ⟨-,St₁⟩ := T.sweepStateT_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          have stG := T.sweepStateT_graft_typed R P _ s U V uIn f.hostIn
            (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) base e₀ (k+1) _ St₁
          have St₂ := T.sweepStateT_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          exact (stP.trans T stG).trans T (ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂)

end ReplayTable

end SymPlGH.Record.Direct
