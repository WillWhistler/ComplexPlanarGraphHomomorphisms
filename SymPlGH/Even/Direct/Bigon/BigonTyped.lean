module

public import SymPlGH.Even.Direct.Typed.TypedSteps
public import SymPlGH.Even.Direct.Bigon.BigonSetup
public import SymPlGH.Even.Direct.Bigon.BigonHostCopy
public import SymPlGH.Even.Direct.Bigon.BigonDelete

/-!
# The steps of the black bigon move keep the route typing

See Section 14. Every step of the writer of the
black bigon move is a typed step (`TypedStep`): the nodes outside its region keep the words at their ports, and its
new nodes are physical coupons of list `1` (COPY, corners, strips, decoders) or grouping junctions on the
concatenated word of their crossings. No step writes an owner recipe with a coupon: the only owners written are the
junctions, whose recipe is a cup, so the clauses on the coupons of owners (the transports, the one-strand clause of
COPY, the strip shapes) hold with nothing to check; every COPY coupon written is a coupon node of list `1`.

* `typedStep_insertHostCopy`, `typedStep_permCopy`, `typedStep_insertStrip`, `typedStep_deleteFace`.
* `typedStep_slideAfterPlane`, `typedStep_slideBeforePlane`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The ribbons listed twice in the ports of a region, apart from its boundary, have both ports in it. -/
theorem count_two_of_perm {P I Bd : List ℕ} (hp : P.Perm (I ++ (I ++ Bd))) (nd : I.Nodup) (out : ∀ x ∈ I, x ∉ Bd) :
    ∀ x ∈ I, P.count x = 2 := by
  intro x hx
  rw [hp.count_eq,List.count_append,List.count_append,List.count_eq_one_of_mem nd hx,
    List.count_eq_zero_of_not_mem (out x hx)]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The insertion of a two-leg COPY node before a corner is a typed step** (Section 14). -/
theorem typedStep_insertHostCopy (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (r bin bout u : ℕ) (sub : [cornerNode (T.L.corner s) r bin bout].Subperm m.2.2)
    (uNew : u ∉ m.2.1.map Prod.fst) :
    TypedStep T R m (T.insertHostCopy m (T.L.corner s) r bin bout u) := by
  refine typedStep_replaceRegion T R m wf _ _ [] _ sub (fun e he => absurd he List.not_mem_nil)
    (fun e he hm => ?_) (fun v hv => ?_)
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    exact absurd (he ▸ hm) uNew
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact P.corner _ _ _ _ _
    · exact P.copy _ _

/-- **The insertion of a strip on the empty word is a typed step** (Section 14): its junctions are cups of the empty
word. -/
theorem typedStep_insertStrip (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ra ra' y y' e₀ : ℕ) (others : List ℕ) (sub : [copyNode T.L (ra :: others)].Subperm m.2.2)
    (fresh : ∀ x ∈ [ra',y,y'], x ∉ m.2.1.map Prod.fst) (nd : [ra',y,y'].Nodup)
    (empty : m.1.word e₀ = []) (he₀ : e₀ < m.1.length) :
    TypedStep T R m (T.insertStrip m s ra ra' y y' e₀ others) := by
  have ndF : ([(ra',m.address ra),(y,e₀),(y',e₀)].map Prod.fst).Nodup := by simpa using nd
  have wy : ∀ z ∈ [y,y'], macroWord (T.insertStrip m s ra ra' y y' e₀ others) z = [] := by
    intro z hz
    unfold insertStrip
    rw [macroWord_replaceRegion_fresh _ _ _ _ _ ndF z e₀ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢; rcases hz with rfl | rfl <;> simp)
      (fun h => absurd h (fresh z (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢; (first | (clear * -; tauto) | tauto))))]
    exact empty
  refine typedStep_replaceRegion T R m wf _ _ [] _ sub (fun e he => absurd he List.not_mem_nil)
    (fun e he hm => ?_) (fun v hv => ?_)
  · exact absurd hm (fresh e (by simpa using he))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact P.copy _ _
    · exact nodeTypedIn_bundle T R _ e₀ e₀ y' [] empty he₀ he₀ (by show m.1.word e₀ = _; rw [empty]; rfl)
        (wy y' (by simp))
    · exact P.strip _ _ _ _ _ _
    · exact nodeTypedIn_unbundle T R _ e₀ e₀ y (fun e => e) [] empty he₀ he₀
        (by show m.1.word e₀ = _; rw [empty]; rfl) (wy y (by simp))
        (fun e he => absurd he List.not_mem_nil)

/-- **The deletion of a black face with two bare corners is a typed step** (Lemma 14.9). -/
theorem typedStep_deleteFace (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm m.2.2)
    (nd : (ℓA :: ℓQ :: h₁ :: h₂ :: (ox ++ oy)).Nodup) :
    TypedStep T R m (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) := by
  have hp : (portList (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy)).Perm
      ([ℓA,ℓQ,h₁,h₂] ++ ([ℓA,ℓQ,h₁,h₂] ++ (ox ++ oy))) := by
    rw [List.perm_iff_count]; intro x
    simp only [deleteFaceNodes,portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,cornerNode,List.map_cons,
      List.map_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil]
    omega
  have ndI : [ℓA,ℓQ,h₁,h₂].Nodup := by
    have := nd.sublist (l₁ := [ℓA,ℓQ,h₁,h₂]) (by simp)
    exact this
  have out : ∀ x ∈ [ℓA,ℓQ,h₁,h₂], x ∉ ox ++ oy := by
    intro x hx hb
    have d := List.disjoint_of_nodup_append (l₁ := [ℓA,ℓQ,h₁,h₂]) (l₂ := ox ++ oy) (by simpa using nd)
    exact d hx hb
  refine typedStep_replaceRegion T R m wf _ _ _ [] sub (count_two_of_perm hp ndI out)
    (fun e he => absurd he List.not_mem_nil) fun v hv => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> exact P.copy _ _

/-- **The slide of a leaf after the corner of `A` to before the corner of `B` is a typed step** (Lemma 14.9): the new
nodes are physical coupons and the decoder node of the leaf, which keeps its input, its leg and the words at them. -/
theorem typedStep_slideAfterPlane (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (sub : (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (_member : f.decoder ∈ T.decoders f.shore) :
    TypedStep T R m (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  set Rg := T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others with hR
  set I := nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f nA rB ℓA ym y₁ b₀ hmid g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  set Bd := others ++ (y₁ :: y₂ :: bin :: bout :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have oCnt : ∀ x, x ∈ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links) → others.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem fun h => othersOut x h hx
  have portsR : (portList Rg).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,slideAfterOld,portList_cons,portList_cons,portList_cons,portList_cons]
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
        rcases hx with h | h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have freshOut : ∀ e ∈ fr.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [names]
    intro e he hm
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    simp only [hI,List.mem_cons]
    rcases he with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd (h ▸ hm) ymNew
    · exact absurd (h ▸ hm) b₀New
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd (h ▸ hm) gNew
  have hmemR : decoderNode f.decoder f.input f.leg ∈ Rg := by
    rw [hR]
    simp [slideAfterOld, FringeLeaf.nodes]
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
    simp [slideFresh, head_mem_linkLegs]
  have step := typedStep_replaceRegion' T R m wf Rg
    (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    I fr sub (count_two_of_perm portsR ndI IBd) freshOut fun v hv => by
      have hdecW : portWords (m.replaceRegion Rg (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout
          b₀ g others) I fr) (decoderNode f.decoder f.input f.leg) =
            portWords m (decoderNode f.decoder f.input f.leg) := by
        refine portWords_congr _ fun p hp => ?_
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact macroWord_replaceRegion m Rg _ I fr f.input inI inFr
        · exact (macroWord_replaceRegion_fresh m Rg _ I fr frNd f.leg _ legFr fun _ => legI).trans
            (macroWord_eq_address m f.leg).symm
      simp only [slideNewNodesAfterPlane,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | hv | rfl
      · exact Or.inr (P.copy _ _)
      · exact Or.inr (P.strip _ _ _ _ _ _)
      · exact Or.inr (P.corner _ _ _ _ _)
      · exact P.leaf_carried m _ Rg (slideLeafBefore f y₁ ym g bin b₀) hmemR hdecW v hv
      · exact Or.inr (P.corner _ _ _ _ _)
  exact step.trans T (typedStep_rename T R _ _ (Equiv.swap b₀ bin).injective)

/-- **The slide of a leaf before the corner of `A` to after the corner of `B` is a typed step** (Lemma 14.9): the new
nodes are physical coupons and the decoder node of the leaf, which keeps its input, its leg and the words at them. -/
theorem typedStep_slideBeforePlane (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (f : FringeLeaf) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (sub : (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (_member : f.decoder ∈ T.decoders f.shore) :
    TypedStep T R m (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  set Rg := T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others with hR
  set I := nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f nA rB ℓA ym y₂ b₀ hmid g with hfr
  set legs := linkLegs f.leg f.links with hlegs
  have names : fr.map Prod.fst = nA :: rB :: ℓA :: ym :: b₀ :: (legs ++ [g]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  set Bd := others ++ (y₁ :: y₂ :: bin :: bout :: hin :: hout :: leafOld f) with hBd
  have sub' := fun (l' : List ℕ) (h : ∀ x, l'.count x ≤ (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout ::
      b₀ :: g :: hin :: hmid :: f.input :: (legs ++ chainYs f.links)).count x) => nodup_of_count_le nd h
  have leafOldEq : leafOld f = f.input :: chainYs f.links := rfl
  have oCnt : ∀ x, x ∈ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (legs ++ chainYs f.links) → others.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem fun h => othersOut x h hx
  have portsR : (portList Rg).Perm (I ++ (I ++ Bd)) := by
    have lp := List.perm_iff_count.mp (leafNodes_portList T f)
    rw [List.perm_iff_count]; intro x
    have c := lp x
    rw [hR,slideBeforeOldPlane,portList_cons,portList_cons,portList_cons,portList_append]
    simp only [ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,List.map_append,portList,List.flatMap_cons,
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
        rcases hx with h | h | h | h | h <;> simp [h])
    · have nd₂ := sub' (y₁ :: y₂ :: bin :: bout :: hin :: hout :: f.input :: chainYs f.links ++ I)
        (fun z => by simp only [hI,List.count_cons,List.count_append,List.count_nil]; omega)
      exact List.disjoint_of_nodup_append nd₂ hb hx
  have freshOut : ∀ e ∈ fr.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [names]
    intro e he hm
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    simp only [hI,List.mem_cons]
    rcases he with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd (h ▸ hm) ymNew
    · exact absurd (h ▸ hm) b₀New
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd (h ▸ hm) gNew
  have hmemR : decoderNode f.decoder f.input f.leg ∈ Rg := by
    rw [hR]
    simp [slideBeforeOldPlane, FringeLeaf.nodes]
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
    simp [slideFresh, head_mem_linkLegs]
  have step := typedStep_replaceRegion' T R m wf Rg
    (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    I fr sub (count_two_of_perm portsR ndI IBd) freshOut fun v hv => by
      have hdecW : portWords (m.replaceRegion Rg (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g
          others) I fr) (decoderNode f.decoder f.input f.leg) = portWords m (decoderNode f.decoder f.input f.leg) := by
        refine portWords_congr _ fun p hp => ?_
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact macroWord_replaceRegion m Rg _ I fr f.input inI inFr
        · exact (macroWord_replaceRegion_fresh m Rg _ I fr frNd f.leg _ legFr fun _ => legI).trans
            (macroWord_eq_address m f.leg).symm
      simp only [slideNewNodesPlane,List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | rfl | hv
      · exact Or.inr (P.copy _ _)
      · exact Or.inr (P.strip _ _ _ _ _ _)
      · exact Or.inr (P.corner _ _ _ _ _)
      · exact Or.inr (P.corner _ _ _ _ _)
      · exact P.leaf_carried m _ Rg (slideLeaf f ym y₂ g b₀ bout) hmemR hdecW v hv
  exact step.trans T (typedStep_rename T R _ _ (Equiv.swap b₀ bout).injective)

end ReplayTable

end SymPlGH.Record.Direct
