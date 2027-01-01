module

public import SymPlGH.Even.Direct.SweepEndsPass
public import SymPlGH.Even.Direct.Leaf.LeafPetalGraft

/-!
# The sweep of a black leaf petal whose hub has degree two

Lemmas 14.9 and 14.11: if the hub has degree two, the whole component is a
digon. Lemma 14.9 applies to its two-corner black host, giving two pure roots and one factor `q^(-1)`; in either case
the now adjacent leaf slides to the bare surviving corner of its shore. When the hub has degree two
the core component is the
bigon itself, and both endpoints have degree two. Both are prepared as endpoints of degree two (`GraftSide`): a COPY
node on its one leg and the legs of its grafted decoders, one strip on the stem of its corner, and the corner. In the
sweep (`sweepT`) a leaf of the shore of the hub is grafted onto the COPY node of the hub just after its corner
(`graftAfter`); a leaf of the other shore passes the rest of the interval and is grafted onto the COPY node of the leaf
just before its corner (`graftBefore`).

`SweepStateT` is the state of this sweep: a state with both ends given by their nodes (`SweepEnds`), whose ends are the
two endpoints of degree two, with the words of their strips, the strand words of their other legs and the host word of
the ribbon closing the face. Each step keeps it and the value (`sweepStateT_after_next`, `sweepStateT_pass_next`,
`sweepStateT_graft_next`), and the sweep keeps the value and ends in such a state with an empty interval, whose
endpoints are those of `sweepEndT` (`sweepT_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The named ribbons of the two endpoints of degree two of the digon and the ribbon closing the face. -/
def digonNames (U V : GraftSide) (uIn : ℕ) : List ℕ := graftNames U ++ graftNames V ++ [uIn]

/-- The endpoint of the hub after the graft of a leaf just after its corner at the step `k`: its strip cut at `y_m`, the
new leg `g` first among the other legs of its COPY node. -/
def graftNextAfter (U : GraftSide) (base k : ℕ) : GraftSide :=
  { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others }

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state of the sweep of a black leaf petal whose hub has degree two** (Lemma 14.9): a state with both ends given
by their nodes, the endpoint `U` of the hub (corner `uIn → uOut`) and the endpoint `V` of the leaf (corner
`vIn → uIn`), with the words of their strips, the strand words of the other legs of their COPY nodes and the host word
of `uIn`. -/
structure SweepStateT (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (base e₀ k : ℕ) (X : List MacroVertex) : Prop where
  core : T.SweepEnds m (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) V vIn uIn) (digonNames U V uIn)
    (U.others ++ V.others) uOut vIn fs base e₀ k X
  wordsU : T.GraftSideWords (macroWord m) s U
  wordsV : T.GraftSideWords (macroWord m) (!s) V
  othersU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]
  othersV : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]
  hostIn : macroWord m uIn = [(T.L.host,false)]
  othersNd : (U.others ++ V.others).Nodup

/-- The port list of the two ends of the digon, written out. -/
theorem portList_digonEnds (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) :
    portList (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) V vIn uIn) =
      U.n :: (U.others ++ [U.ℓ,U.y₁,U.n,U.y₂,U.ℓ,uIn,uOut]) ++
        V.n :: (V.others ++ [V.ℓ,V.y₁,V.n,V.y₂,V.ℓ,vIn,uIn]) := by
  rw [portList_append,T.portList_graftSideNodes,T.portList_graftSideNodes]

/-- The ports of the two endpoints are their named ribbons, their other legs, `uOut` and `vIn`. -/
theorem digonEnds_eports (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) :
    ∀ x ∈ portList (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) V vIn uIn),
      x ∈ digonNames U V uIn ∨ x ∈ U.others ++ V.others ∨ x = uOut ∨ x = vIn := by
  intro x hx
  rw [T.portList_digonEnds] at hx
  simp only [digonNames,graftNames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢
  tauto

/-- The digon names and other ribbons are ports of the two ends. -/
theorem digonEnds_enames (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) :
    ∀ x ∈ digonNames U V uIn ++ (U.others ++ V.others),
      x ∈ portList (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) V vIn uIn) := by
  intro x hx
  rw [T.portList_digonEnds]
  simp only [digonNames,graftNames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢
  tauto

/-- The output `uOut` is a port of the two ends. -/
theorem digonEnds_uOutIn (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) :
    uOut ∈ portList (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) V vIn uIn) := by
  rw [T.portList_digonEnds]; simp

/-- A sweep state holds for any later step bound. -/
theorem SweepStateT.mono {m : Macro} {s : Bool} {U V : GraftSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k k' : ℕ} {X : List MacroVertex} (St : T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X) (hk : k ≤ k') :
    T.SweepStateT m s U V uIn uOut vIn fs base e₀ k' X := by
  obtain ⟨C,wU,wV,oU,oV,hI,oN⟩ := St
  refine ⟨⟨C.wf,C.nodes,C.path,C.hosts,C.leafHosts,C.leaves,C.nd,C.others,fun e he => ?_,C.empty,C.eports,C.enames,
    C.uOutIn⟩,wU,wV,oU,oV,hI,oN⟩
  rcases C.fresh e he with h | ⟨k₀,j,h₀,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k₀,j,lt_of_lt_of_le h₀ hk,h⟩

/-! ## A leaf of the shore of the hub is grafted just after the corner of the hub -/

/-- The data of the graft of the first leaf, of the shore of the hub, just after the corner of the hub. -/
theorem sweepStateT_after_data (m : Macro) (s : Bool) (U V : GraftSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    (U.n :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: sweepName base k 1 :: uIn :: f.hostIn ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup ∧
    (∀ o ∈ U.others, o ∉ U.n :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: sweepName base k 1 :: uIn ::
      f.hostIn :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)) ∧
    (T.graftAfterOld s f U.ℓ U.n U.y₁ U.y₂ uIn f.hostIn U.others).Subperm m.2.2 := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  have ndAll := C.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have cnt : ∀ x, ([U.n,U.ℓ,U.y₁,U.y₂,f.hostOut,uIn,f.hostIn,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (digonNames U V uIn ++ (f.hostIn :: (f.hostOut :: f.input :: (linkLegs f.leg f.links ++
        f.links.flatMap fun l => [l.1,l.2.1]) ++ rest.flatMap leafRibbons))).count x := fun x => by
    simp only [digonNames,graftNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have ndL0 := nodup_of_count_le ndAll cnt
  have L0names : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,f.hostOut,uIn,f.hostIn,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links), x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (by
      have := mem_of_count_le cnt x hx
      simpa [leafRibbons] using this)
  have s01 : sweepName base k 0 ≠ sweepName base k 1 := fun e => by
    have := (sweepName_injective base e).2; omega
  have ndBig : (sweepName base k 0 :: sweepName base k 1 :: ([U.n,U.ℓ,U.y₁,U.y₂,f.hostOut,uIn,f.hostIn,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links))).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨s01,fun h => new 0 (L0names _ h)⟩,fun h => new 1 (L0names _ h),ndL0⟩
  have cnt' : ∀ x, (U.n :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: sweepName base k 1 :: uIn ::
      f.hostIn :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (sweepName base k 0 :: sweepName base k 1 :: ([U.n,U.ℓ,U.y₁,U.y₂,f.hostOut,uIn,f.hostIn,f.input] ++
        (linkLegs f.leg f.links ++ chainYs f.links))).count x := fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨nodup_of_count_le ndBig cnt',fun o ho h => ?_,?_⟩
  · have oN : o ∈ m.2.1.map Prod.fst := C.othersIn T o (List.mem_append_left _ ho)
    have oOut := C.others o (List.mem_append_left _ ho)
    have h' := mem_of_count_le cnt' o h
    simp only [List.mem_cons] at h'
    rcases h' with e | e | h'
    · exact new 0 (e ▸ oN)
    · exact new 1 (e ▸ oN)
    · exact oOut (by simpa [leafRibbons] using mem_of_count_le cnt o h')
  · have p : (T.graftAfterOld s f U.ℓ U.n U.y₁ U.y₂ uIn f.hostIn U.others ++
        (T.graftSideNodes (!s) V vIn uIn ++ rest.flatMap (FringeLeaf.nodes T) ++ X)).Perm
        (T.graftSideNodes s U uIn f.hostIn ++ T.graftSideNodes (!s) V vIn uIn ++
          (f :: rest).flatMap (FringeLeaf.nodes T) ++ X) := by
      rw [List.perm_iff_count]; intro v
      simp only [graftAfterOld,graftSideNodes,List.flatMap_cons,List.count_append,List.count_cons,List.cons_append,
        List.nil_append,List.count_nil]; omega
    exact (List.sublist_append_left _ _).subperm.trans (p.trans C.nodes.symm).subperm

/-- **The first leaf, of the shore of the hub, is grafted just after the corner of the hub** (Lemma 14.9): the value is
kept and the drawing is well formed. -/
theorem sweepStateT_after_value (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn
      f.hostIn f.hostOut (sweepName base k 1) U.others) ∧
    (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
      U.others).WellFormed := by
  have C := St.core
  obtain ⟨fin,-⟩ := C.path
  subst fin
  obtain ⟨nd,othersOut,sub⟩ := T.sweepStateT_after_data m s U V uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨wℓ,wn,wy,oldW,-⟩ := St.wordsU
  have shape := (C.leaves f List.mem_cons_self).1
  exact T.macroDenote_graftAfter m C.wf s f hf U.ℓ U.n U.y₁ U.y₂ _ uIn f.hostIn f.hostOut _ (macroWord m U.y₁)
    U.others sub rfl rfl nd othersOut (new 0) (new 1) wℓ wn St.hostIn (C.hosts _ List.mem_cons_self)
    (C.leafHosts f List.mem_cons_self) rfl wy oldW shape.member shape.flags shape.chain shape.oldInput

/-- The nodes after the graft of the first leaf just after the corner of the hub. -/
theorem sweepStateT_after_nodes (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
      U.others).2.2.Perm (T.graftSideNodes s (graftNextAfter U base k) uIn f.hostOut ++
        T.graftSideNodes (!s) V vIn uIn ++ rest.flatMap (FringeLeaf.nodes T) ++
        (X ++ T.graftNodes f U.y₁ (sweepName base k 0) (sweepName base k 1))) := by
  have C := St.core
  obtain ⟨fin,-⟩ := C.path
  subst fin
  obtain ⟨-,-,sub⟩ := T.sweepStateT_after_data m s U V uIn vIn f rest base e₀ k X St
  set R := T.graftAfterOld s f U.ℓ U.n U.y₁ U.y₂ uIn f.hostIn U.others with hR
  set Y := T.graftSideNodes (!s) V vIn uIn ++ rest.flatMap (FringeLeaf.nodes T) ++ X with hY
  have pR : (R ++ Y).Perm m.2.2 := by
    refine List.Perm.trans ?_ C.nodes.symm
    rw [List.perm_iff_count]; intro v
    simp only [hR,hY,graftAfterOld,graftSideNodes,List.flatMap_cons,List.count_append,List.count_cons,
      List.cons_append,List.nil_append,List.count_nil]; omega
  have pE : (eraseAll m.2.2 R).Perm Y := (List.perm_append_right_iff R).mp
    (((eraseAll_append_perm m.2.2 R sub).trans pR.symm).trans List.perm_append_comm)
  show (eraseAll m.2.2 R ++ T.graftAfterNew s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut
    (sweepName base k 1) U.others).Perm _
  refine (pE.append_right _).trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [hY,graftAfterNew,graftNextAfter,graftSideNodes,List.count_append,List.count_cons,List.cons_append,
    List.nil_append,List.count_nil]; omega

/-- The words after the graft of the first leaf just after the corner of the hub: the strip of the hub is cut at `y_m`,
which reads the word of `y₁`, and the new leg `g` reads the strand of the leaf. -/
theorem sweepStateT_after_words (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    let m' := T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
      U.others
    T.GraftSideWords (macroWord m') s (graftNextAfter U base k) ∧ T.GraftSideWords (macroWord m') (!s) V ∧
    (∀ o ∈ (graftNextAfter U base k).others, macroWord m' o = [(T.L.strand s,false)]) ∧
    (∀ o ∈ V.others, macroWord m' o = [(T.L.strand (!s),false)]) ∧
    macroWord m' uIn = [(T.L.host,false)] ∧
    (∀ e ∈ [f.hostOut,vIn], macroWord m' e = [(T.L.host,false)]) ∧
    (∀ g ∈ rest, macroWord m' g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ rest, T.LeafShape (macroWord m') g ∧ PathChain T.letterPath 1 (macroWord m' g.input)) := by
  intro m'
  have C := St.core
  obtain ⟨fin,rpath⟩ := C.path
  subst fin
  obtain ⟨nd,othersOut,-⟩ := T.sweepStateT_after_data m s U V uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  set R := T.graftAfterOld s f U.ℓ U.n U.y₁ U.y₂ uIn f.hostIn U.others with hR
  set R' := T.graftAfterNew s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut (sweepName base k 1) U.others
    with hR'
  set I := U.n :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links with hI
  set fr := graftFresh m f U.n U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) with hfr
  have hm' : m' = m.replaceRegion R R' I fr := rfl
  rw [hm']
  have ndAll := C.nd
  have frNames : fr.map Prod.fst =
      U.n :: U.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1]) := by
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
  have reused : ∀ e ∈ [U.n,U.ℓ], macroWord (m.replaceRegion R R' I fr) e = macroWord m e := by
    intro e he
    have mem : (e,m.address e) ∈ fr := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      simp only [hfr,graftFresh,List.mem_append,List.mem_cons,Prod.mk.injEq]
      rcases he with rfl | rfl <;> simp
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF e _ mem (fun _ => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he; simp only [hI,List.mem_cons]; tauto)]
    rfl
  have ymWord : macroWord (m.replaceRegion R R' I fr) (sweepName base k 0) = macroWord m U.y₁ := by
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address U.y₁) (by simp [hfr,graftFresh])
      (fun h => absurd h (new 0))]
    rfl
  have gWord : macroWord (m.replaceRegion R R' I fr) (sweepName base k 1) = macroWord m f.leg := by
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address f.leg) (by simp [hfr,graftFresh])
      (fun h => absurd h (new 1))]
    rfl
  obtain ⟨uℓ,un,uy,uoldW,ubasedW⟩ := St.wordsU
  obtain ⟨vℓ,vn,vy,voldW,vbasedW⟩ := St.wordsV
  set E := [U.y₁,U.y₂,V.n,V.ℓ,V.y₁,V.y₂,uIn,f.hostOut] ++ rest.flatMap leafRibbons with hE
  have ndE : (E ++ ([U.n,U.ℓ,f.hostIn] ++ linkLegs f.leg f.links)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hE,digonNames,graftNames,List.flatMap_cons,leafRibbons,List.count_cons,List.count_append,
      List.count_nil]; omega
  have EsubOL : ∀ x ∈ E, x ∈ digonNames U V uIn ++ (f.hostIn :: (f :: rest).flatMap leafRibbons) :=
    mem_of_count_le fun x => by
      simp only [hE,digonNames,graftNames,List.flatMap_cons,leafRibbons,List.count_cons,List.count_append,
        List.count_nil]; omega
  have kE : ∀ x ∈ E, macroWord (m.replaceRegion R R' I fr) x = macroWord m x := fun x hx =>
    kept x (names x (EsubOL x hx)) (fun h => List.disjoint_of_nodup_append ndE hx h)
  have restKept : ∀ g ∈ rest, ∀ x ∈ leafRibbons g, macroWord (m.replaceRegion R R' I fr) x = macroWord m x :=
    fun g hg x hx => kE x (by simp only [hE,List.mem_append]; right; exact List.mem_flatMap.mpr ⟨g,hg,hx⟩)
  have legStrand : macroWord m f.leg = [(T.L.strand s,false)] := by
    have shape := (C.leaves f List.mem_cons_self).1
    rw [shape.chain.1 f.leg (head_mem_linkLegs _ _),hf]
  have othKeptU : ∀ o ∈ U.others, macroWord (m.replaceRegion R R' I fr) o = macroWord m o := fun o ho =>
    kept o (C.othersIn T o (List.mem_append_left _ ho)) (fun h => othersOut o ho (by
      simp only [hI,List.mem_cons] at h
      rcases h with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]))
  have othKeptV : ∀ o ∈ V.others, macroWord (m.replaceRegion R R' I fr) o = macroWord m o := fun o ho => by
    have oOut := C.others o (List.mem_append_right _ ho)
    refine kept o (C.othersIn T o (List.mem_append_right _ ho)) (fun h => oOut ?_)
    simp only [hI,List.mem_cons] at h
    rcases h with h | h | h | h
    · exact List.mem_append_left _ (by simp [digonNames,graftNames,h])
    · exact List.mem_append_left _ (by simp [digonNames,graftNames,h])
    · exact List.mem_append_right _ (by simp [h])
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨f,List.mem_cons_self,by simp [leafRibbons,h]⟩))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,fun o ho => ?_,?_,?_,fun g hg => ?_,fun g hg => ?_⟩
  · show macroWord _ U.ℓ = _; exact (reused U.ℓ (by simp)).trans uℓ
  · show macroWord _ U.n = _; exact (reused U.n (by simp)).trans un
  · show macroWord _ U.y₂ = macroWord _ (sweepName base k 0)
    rw [ymWord,kE U.y₂ (by simp [hE])]; exact uy
  · show ∀ a ∈ macroWord _ (sweepName base k 0), _
    rw [ymWord]; exact uoldW
  · show PathChain _ _ (macroWord _ (sweepName base k 0))
    rw [ymWord]; exact ubasedW
  · rw [kE V.ℓ (by simp [hE])]; exact vℓ
  · rw [kE V.n (by simp [hE])]; exact vn
  · rw [kE V.y₂ (by simp [hE]),kE V.y₁ (by simp [hE])]; exact vy
  · rw [kE V.y₁ (by simp [hE])]; exact voldW
  · rw [kE V.y₁ (by simp [hE])]; exact vbasedW
  · intro o ho
    simp only [graftNextAfter,List.mem_cons] at ho
    rcases ho with rfl | ho
    · rw [gWord]; exact legStrand
    · rw [othKeptU o ho]; exact St.othersU o ho
  · rw [othKeptV o ho]; exact St.othersV o ho
  · rw [kE uIn (by simp [hE])]; exact St.hostIn
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he
    · rw [he,kE _ (by simp [hE])]; exact C.leafHosts f List.mem_cons_self
    · rw [he]
      rcases hostPath_last' rest f.hostOut vIn rpath with h | h
      · rw [h,kE _ (by simp [hE])]; exact C.leafHosts f List.mem_cons_self
      · rw [kE _ (by simp [hE,h])]; exact C.hosts _ (by simp)
  · rw [restKept g hg g.hostOut (by simp [leafRibbons])]
    exact C.leafHosts g (List.mem_cons_of_mem _ hg)
  · obtain ⟨shape,based⟩ := C.leaves g (List.mem_cons_of_mem _ hg)
    exact ⟨LeafShape.congr T shape (restKept g hg),by rw [restKept g hg g.input (by simp [leafRibbons])]; exact based⟩

/-- The names after the graft of the first leaf just after the corner of the hub. -/
theorem sweepStateT_after_names (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    (digonNames (graftNextAfter U base k) V uIn ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ (graftNextAfter U base k).others ++ V.others,
      o ∉ digonNames (graftNextAfter U base k) V uIn ++ (f.hostOut :: rest.flatMap leafRibbons)) ∧
    (∀ e ∈ (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
        U.others).2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  have C := St.core
  obtain ⟨fin,-⟩ := C.path
  subst fin
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  set OL := digonNames U V uIn ++ (f.hostIn :: (f :: rest).flatMap leafRibbons) with hOL
  have ndOL : OL.Nodup := C.nd
  have ymOL : sweepName base k 0 ∉ OL := fun h => new 0 (names _ h)
  have ndYm : (sweepName base k 0 :: OL).Nodup := List.nodup_cons.mpr ⟨ymOL,ndOL⟩
  have cntNew : ∀ x, (digonNames (graftNextAfter U base k) V uIn ++ (f.hostOut :: rest.flatMap leafRibbons)).count x ≤
      (sweepName base k 0 :: OL).count x := fun x => by
    simp only [hOL,digonNames,graftNames,graftNextAfter,List.flatMap_cons,leafRibbons,List.count_cons,
      List.count_append,List.count_nil]; omega
  have s10 : sweepName base k 1 ≠ sweepName base k 0 := fun e => by
    have := (sweepName_injective base e).2; omega
  refine ⟨nodup_of_count_le ndYm cntNew,fun o ho h => ?_,fun e he => ?_⟩
  · have h' := mem_of_count_le cntNew o h
    simp only [graftNextAfter,List.mem_append,List.mem_cons] at ho
    rcases ho with (rfl | ho) | ho
    · rcases List.mem_cons.mp h' with e | h'
      · exact s10 e
      · exact new 1 (names _ h')
    · have oN := C.othersIn T o (List.mem_append_left _ ho)
      rcases List.mem_cons.mp h' with e | h'
      · exact new 0 (e ▸ oN)
      · exact C.others o (List.mem_append_left _ ho) h'
    · have oN := C.othersIn T o (List.mem_append_right _ ho)
      rcases List.mem_cons.mp h' with e | h'
      · exact new 0 (e ▸ oN)
      · exact C.others o (List.mem_append_right _ ho) h'
  · have old : ∀ y ∈ m.2.1.map Prod.fst, y < base ∨ ∃ k' j, k' < k + 1 ∧ y = sweepName base k' j := fun y hy => by
      rcases C.fresh y hy with h | ⟨k',j,hk,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
    rcases Macro.names_replaceRegion_sub m _ _ _ _ e he with h | h
    · exact old e h
    · rw [graftFresh_names] at h
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h
      · subst h; exact old _ (names _ (by rw [hOL]; simp [digonNames,graftNames]))
      · subst h; exact old _ (names _ (by rw [hOL]; simp [digonNames,graftNames]))
      · subst h; exact Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩
      · have eOL : e ∈ OL := by
          rw [hOL]
          refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,?_⟩))
          simp [leafRibbons,h]
        exact old e (names e eOL)
      · subst h; exact Or.inr ⟨k,1,Nat.lt_succ_self k,rfl⟩

/-- **The first leaf, of the shore of the hub, is grafted just after the corner of the hub** (Lemma 14.9): the drawing
after the graft is a state of the sweep on the rest of the interval, the grafted decoder among the other nodes. -/
theorem sweepStateT_after_next (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    T.SweepStateT (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
        U.others) s (graftNextAfter U base k) V uIn f.hostOut vIn rest base e₀ (k+1)
      (X ++ T.graftNodes f U.y₁ (sweepName base k 0) (sweepName base k 1)) := by
  have C := St.core
  obtain ⟨wU,wV,oU,oV,hI,hs,lh,lv⟩ := T.sweepStateT_after_words m s U V uIn uOut vIn f rest base e₀ k X St hf
  obtain ⟨nd',oth,fr'⟩ := T.sweepStateT_after_names m s U V uIn uOut vIn f rest base e₀ k X St
  have rpath := C.path.2
  have val := T.sweepStateT_after_value m s U V uIn uOut vIn f rest base e₀ k X St hf
  have emp : (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
      U.others).1.word e₀ = [] ∧ e₀ < (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
      (sweepName base k 1) U.others).1.length := C.empty
  have new1 := sweepName_not_mem m base k C.fresh 1
  have oN : ((graftNextAfter U base k).others ++ V.others).Nodup := by
    simp only [graftNextAfter,List.cons_append]
    exact List.nodup_cons.mpr ⟨fun h => new1 (C.othersIn T _ h),St.othersNd⟩
  exact ⟨⟨val.2,T.sweepStateT_after_nodes m s U V uIn uOut vIn f rest base e₀ k X St,rpath,hs,lh,lv,nd',oth,fr',emp,
    T.digonEnds_eports s _ V uIn f.hostOut vIn,T.digonEnds_enames s _ V uIn f.hostOut vIn,
    T.digonEnds_uOutIn s _ V uIn f.hostOut vIn⟩,wU,wV,oU,oV,hI,oN⟩

/-! ## A leaf of the shore of the leaf passes the rest of the interval -/

/-- **A leaf of the shore of the leaf passes the rest of the interval** (Lemma 14.9): the value is kept and the
drawing is again a state of the sweep with the same endpoints. -/
theorem sweepStateT_pass_next (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = !s) (ne : rest ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.passStep m (!s) (sweepPassName base k rest) rest
      (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
      e₀) ∧
    T.SweepStateT (T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s U V uIn f.hostIn vIn
      (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))) ++
        [passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn]) base e₀ (k+1)
      (X ++ [bundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 5) (pathCrossings rest),
        unbundleNode e₀ (m.crossAt (pathCrossings rest)) (sweepName base k 4) (sweepPassName base k rest)
          (pathCrossings rest)]) := by
  have C := St.core
  have fin : f.hostIn = uOut := C.path.1
  subst fin
  have val := (T.sweepEnds_pass_nodes m (!s) _ _ _ f.hostIn vIn f rest base e₀ k X C hf ne mates).1
  obtain ⟨core',keep⟩ := T.sweepEnds_pass_next m (!s) _ _ _ f.hostIn vIn f rest base e₀ k X C hf ne mates
  set m' := T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ with hm'
  have kN : ∀ x ∈ digonNames U V uIn, macroWord m' x = macroWord m x := fun x hx => keep x (List.mem_append_left _ hx)
  have kO : ∀ x ∈ U.others ++ V.others, macroWord m' x = macroWord m x := fun x hx =>
    keep x (List.mem_append_right _ hx)
  obtain ⟨uℓ,un,uy,uoldW,ubasedW⟩ := St.wordsU
  obtain ⟨vℓ,vn,vy,voldW,vbasedW⟩ := St.wordsV
  have mem : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.n,V.ℓ,V.y₁,V.y₂,uIn], x ∈ digonNames U V uIn := by
    intro x hx; simpa [digonNames,graftNames] using hx
  refine ⟨val,core',⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,fun o ho => ?_,fun o ho => ?_,?_,St.othersNd⟩
  · rw [kN _ (mem _ (by simp))]; exact uℓ
  · rw [kN _ (mem _ (by simp))]; exact un
  · rw [kN _ (mem _ (by simp)),kN _ (mem _ (by simp))]; exact uy
  · rw [kN _ (mem _ (by simp))]; exact uoldW
  · rw [kN _ (mem _ (by simp))]; exact ubasedW
  · rw [kN _ (mem _ (by simp))]; exact vℓ
  · rw [kN _ (mem _ (by simp))]; exact vn
  · rw [kN _ (mem _ (by simp)),kN _ (mem _ (by simp))]; exact vy
  · rw [kN _ (mem _ (by simp))]; exact voldW
  · rw [kN _ (mem _ (by simp))]; exact vbasedW
  · rw [kO o (List.mem_append_left _ ho)]; exact St.othersU o ho
  · rw [kO o (List.mem_append_right _ ho)]; exact St.othersV o ho
  · rw [kN _ (mem _ (by simp))]; exact St.hostIn

/-! ## The last leaf, of the shore of the leaf, is grafted just before the corner of the leaf -/

/-- The data of the graft of the last leaf just before the corner of the leaf. -/
theorem sweepStateT_graft_data (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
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
  have pBig : (digonNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons)).Perm
      (digonNames U V uIn ++ ((f.hostIn :: Rest) ++ leafRibbons f)) := by
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.cons_append]
    exact List.Perm.append_left _ (pRest.append_right _)
  have ndAll := pBig.nodup_iff.mp C.nd
  simp only [leafRibbons] at ndAll
  have cnt : ∀ x, ([V.n,V.ℓ,V.y₁,V.y₂,uIn,f.hostIn,f.hostOut,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (digonNames U V uIn ++ ((f.hostIn :: Rest) ++ (f.hostOut :: f.input :: (linkLegs f.leg f.links ++
        f.links.flatMap fun l => [l.1,l.2.1])))).count x := fun x => by
    simp only [digonNames,graftNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have ndL0 := nodup_of_count_le ndAll cnt
  have memBig : ∀ x ∈ digonNames U V uIn ++ ((f.hostIn :: Rest) ++ (f.hostOut :: f.input ::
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
        (T.graftSideNodes s U uIn uOut ++ fs.flatMap (FringeLeaf.nodes T) ++ X)).Perm
        (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) V f.hostOut uIn ++
            (fs ++ [f]).flatMap (FringeLeaf.nodes T) ++ X) := by
      rw [List.perm_iff_count]; intro v
      simp only [graftBeforeOld,graftSideNodes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.count_append,List.count_cons,List.cons_append,List.nil_append,List.count_nil]; omega
    exact (List.sublist_append_left _ _).subperm.trans (p.trans C.nodes.symm).subperm

/-- **The last leaf, of the shore of the leaf, is grafted just before the corner of the leaf** (Lemma 14.9): the value
is kept and the drawing is well formed. -/
theorem sweepStateT_graft_value (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0)
      f.hostIn vIn uIn (sweepName base k 1) V.others) ∧
    (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
      V.others).WellFormed := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨nd,othersOut,sub⟩ := T.sweepStateT_graft_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨wℓ,wn,wy,oldW,-⟩ := St.wordsV
  have shape := (C.leaves f (by simp)).1
  have hin_host : macroWord m f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord m) _ _ (fs ++ [f]) uOut C.path (C.hosts uOut (by simp)) C.leafHosts f (by simp)
  exact T.macroDenote_graftBefore m C.wf (!s) f hf V.ℓ V.n V.y₁ V.y₂ _ f.hostIn f.hostOut uIn _ (macroWord m V.y₁)
    V.others sub rfl rfl nd othersOut (new 0) (new 1) wℓ wn hin_host (C.hosts _ (by simp)) St.hostIn
    rfl wy oldW shape.member shape.flags shape.chain shape.oldInput

/-- The nodes after the graft of the last leaf just before the corner of the leaf. -/
theorem sweepStateT_graft_nodes (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
      V.others).2.2.Perm (T.graftSideNodes s U uIn uOut ++ T.graftSideNodes (!s) (graftNext V base k) f.hostIn uIn ++
        fs.flatMap (FringeLeaf.nodes T) ++ (X ++ T.graftNodes f (sweepName base k 0) V.y₂ (sweepName base k 1))) := by
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  obtain ⟨-,-,sub⟩ := T.sweepStateT_graft_data m s U V uIn uOut fs f base e₀ k X St
  set R := T.graftBeforeOld (!s) f V.ℓ V.n V.y₁ V.y₂ f.hostOut uIn V.others with hR
  set Y := T.graftSideNodes s U uIn uOut ++ fs.flatMap (FringeLeaf.nodes T) ++ X with hY
  have pR : (R ++ Y).Perm m.2.2 := by
    refine List.Perm.trans ?_ C.nodes.symm
    rw [List.perm_iff_count]; intro v
    simp only [hR,hY,graftBeforeOld,graftSideNodes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_append,List.count_cons,List.cons_append,List.nil_append,List.count_nil]; omega
  have pE : (eraseAll m.2.2 R).Perm Y := (List.perm_append_right_iff R).mp
    (((eraseAll_append_perm m.2.2 R sub).trans pR.symm).trans List.perm_append_comm)
  show (eraseAll m.2.2 R ++ T.graftBeforeNew (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn uIn
    (sweepName base k 1) V.others).Perm _
  refine (pE.append_right _).trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [hY,graftBeforeNew,graftNext,graftSideNodes,List.count_append,List.count_cons,List.cons_append,
    List.nil_append,List.count_nil]; omega

/-- The words after the graft of the last leaf: the strip of the leaf is cut at `y_m`, which reads the word of `y₂`,
and the new leg `g` reads the strand of the leaf. -/
theorem sweepStateT_graft_words (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    let m' := T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
      V.others
    T.GraftSideWords (macroWord m') s U ∧ T.GraftSideWords (macroWord m') (!s) (graftNext V base k) ∧
    (∀ o ∈ U.others, macroWord m' o = [(T.L.strand s,false)]) ∧
    (∀ o ∈ (graftNext V base k).others, macroWord m' o = [(T.L.strand (!s),false)]) ∧
    macroWord m' uIn = [(T.L.host,false)] ∧
    (∀ e ∈ [uOut,f.hostIn], macroWord m' e = [(T.L.host,false)]) ∧
    (∀ g ∈ fs, macroWord m' g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ fs, T.LeafShape (macroWord m') g ∧ PathChain T.letterPath 1 (macroWord m' g.input)) := by
  intro m'
  have C := St.core
  have hv := ((hostPath_append_single fs f uOut vIn).mp C.path).2
  subst hv
  have rpath := ((hostPath_append_single fs f uOut f.hostOut).mp C.path).1
  obtain ⟨nd,othersOut,-⟩ := T.sweepStateT_graft_data m s U V uIn uOut fs f base e₀ k X St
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
  obtain ⟨uℓ,un,uy,uoldW,ubasedW⟩ := St.wordsU
  obtain ⟨vℓ,vn,vy,voldW,vbasedW⟩ := St.wordsV
  set E := [U.n,U.ℓ,U.y₁,U.y₂,uIn,uOut,V.y₁] ++ fs.flatMap leafRibbons with hE
  have ndE : (E ++ ([V.n,V.ℓ,f.hostOut] ++ linkLegs f.leg f.links)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hE,digonNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      leafRibbons,List.count_cons,List.count_append,List.count_nil]; omega
  have EsubOL : ∀ x ∈ E, x ∈ digonNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons) :=
    mem_of_count_le fun x => by
      simp only [hE,digonNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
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
  have othKeptV : ∀ o ∈ V.others, macroWord (m.replaceRegion R R' I fr) o = macroWord m o := fun o ho =>
    kept o (C.othersIn T o (List.mem_append_right _ ho)) (fun h => othersOut o ho (by
      simp only [hI,List.mem_cons] at h
      rcases h with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]))
  have othKeptU : ∀ o ∈ U.others, macroWord (m.replaceRegion R R' I fr) o = macroWord m o := fun o ho => by
    have oOut := C.others o (List.mem_append_left _ ho)
    refine kept o (C.othersIn T o (List.mem_append_left _ ho)) (fun h => oOut ?_)
    simp only [hI,List.mem_cons] at h
    rcases h with h | h | h | h
    · exact List.mem_append_left _ (by simp [digonNames,graftNames,h])
    · exact List.mem_append_left _ (by simp [digonNames,graftNames,h])
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨f,List.mem_append_right _ List.mem_cons_self,by simp [leafRibbons,h]⟩))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨f,List.mem_append_right _ List.mem_cons_self,by simp [leafRibbons,h]⟩))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,fun o ho => ?_,?_,?_,?_,fun g hg => ?_,fun g hg => ?_⟩
  · rw [kE U.ℓ (by simp [hE])]; exact uℓ
  · rw [kE U.n (by simp [hE])]; exact un
  · rw [kE U.y₂ (by simp [hE]),kE U.y₁ (by simp [hE])]; exact uy
  · rw [kE U.y₁ (by simp [hE])]; exact uoldW
  · rw [kE U.y₁ (by simp [hE])]; exact ubasedW
  · show macroWord _ V.ℓ = _; exact (reused V.ℓ (by simp)).trans vℓ
  · show macroWord _ V.n = _; exact (reused V.n (by simp)).trans vn
  · show macroWord _ (sweepName base k 0) = macroWord _ V.y₁
    rw [ymWord,kE V.y₁ (by simp [hE])]; exact vy
  · show ∀ a ∈ macroWord _ V.y₁, _
    rw [kE V.y₁ (by simp [hE])]; exact voldW
  · show PathChain _ _ (macroWord _ V.y₁)
    rw [kE V.y₁ (by simp [hE])]; exact vbasedW
  · rw [othKeptU o ho]; exact St.othersU o ho
  · intro o ho
    simp only [graftNext,List.mem_append,List.mem_singleton] at ho
    rcases ho with ho | rfl
    · rw [othKeptV o ho]; exact St.othersV o ho
    · rw [gWord]; exact legStrand
  · rw [kE uIn (by simp [hE])]; exact St.hostIn
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · rw [kE _ (by simp [hE])]; exact C.hosts _ (by simp)
    · rw [hinKept]; exact hin_host
  · rw [fsKept g hg g.hostOut (by simp [leafRibbons])]
    exact C.leafHosts g (List.mem_append_left _ hg)
  · obtain ⟨shape,based⟩ := C.leaves g (List.mem_append_left _ hg)
    exact ⟨LeafShape.congr T shape (fsKept g hg),by rw [fsKept g hg g.input (by simp [leafRibbons])]; exact based⟩

/-- The names after the graft of the last leaf just before the corner of the leaf. -/
theorem sweepStateT_graft_names (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    (digonNames U (graftNext V base k) uIn ++ (uOut :: fs.flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ U.others ++ (graftNext V base k).others,
      o ∉ digonNames U (graftNext V base k) uIn ++ (uOut :: fs.flatMap leafRibbons)) ∧
    (∀ e ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  set OL := digonNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons) with hOL
  have ndOL : OL.Nodup := C.nd
  have ymOL : sweepName base k 0 ∉ OL := fun h => new 0 (names _ h)
  have ndYm : (sweepName base k 0 :: OL).Nodup := List.nodup_cons.mpr ⟨ymOL,ndOL⟩
  have cntNew : ∀ x, (digonNames U (graftNext V base k) uIn ++ (uOut :: fs.flatMap leafRibbons)).count x ≤
      (sweepName base k 0 :: OL).count x := fun x => by
    simp only [hOL,digonNames,graftNames,graftNext,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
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
      rcases h with h | h | h | h | h
      · subst h; exact old _ (names _ (by rw [hOL]; simp [digonNames,graftNames]))
      · subst h; exact old _ (names _ (by rw [hOL]; simp [digonNames,graftNames]))
      · subst h; exact Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩
      · have eOL : e ∈ OL := by
          rw [hOL]
          refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,by simp,?_⟩))
          simp [leafRibbons,h]
        exact old e (names e eOL)
      · subst h; exact Or.inr ⟨k,1,Nat.lt_succ_self k,rfl⟩

/-- **The last leaf, of the shore of the leaf, is grafted just before the corner of the leaf** (Lemma 14.9): the drawing
after the graft is a state of the sweep on the leaves before it, the grafted decoder among the other nodes. -/
theorem sweepStateT_graft_next (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    T.SweepStateT (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn (sweepName base k 1)
        V.others) s U (graftNext V base k) uIn uOut f.hostIn fs base e₀ (k+1)
      (X ++ T.graftNodes f (sweepName base k 0) V.y₂ (sweepName base k 1)) := by
  have C := St.core
  obtain ⟨wU,wV,oU,oV,hI,hs,lh,lv⟩ := T.sweepStateT_graft_words m s U V uIn uOut vIn fs f base e₀ k X St hf
  obtain ⟨nd',oth,fr'⟩ := T.sweepStateT_graft_names m s U V uIn uOut vIn fs f base e₀ k X St
  have rpath := ((hostPath_append_single fs f uOut vIn).mp C.path).1
  have new1 := sweepName_not_mem m base k C.fresh 1
  have oN : (U.others ++ (graftNext V base k).others).Nodup := by
    simp only [graftNext,← List.append_assoc]
    exact List.Nodup.append St.othersNd (List.nodup_singleton _) (fun x hx hy => by
      rw [List.mem_singleton] at hy; subst hy; exact new1 (C.othersIn T _ hx))
  exact ⟨⟨(T.sweepStateT_graft_value m s U V uIn uOut vIn fs f base e₀ k X St hf).2,
    T.sweepStateT_graft_nodes m s U V uIn uOut vIn fs f base e₀ k X St,rpath,hs,lh,lv,nd',oth,fr',C.empty,
    T.digonEnds_eports s U _ uIn uOut f.hostIn,T.digonEnds_enames s U _ uIn uOut f.hostIn,
    T.digonEnds_uOutIn s U _ uIn uOut f.hostIn⟩,wU,wV,oU,oV,hI,oN⟩

end ReplayTable

end SymPlGH.Record.Direct
