module

public import SymPlGH.Even.Direct.Bigon.BigonSweepPass

/-!
# The junction after a slide on a state of the sweep

See Section 14. After a slide the strip of its visit is the last strip of
the slid leaf; the grouping junction after it (`Macro.junctionAfter`) replaces that strip by the strip writing a fresh
ribbon and adds the junction to the other nodes. A state of the sweep stays a state of the sweep (`SweepCore.junction`,
`SweepState.junction`): the junction keeps every name and word, and the fresh ribbon is named by an earlier step. So the
slide followed by its junction (`slideAfterJ`, `slideBeforeJ`) keeps the value and moves a state of the sweep to the
next one (`sweepCore_afterJ_next`, `sweepState_afterJ_next`, `sweepState_beforeJ_next`), the slid leaf ending on the
fresh ribbon.

* `slideLeafBefore_nodes`, `slideLeaf_nodes`, `slideLeafBefore_perm`, `slideLeaf_perm`: the last strip of a slid leaf.
* `ReplayTable.passOpt_names_sub`, `ReplayTable.slideAfterPlane_names_sub`, `ReplayTable.slideBeforePlane_names_sub`:
  the names written by a pass and by a slide.
* `ReplayTable.sweepCore_afterJ_new`, `ReplayTable.sweepState_pass_yoNew`, `ReplayTable.sweepState_beforeJ_new`: the
  fresh ribbon of the junction is no ribbon of the drawing it is added to.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The nodes of a leaf slid after the corner of `U`: its decoder, its chain, the strip of the visit and its corner. -/
theorem slideLeafBefore_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf)
    (y₁ ym g bin b₀ : ℕ) :
    FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀) = decoderNode f.decoder f.input f.leg ::
      (linkNodes (T.strip f.shore) f.leg f.links ++ [stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g,
        cornerNode (T.L.corner f.shore) g bin b₀]) := by
  simp [FringeLeaf.nodes,slideLeafBefore,linkNodes_append_single,linkEnd_append_single]

/-- The nodes of a leaf slid before the corner of `V`: its decoder, its chain, the strip of the visit and its corner. -/
theorem slideLeaf_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) (ym y₂ g b₀ b : ℕ) :
    FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ b) = decoderNode f.decoder f.input f.leg ::
      (linkNodes (T.strip f.shore) f.leg f.links ++ [stripNode (T.strip f.shore) (linkEnd f.leg f.links) ym y₂ g,
        cornerNode (T.L.corner f.shore) g b₀ b]) := by
  simp [FringeLeaf.nodes,slideLeaf,linkNodes_append_single,linkEnd_append_single]

/-- Other nodes followed by a leaf slid after the corner of `U`, the strip of the visit first. -/
theorem slideLeafBefore_perm {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf)
    (y₁ ym g bin b₀ : ℕ) (Xs : List MacroVertex) :
    (Xs ++ FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀)).Perm
      (stripNode (T.strip f.shore) (linkEnd f.leg f.links) y₁ ym g :: (Xs ++ (decoderNode f.decoder f.input f.leg ::
        (linkNodes (T.strip f.shore) f.leg f.links ++ [cornerNode (T.L.corner f.shore) g bin b₀])))) := by
  rw [slideLeafBefore_nodes,List.perm_iff_count]; intro v
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  omega

/-- Other nodes followed by a leaf slid before the corner of `V`, the strip of the visit first. -/
theorem slideLeaf_perm {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) (ym y₂ g b₀ b : ℕ)
    (Xs : List MacroVertex) :
    (Xs ++ FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ b)).Perm
      (stripNode (T.strip f.shore) (linkEnd f.leg f.links) ym y₂ g :: (Xs ++ (decoderNode f.decoder f.input f.leg ::
        (linkNodes (T.strip f.shore) f.leg f.links ++ [cornerNode (T.L.corner f.shore) g b₀ b])))) := by
  rw [slideLeaf_nodes,List.perm_iff_count]; intro v
  simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  omega

/-- Appending a junction to a permutation of `v :: Y` gives a permutation of `Y ++ [v, J]`. -/
theorem perm_junction_tail {A Y : List MacroVertex} {v J : MacroVertex} (h : A.Perm (v :: Y)) :
    (A ++ [J]).Perm (Y ++ [v,J]) :=
  (h.append_right [J]).trans List.perm_middle.symm

/-- A name of the state renamed by a transposition comes from a swapped name of the original state. -/
theorem names_rename_swap (m : Macro) (a b e : ℕ) (he : e ∈ (m.rename (Equiv.swap a b)).2.1.map Prod.fst) :
    Equiv.swap a b e ∈ m.2.1.map Prod.fst := by
  simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨r,hr,rfl⟩ := he
  rw [Equiv.swap_apply_self]
  exact List.mem_map_of_mem hr

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names after a pass**: the names of the drawing, the renamed old ribbons of the passed leaves, the three new
ribbons of the strip, and the inner ribbons of the passed path. -/
theorem passOpt_names_sub (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    ∀ e ∈ (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨
      e ∈ (fs.flatMap leafOld).map σ ∨ e ∈ [g,B,B'] ∨ e ∈ h₀ :: pathInternal fs := by
  intro e he
  unfold passOpt at he
  split_ifs at he with hfs
  · exact Or.inl he
  unfold passStep at he
  rcases Macro.names_replaceRegion_sub _ _ _ _ _ e he with h | h
  · exact Or.inl h
  · rw [bundlePassFresh_names] at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (Or.inl h)
    · simp only [List.mem_cons] at h
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
      · exact Or.inr (Or.inr (Or.inr (List.mem_cons.mpr h)))

/-- **The names after a slide after the corner of `A`**: the names of the drawing, the re-read legs and ribbons of the
region, the new ribbons `ym`, `b₀`, `g` and the exchanged `bin`. -/
theorem slideAfterPlane_names_sub (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    ∀ e ∈ (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).2.1.map Prod.fst,
      e ∈ m.2.1.map Prod.fst ∨ e ∈ [nA,rB,ℓA,ym,b₀,bin,g] ∨ e ∈ linkLegs f.leg f.links := by
  intro e he
  have h := names_rename_swap _ b₀ bin e he
  rcases Macro.names_replaceRegion_sub _ _ _ _ _ _ h with h | h
  · by_cases e₁ : e = b₀
    · exact Or.inr (Or.inl (by simp [e₁]))
    · by_cases e₂ : e = bin
      · exact Or.inr (Or.inl (by simp [e₂]))
      · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂] at h
        exact Or.inl h
  · rw [slideFresh_names,linkLegs_append_single] at h
    by_cases e₁ : e = b₀
    · exact Or.inr (Or.inl (by simp [e₁]))
    · by_cases e₂ : e = bin
      · exact Or.inr (Or.inl (by simp [e₂]))
      · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂] at h
        simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl (by simp [h]))

/-- **The names after a slide before the corner of `A`**: the names of the drawing, the re-read legs and ribbons of
the region, the new ribbons `ym`, `b₀`, `g` and the exchanged `bout`. -/
theorem slideBeforePlane_names_sub (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    ∀ e ∈ (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).2.1.map Prod.fst,
      e ∈ m.2.1.map Prod.fst ∨ e ∈ [nA,rB,ℓA,ym,b₀,bout,g] ∨ e ∈ linkLegs f.leg f.links := by
  intro e he
  have h := names_rename_swap _ b₀ bout e he
  rcases Macro.names_replaceRegion_sub _ _ _ _ _ _ h with h | h
  · by_cases e₁ : e = b₀
    · exact Or.inr (Or.inl (by simp [e₁]))
    · by_cases e₂ : e = bout
      · exact Or.inr (Or.inl (by simp [e₂]))
      · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂] at h
        exact Or.inl h
  · rw [slideFresh_names,linkLegs_append_single] at h
    by_cases e₁ : e = b₀
    · exact Or.inr (Or.inl (by simp [e₁]))
    · by_cases e₂ : e = bout
      · exact Or.inr (Or.inl (by simp [e₂]))
      · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂] at h
        simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h | h | h | h
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl (by simp [h]))

/-- The nodes of a state with the strip of a visit among its other nodes, that strip first. -/
theorem SweepCore.junction_perm {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex}
    {VNames VOthers : List ℕ} {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) (v : MacroVertex) (Y : List MacroVertex)
    (hX : X.Perm (v :: Y)) :
    m.2.2.Perm (v :: (T.sideNodes s U uIn uOut ++ VN ++ fs.flatMap (FringeLeaf.nodes T) ++ Y)) :=
  St.nodes.trans ((List.Perm.append_left _ hX).trans List.perm_middle)

/-- The named ribbons of the far end of a state are ribbons of the drawing. -/
theorem SweepCore.v_names_in {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex} {VNames VOthers : List ℕ}
    {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) :
    ∀ x ∈ VNames ++ VOthers, x ∈ m.2.1.map Prod.fst := fun x hx =>
  St.portNames T x (by
    rw [portList_append,portList_append,portList_append]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (St.vnames x hx))))

/-- **The junction after a visit keeps the value** (Section 14): the drawing stays well formed. -/
theorem SweepCore.junction_value {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex}
    {VNames VOthers : List ℕ} {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) (label legIn yIn y legOut yo : ℕ)
    (Y : List MacroVertex) (hX : X.Perm (stripNode label legIn yIn y legOut :: Y)) (new : yo ∉ m.2.1.map Prod.fst) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.junctionAfter label legIn yIn y legOut yo e₀) ∧
      (m.junctionAfter label legIn yIn y legOut yo e₀).WellFormed := by
  obtain ⟨v,wf,-⟩ := T.junctionAfter_spec m St.wf label legIn yIn y legOut yo e₀ _ (St.junction_perm T _ Y hX) new
    St.empty.1 St.empty.2
  exact ⟨v,wf⟩

/-- **The junction after a visit is a typed step** (Section 14). -/
theorem SweepCore.junction_typed {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex}
    {VNames VOthers : List ℕ} {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) (R : RouteTyping) (P : T.PhysicalOne R)
    (t : Bool) (legIn yIn y legOut yo : ℕ) (Y : List MacroVertex)
    (hX : X.Perm (stripNode (T.strip t) legIn yIn y legOut :: Y)) (new : yo ∉ m.2.1.map Prod.fst) :
    TypedStep T R m (m.junctionAfter (T.strip t) legIn yIn y legOut yo e₀) :=
  T.typedStep_junctionAfter R P m St.wf t legIn yIn y legOut yo e₀ _ (St.junction_perm T _ Y hX) new St.empty.1
    St.empty.2

/-- **The junction after a visit keeps a state of the sweep with an abstract far end** (Section 14): the strip
of the visit among the other nodes is replaced by the strip writing the fresh ribbon and the junction. -/
theorem SweepCore.junction {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex} {VNames VOthers : List ℕ}
    {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) (label legIn yIn y legOut yo : ℕ)
    (Y X' : List MacroVertex) (hX : X.Perm (stripNode label legIn yIn y legOut :: Y))
    (hX' : X'.Perm (Y ++ [stripNode label legIn yIn yo legOut,bundleNode e₀ (m.address y) yo [(y,false)]]))
    (new : yo ∉ m.2.1.map Prod.fst) (slot : yo < base ∨ ∃ k' j, k' < k ∧ yo = sweepName base k' j) :
    T.SweepCore (m.junctionAfter label legIn yIn y legOut yo e₀) s U VN VNames VOthers uIn uOut vIn fs base e₀ k
        X' := by
  set A := T.sideNodes s U uIn uOut ++ VN ++ fs.flatMap (FringeLeaf.nodes T) with hA
  obtain ⟨-,wf',nodes',-,names',-⟩ := T.junctionAfter_spec m St.wf label legIn yIn y legOut yo e₀ (A ++ Y)
    (St.junction_perm T _ Y hX) new St.empty.1 St.empty.2
  have names := St.namesIn T
  have same : ∀ x ∈ coreNames U VNames uIn ++ (uOut :: fs.flatMap leafRibbons),
      macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) x = macroWord m x := fun x hx =>
    m.junctionAfter_word label legIn yIn y legOut yo e₀ x fun e => new (e ▸ names x hx)
  have vInMem : vIn ∈ uOut :: fs.flatMap leafRibbons := by
    rcases hostPath_last' fs uOut vIn St.path with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  exact {
    wf := wf'
    nodes := nodes'.trans (by
      rw [← hA,List.append_assoc]
      exact List.Perm.append_left A hX'.symm)
    path := St.path
    wordsU := T.sideWords_of_keep (fun x hx => same x (by
      simp only [slideNames,List.mem_cons,List.not_mem_nil,or_false] at hx
      simp only [coreNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      (first | (clear * -; tauto) | tauto))) St.wordsU
    hosts := fun e he => by
      rw [same e (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [coreNames]
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_right _ vInMem)]
      exact St.hosts e he
    leafHosts := fun f hf => by
      rw [same f.hostOut (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩)))]
      exact St.leafHosts f hf
    leaves := fun f hf => by
      have sf : ∀ x ∈ leafRibbons f, macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) x = macroWord m x :=
        fun x hx => same x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hx⟩)))
      obtain ⟨shape,based⟩ := St.leaves f hf
      exact ⟨LeafShape.congr T shape sf,by rw [sf f.input (by simp [leafRibbons])]; exact based⟩
    nd := St.nd
    others := St.others
    fresh := fun e he => (names' e he).elim (St.fresh e) fun h => h ▸ slot
    empty := St.empty
    vports := St.vports
    vnames := St.vnames }

/-- **The junction after a visit keeps a state of the sweep** (Section 14). -/
theorem SweepState.junction {m : Macro} {s : Bool} {U V : SlideSide} {uIn uOut vIn : ℕ} {fs : List FringeLeaf}
    {base e₀ k : ℕ} {X : List MacroVertex} (St : T.SweepState m s U V uIn uOut vIn fs base e₀ k X)
    (label legIn yIn y legOut yo : ℕ) (Y X' : List MacroVertex) (hX : X.Perm (stripNode label legIn yIn y legOut :: Y))
    (hX' : X'.Perm (Y ++ [stripNode label legIn yIn yo legOut,bundleNode e₀ (m.address y) yo [(y,false)]]))
    (new : yo ∉ m.2.1.map Prod.fst) (slot : yo < base ∨ ∃ k' j, k' < k ∧ yo = sweepName base k' j) :
    T.SweepState (m.junctionAfter label legIn yIn y legOut yo e₀) s U V uIn uOut vIn fs base e₀ k X' := by
  have C := (St.toCore T).junction T label legIn yIn y legOut yo Y X' hX hX' new slot
  refine C.toState T (T.sideWords_of_keep (fun x hx => ?_) St.wordsV)
  have hx' : x ∈ sideNames U V uIn ++ (uOut :: fs.flatMap leafRibbons) := by
    simp only [slideNames,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [sideNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    (first | (clear * -; tauto) | tauto)
  exact m.junctionAfter_word label legIn yIn y legOut yo e₀ x fun e => new (e ▸ St.namesIn T x hx')

/-! ## The slide after the corner of `U` with its junction -/

/-- The fresh ribbon `sweepName base k 3` of the junction after a slide at `U` is no ribbon of the drawing after the
plane slide. -/
theorem sweepCore_afterJ_new (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) :
    sweepName base k 3 ∉ (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
      U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others).2.1.map Prod.fst := by
  have newK := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e => h (sweepName_injective base e).2
  have notOld : ∀ x ∈ m.2.1.map Prod.fst, sweepName base k 3 ≠ x := fun x hx e => newK 3 (e ▸ hx)
  intro h
  rcases T.slideAfterPlane_names_sub m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
    U.bout (sweepName base k 1) (sweepName base k 2) U.others _ h with h | h | h
  · exact newK 3 h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h
    · exact notOld _ (names _ (by simp [coreNames])) h
    · exact notOld _ (names _ (by simp [coreNames])) h
    · exact notOld _ (names _ (by simp [coreNames])) h
    · exact sn (by decide) h
    · exact sn (by decide) h
    · exact notOld _ (names _ (by simp [coreNames])) h
    · exact sn (by decide) h
  · exact notOld _ (names _ (by simp [leafRibbons,h])) rfl

/-- **A leaf of the shore of the first corner slides, and the junction follows its visit: the value is kept**
(Section 14). -/
theorem sweepCore_afterJ_value (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.slideAfterJ m s f U uIn base k e₀) ∧
      (T.slideAfterJ m s f U uIn base k e₀).WellFormed := by
  obtain ⟨C,-⟩ := T.sweepCore_after_next m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf
  have v₁ := (T.sweepCore_after_value m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf).1
  obtain ⟨v₂,wf₂⟩ := C.junction_value T _ _ _ _ _ (sweepName base k 3) _
    (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1) U.bin _)
    (T.sweepCore_afterJ_new m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St)
  exact ⟨v₁.trans v₂,wf₂⟩

/-- **A leaf of the shore of the first corner slides, and the junction follows its visit** (Section 14): the
drawing is again a state with the same far end, on the rest of the interval; the slid leaf ends on the fresh ribbon
`sweepName base k 3`, the junction joins the other nodes, and the words of the far end are kept. -/
theorem sweepCore_afterJ_next (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others
    T.SweepCore (T.slideAfterJ m s f U uIn base k e₀) s { U with y₁ := sweepName base k 0 } VN VNames VOthers uIn
      f.hostOut vIn rest base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
        FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1)
          U.bin) ++
        [bundleNode e₀ (m'.address (sweepName base k 0)) (sweepName base k 3) [(sweepName base k 0,false)]]) ∧
    ∀ x ∈ VNames ++ VOthers, macroWord (T.slideAfterJ m s f U uIn base k e₀) x = macroWord m x := by
  intro m'
  obtain ⟨C,keep⟩ := T.sweepCore_after_next m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf
  have new := T.sweepCore_afterJ_new m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St
  have hX := slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1) U.bin
    (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)))
  have hX' := perm_junction_tail (J := bundleNode e₀ (m'.address (sweepName base k 0)) (sweepName base k 3)
    [(sweepName base k 0,false)]) (slideLeafBefore_perm T f U.y₁ (sweepName base k 3) (sweepName base k 2)
      (sweepName base k 1) U.bin (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin))))
  refine ⟨C.junction T _ _ _ _ _ (sweepName base k 3) _ _ hX hX' new (Or.inr ⟨k,3,Nat.lt_succ_self k,rfl⟩),
    fun x hx => ?_⟩
  have xIn := C.v_names_in T x hx
  exact (m'.junctionAfter_word (T.strip f.shore) (linkEnd f.leg f.links) U.y₁ (sweepName base k 0)
    (sweepName base k 2) (sweepName base k 3) e₀ x fun e => new (by rw [← e]; exact xIn)).trans (keep x hx)

/-- **A leaf of the shore of the first corner slides, and the junction follows its visit: the value is kept.** -/
theorem sweepState_afterJ_value (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.slideAfterJ m s f U uIn base k e₀) ∧
      (T.slideAfterJ m s f U uIn base k e₀).WellFormed :=
  T.sweepCore_afterJ_value m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T) hf

/-- **A leaf of the shore of the first corner slides, and the junction follows its visit** (Section 14): the
drawing is again a state of the sweep, on the rest of the interval; the slid leaf ends on the fresh ribbon
`sweepName base k 3`, and the junction joins the other nodes. -/
theorem sweepState_afterJ_next (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) (hf : f.shore = s) :
    T.SweepState (T.slideAfterJ m s f U uIn base k e₀) s { U with y₁ := sweepName base k 0 } V uIn f.hostOut vIn
      rest base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
        FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1)
          U.bin) ++
        [bundleNode e₀ ((T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others).address (sweepName base k 0))
          (sweepName base k 3) [(sweepName base k 0,false)]]) := by
  obtain ⟨C,keep⟩ := T.sweepCore_afterJ_next m s U _ _ _ uIn uOut vIn f rest base e₀ k X (St.toCore T) hf
  exact C.toState T (T.sideWords_of_keep (fun x hx => keep x (List.mem_append_left _ hx)) St.wordsV)

/-! ## The slide before the corner of `V` with its junction -/

/-- The slot `0` of the step of a pass is no ribbon of the drawing after the pass. -/
theorem sweepState_pass_yoNew (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (f :: rest) base e₀ k X) :
    sweepName base k 0 ∉ (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀).2.1.map Prod.fst := by
  have newK := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  intro h
  rcases T.passOpt_names_sub m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut
    (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ _ h with h | h | h | h
  · exact newK 0 h
  · obtain ⟨x,-,e⟩ := List.mem_map.mp h
    have := (sweepName_injective base (show sweepName base k (6 + (rest.flatMap leafOld).idxOf x) =
      sweepName base k 0 from e)).2
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h
    · have := (sweepName_injective base h).2; omega
    · have := (sweepName_injective base h).2; omega
    · have := (sweepName_injective base h).2; omega
  · rcases List.mem_cons.mp h with h | h
    · exact newK 0 (by rw [h]; exact names _ (by simp [leafRibbons]))
    · have hm : sweepName base k 0 ∈ (f :: rest).flatMap leafRibbons := by
        simp only [List.flatMap_cons]
        exact List.mem_append_right _ ((pathInternal_sublist rest).subset h)
      exact newK 0 (names _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))

/-- The fresh ribbon `sweepName base k 0` of the junction after a slide at `V`, at the step `k + 1`, is no ribbon of
the drawing after the plane slide when it is none before. -/
theorem sweepState_beforeJ_new (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ (k+1) X)
    (yoNew : sweepName base k 0 ∉ m.2.1.map Prod.fst) :
    sweepName base k 0 ∉ (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn
      V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).2.1.map Prod.fst := by
  have names := St.namesIn T
  have notOld : ∀ x ∈ m.2.1.map Prod.fst, sweepName base k 0 ≠ x := fun x hx e => yoNew (e ▸ hx)
  have sn : ∀ j, sweepName base k 0 ≠ sweepName base (k+1) j := fun j e => by
    have := (sweepName_injective base e).1; omega
  intro h
  rcases T.slideBeforePlane_names_sub m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin
    V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others _ h with h | h | h
  · exact yoNew h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h
    · exact notOld _ (names _ (by simp [sideNames])) h
    · exact notOld _ (names _ (by simp [sideNames])) h
    · exact notOld _ (names _ (by simp [sideNames])) h
    · exact sn 0 h
    · exact sn 1 h
    · exact notOld _ (names _ (by simp [sideNames])) h
    · exact sn 2 h
  · exact notOld _ (names _ (by simp [leafRibbons,List.flatMap_append,h])) rfl

/-- **The last leaf, of the shore of the second corner, slides, and the junction follows its visit: the value is
kept** (Section 14). -/
theorem sweepState_beforeJ_value (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (yoNew : sweepName base k 0 ∉ m.2.1.map Prod.fst) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.slideBeforeJ m s f V uIn vIn base k e₀) ∧
      (T.slideBeforeJ m s f V uIn vIn base k e₀).WellFormed := by
  have St' := T.sweepState_before_next m s U V uIn uOut vIn fs f base e₀ (k+1) X St hf
  have v₁ := (T.sweepState_before_value m s U V uIn uOut vIn fs f base e₀ (k+1) X St hf).1
  obtain ⟨v₂,wf₂⟩ := (St'.toCore T).junction_value T _ _ _ _ _ (sweepName base k 0) _
    (slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1) _)
    (T.sweepState_beforeJ_new m s U V uIn uOut vIn fs f base e₀ k X St yoNew)
  exact ⟨v₁.trans v₂,wf₂⟩

/-- **The last leaf, of the shore of the second corner, slides, and the junction follows its visit**
(Section 14): from a state of the sweep at the step `k + 1` in which `sweepName base k 0` is no
name, the drawing is again
a state of the sweep on the interval without its last leaf; the slid leaf ends on the fresh ribbon `sweepName base k 0`
and the junction joins the other nodes. -/
theorem sweepState_beforeJ_next (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (yoNew : sweepName base k 0 ∉ m.2.1.map Prod.fst) :
    T.SweepState (T.slideBeforeJ m s f V uIn vIn base k e₀) s U { V with y₂ := sweepName base (k+1) 0 } uIn uOut
      f.hostIn fs base e₀ (k+2)
      (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout)) ++
        FringeLeaf.nodes T (slideLeaf f (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2) V.bout
          (sweepName base (k+1) 1)) ++
        [bundleNode e₀ ((T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn vIn uIn
          V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others).address V.y₂)
          (sweepName base k 0) [(V.y₂,false)]]) := by
  have St' := T.sweepState_before_next m s U V uIn uOut vIn fs f base e₀ (k+1) X St hf
  have hX := slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂ (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1)
    (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout)))
  have hX' := perm_junction_tail (J := bundleNode e₀ ((T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
    (sweepName base (k+1) 0) f.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
      V.others).address V.y₂) (sweepName base k 0) [(V.y₂,false)])
    (slideLeaf_perm T f (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2) V.bout
      (sweepName base (k+1) 1) (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout))))
  exact St'.junction T _ _ _ _ _ (sweepName base k 0) _ _ hX hX'
    (T.sweepState_beforeJ_new m s U V uIn uOut vIn fs f base e₀ k X St yoNew) (Or.inr ⟨k,0,by omega,rfl⟩)

end ReplayTable

end SymPlGH.Record.Direct
