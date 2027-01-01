module

public import SymPlGH.Even.Direct.Bigon.BigonSweepCore

/-!
# A slide at the first corner from a state with its far end given by its nodes

See Lemma 14.9. The slide of a leaf of the shore of `U` (`slideAfterPlane`) from a
state `SweepCore`: the value is kept and the drawing after the slide is again such a state, with the same far end; the
words of the named ribbons and of the other legs of the far end are kept.

* `SweepCore.portNames`, `SweepCore.namesIn`.
* `sweepCore_after_data`, `sweepCore_after_value`, `sweepCore_after_nodes`, `sweepCore_after_words`,
  `sweepCore_after_names`, `sweepCore_after_next`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ports of the nodes of a state are ribbons of the drawing. -/
theorem SweepCore.portNames {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex} {VNames VOthers : List ℕ}
    {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) :
    ∀ x ∈ portList (T.sideNodes s U uIn uOut ++ VN ++ fs.flatMap (FringeLeaf.nodes T) ++ X),
      x ∈ m.2.1.map Prod.fst := by
  intro x hx
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact St.wf.ports v (St.nodes.symm.subset hv) p hp'

/-- The port list of the side nodes, written out. -/
theorem portList_sideNodes_eq (s : Bool) (U : SlideSide) (cin cout : ℕ) :
    portList (T.sideNodes s U cin cout) =
      U.n :: U.r :: (U.others ++ [U.ℓ,U.y₁,U.n,U.y₂,U.r,U.bin,U.bout,U.ℓ,cin,cout]) := by
  simp [sideNodes,portList,ports_copyNode,stripNode,cornerNode]

/-- The named ribbons of a state are ribbons of the drawing. -/
theorem SweepCore.namesIn {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex} {VNames VOthers : List ℕ}
    {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) :
    ∀ x ∈ coreNames U VNames uIn ++ (uOut :: fs.flatMap leafRibbons), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  refine St.portNames T x ?_
  rw [portList_append,portList_append,portList_append,T.portList_sideNodes_eq]
  simp only [List.mem_append]
  simp only [coreNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (((h | h | h | h | h | h | h) | h) | h) | h | h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · exact Or.inl (Or.inl (Or.inr (St.vnames x (List.mem_append_left _ h))))
  · subst h; simp
  · subst h; simp
  · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp h
    left; right
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
    exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩

/-- The other legs of the COPY nodes of a state are ribbons of the drawing. -/
theorem SweepCore.othersIn {m : Macro} {s : Bool} {U : SlideSide} {VN : List MacroVertex} {VNames VOthers : List ℕ}
    {uIn uOut vIn : ℕ} {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn fs base e₀ k X) :
    ∀ x ∈ U.others ++ VOthers, x ∈ m.2.1.map Prod.fst := by
  intro x hx
  refine St.portNames T x ?_
  rw [portList_append,portList_append,portList_append,T.portList_sideNodes_eq]
  simp only [List.mem_append]
  rcases List.mem_append.mp hx with h | h
  · simp [h]
  · exact Or.inl (Or.inl (Or.inr (St.vnames x (List.mem_append_right _ h))))

/-- The data of the slide of the first leaf of a state, when it has the shore of `U`. -/
theorem sweepCore_after_data (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout :: sweepName base k 1 ::
      sweepName base k 2 :: uIn :: f.hostIn :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup ∧
    (∀ o ∈ U.others, o ∉ U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)) ∧
    (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others).Subperm m.2.2 := by
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have ndAll := St.nd
  simp only [List.flatMap_cons,leafRibbons] at ndAll
  have cnt : ∀ x, ([U.n,U.r,U.ℓ,U.y₁,U.y₂,f.hostOut,U.bin,U.bout,uIn,f.hostIn,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (coreNames U VNames uIn ++ (f.hostIn :: (f.hostOut :: f.input :: (linkLegs f.leg f.links ++
        f.links.flatMap fun l => [l.1,l.2.1]) ++ rest.flatMap leafRibbons))).count x := fun x => by
    simp only [coreNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have ndL0 := nodup_of_count_le ndAll cnt
  have L0names : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,f.hostOut,U.bin,U.bout,uIn,f.hostIn,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links), x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (by simpa [List.flatMap_cons,leafRibbons] using mem_of_count_le cnt x hx)
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndBig := nodup_three_append ndL0 (fun h => new 0 (L0names _ h)) (fun h => new 1 (L0names _ h))
    (fun h => new 2 (L0names _ h)) (sn (by decide)) (sn (by decide)) (sn (by decide))
  have cnt' : ∀ x, (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
      sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (sweepName base k 0 :: sweepName base k 1 :: sweepName base k 2 ::
        ([U.n,U.r,U.ℓ,U.y₁,U.y₂,f.hostOut,U.bin,U.bout,uIn,f.hostIn,f.input] ++
          (linkLegs f.leg f.links ++ chainYs f.links))).count x := fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨nodup_of_count_le ndBig cnt',fun o ho h => ?_,?_⟩
  · have oN : o ∈ m.2.1.map Prod.fst := St.othersIn T o (List.mem_append_left _ ho)
    have oOut := St.others o (List.mem_append_left _ ho)
    have h' := mem_of_count_le cnt' o h
    simp only [List.mem_cons] at h'
    rcases h' with e | e | e | h'
    · exact new 0 (e ▸ oN)
    · exact new 1 (e ▸ oN)
    · exact new 2 (e ▸ oN)
    · exact oOut (by simpa [List.flatMap_cons,leafRibbons] using mem_of_count_le cnt o h')
  · have p : (T.sideNodes s U uIn f.hostIn ++ FringeLeaf.nodes T f ++
        (VN ++ rest.flatMap (FringeLeaf.nodes T) ++ X)).Perm
        (T.sideNodes s U uIn f.hostIn ++ VN ++ (f :: rest).flatMap (FringeLeaf.nodes T) ++ X) := by
      rw [List.perm_iff_count]; intro v
      simp only [List.flatMap_cons,List.count_append]; omega
    exact (List.sublist_append_left _ _).subperm.trans (p.trans St.nodes.symm).subperm

/-- **A leaf of the shore of the first corner slides** (Lemma 14.9): the value is kept. -/
theorem sweepCore_after_value (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0)
      uIn f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others) ∧
    (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0)
      uIn f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others).WellFormed := by
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨nd,othersOut,sub⟩ := T.sweepCore_after_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  obtain ⟨wℓ,wn,wr,wy,oldW,basedW,wbin,wbout⟩ := St.wordsU
  have shape := (St.leaves f List.mem_cons_self).1
  exact T.macroDenote_slideAfterPlane m St.wf s f hf U.ℓ U.n U.r U.y₁ U.y₂ _ uIn f.hostIn f.hostOut U.bin U.bout _ _
    (macroWord m U.y₁) U.others sub rfl rfl nd othersOut (new 0) (new 1) (new 2) wℓ wn wr
    (St.hosts uIn (by simp)) (St.hosts f.hostIn (by simp)) (St.leafHosts f List.mem_cons_self) wbin wbout rfl wy
    oldW basedW shape.member shape.flags shape.chain shape.oldInput

/-- The nodes after the slide of a leaf of the shore of the first corner: the far end is kept. -/
theorem sweepCore_after_nodes (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others).2.2.Perm
      (T.sideNodes s { U with y₁ := sweepName base k 0 } uIn f.hostOut ++ VN ++ rest.flatMap (FringeLeaf.nodes T) ++
        (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
          FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1)
            U.bin))) := by
  have wf' := (T.sweepCore_after_value m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf).2
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨nd,othersOut,sub⟩ := T.sweepCore_after_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  -- the drawing after the slide
  have hm' : T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others =
      (m.replaceRegion (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
        (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
          (sweepName base k 1) (sweepName base k 2) U.others)
        (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links)
        (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
          (sweepName base k 2))).rename (Equiv.swap (sweepName base k 1) U.bin) := rfl
  rw [hm'] at wf' ⊢
  set R := T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others with hR
  set R' := T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
    (sweepName base k 1) (sweepName base k 2) U.others with hR'
  set I := U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn (sweepName base k 2)
    with hfr
  set σ := Equiv.swap (sweepName base k 1) U.bin with hσ
  set m₀ := m.replaceRegion R R' I fr with hm₀
  -- distinctness
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndAll := St.nd
  have binApart : (U.bin :: ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout] ++ (VNames ++ [uIn] ++
      (f.hostIn :: (f :: rest).flatMap leafRibbons)))).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨binOut,-⟩ := List.nodup_cons.mp binApart
  have nameNe : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 1 := fun x hx e => new 1 (e ▸ hx)
  have fixes : ∀ x, x ≠ sweepName base k 1 → x ≠ U.bin → σ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have oldFix : ∀ v ∈ m.2.2, (∀ p ∈ v.2, p.1 ≠ U.bin) → renameNode σ v = v := fun v hv h =>
    renameNode_swap_eq_self _ _ v (fun hp => by
      obtain ⟨p,hp,e⟩ := List.mem_map.mp hp
      exact nameNe _ (St.wf.ports v hv p hp) e) (fun hp => by
      obtain ⟨p,hp,e⟩ := List.mem_map.mp hp
      exact h p hp e)
  -- the nodes
  set Y := VN ++ rest.flatMap (FringeLeaf.nodes T) ++ X with hY
  have Rsplit : R = T.sideNodes s U uIn f.hostIn ++ FringeLeaf.nodes T f := rfl
  have pR : (R ++ Y).Perm m.2.2 := by
    refine List.Perm.trans ?_ St.nodes.symm
    rw [Rsplit,List.perm_iff_count]; intro v
    simp only [hY,List.flatMap_cons,List.count_append]; omega
  have pE : (eraseAll m.2.2 R).Perm Y := (List.perm_append_right_iff R).mp
    (((eraseAll_append_perm m.2.2 R sub).trans pR.symm).trans List.perm_append_comm)
  have inM : ∀ v ∈ Y, v ∈ m.2.2 := fun v hv => pR.subset (List.mem_append_right _ hv)
  have vIn_mem : vIn ∈ (f :: rest).flatMap leafRibbons :=
    path_finish_mem (f :: rest) f.hostIn vIn ⟨rfl,rpath⟩ (List.cons_ne_nil _ _)
  have bigMem : ∀ x ∈ (f :: rest).flatMap leafRibbons, x ≠ U.bin := fun x hx e =>
    binOut (e ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
  have binCore : U.bin ∈ coreNames U VNames uIn := by simp [coreNames]
  have VNfix : VN.map (renameNode σ) = VN := by
    refine (List.map_congr_left fun v hv => oldFix v (inM v (by simp [hY,hv])) fun p hp e => ?_).trans (List.map_id _)
    have mem : p.1 ∈ portList VN := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
    rcases St.vports p.1 mem with h | h | h | h
    · exact binOut (by rw [← e]; simp [h])
    · exact St.others p.1 (List.mem_append_right _ h) (by rw [e]; exact List.mem_append_left _ binCore)
    · exact bigMem _ vIn_mem (h ▸ e)
    · exact binOut (by rw [← e,h]; simp)
  have restFix : (rest.flatMap (FringeLeaf.nodes T)).map (renameNode σ) = rest.flatMap (FringeLeaf.nodes T) := by
    refine (List.map_congr_left fun v hv => oldFix v (inM v (by simp [hY,hv])) fun p hp e => ?_).trans (List.map_id _)
    obtain ⟨g,hg,hv⟩ := List.mem_flatMap.mp hv
    have hp' := leaf_ports T g v hv p hp
    rcases List.mem_cons.mp hp' with h | h
    · rcases hostPath_hostIn_mem rest f.hostOut vIn rpath g hg with h' | h'
      · exact bigMem f.hostOut (by simp [leafRibbons]) (by rw [← e,h,h'])
      · exact bigMem _ (List.mem_append_right _ h') (by rw [← e,h])
    · exact bigMem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,h⟩)) (by rw [← e])
  have fRib : ∀ x ∈ leafRibbons f, x ≠ U.bin ∧ x ≠ sweepName base k 1 := fun x hx =>
    ⟨bigMem x (List.mem_append_left _ hx),nameNe x (names x (by
      simp only [List.mem_append,List.mem_cons,List.flatMap_cons]
      exact Or.inr (Or.inr (Or.inl hx))))⟩
  have legRib : ∀ e ∈ linkLegs f.leg f.links, e ∈ leafRibbons f := fun e he => by simp [leafRibbons,he]
  have ysRib : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := fun l hl =>
    ⟨by simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]; right; right; right; exact ⟨l,hl,by simp⟩,
      by simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]; right; right; right; exact ⟨l,hl,by simp⟩⟩
  have fixRib : ∀ x ∈ leafRibbons f, σ x = x := fun x hx => fixes x (fRib x hx).2 (fRib x hx).1
  have uNames : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout,uIn], x ∈ m.2.1.map Prod.fst ∧ x ≠ U.bin := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    refine ⟨names x (by rcases hx with h | h | h | h | h | h | h <;> simp [coreNames,h]),fun e => binOut ?_⟩
    rw [← e]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have uFix : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout,uIn], σ x = x := fun x hx =>
    fixes x (nameNe x (uNames x hx).1) (uNames x hx).2
  have binName : U.bin ∈ m.2.1.map Prod.fst := names U.bin (by simp [coreNames])
  have ymFix : σ (sweepName base k 0) = sweepName base k 0 :=
    fixes _ (sn (by decide)) (fun e => new 0 (e ▸ binName))
  have gFix : σ (sweepName base k 2) = sweepName base k 2 :=
    fixes _ (sn (by decide)) (fun e => new 2 (e ▸ binName))
  have othFix : ∀ o ∈ U.others, σ o = o := fun o ho => by
    have oN : o ∈ m.2.1.map Prod.fst := St.othersIn T o (List.mem_append_left _ ho)
    exact fixes o (nameNe o oN) (fun e => St.others o (List.mem_append_left _ ho)
      (List.mem_append_left _ (by rw [e]; exact binCore)))
  have hostOutFix : σ f.hostOut = f.hostOut := fixRib _ (by simp [leafRibbons])
  have renNode : ∀ v : MacroVertex, (∀ p ∈ v.2, σ p.1 = p.1) → renameNode σ v = v := fun v h => by
    unfold renameNode
    obtain ⟨l,ps⟩ := v
    simp only [Prod.mk.injEq,true_and]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun p hp => by rw [h p hp]; rfl
  have sb : σ (sweepName base k 1) = U.bin := by rw [hσ]; exact Equiv.swap_apply_left _ _
  have sbo : σ U.bin = sweepName base k 1 := by rw [hσ]; exact Equiv.swap_apply_right _ _
  have leafRen : (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) U.bin (sweepName base k 1)).renameAll σ =
      slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1) U.bin := by
    have links : (f.links ++ [(U.y₁,sweepName base k 0,sweepName base k 2,true)]).map
        (fun l => (σ l.1,σ l.2.1,σ l.2.2.1,l.2.2.2)) = f.links ++ [(U.y₁,sweepName base k 0,sweepName base k 2,true)] := by
      rw [List.map_append]
      congr 1
      · conv_rhs => rw [← List.map_id f.links]
        refine List.map_congr_left fun l hl => ?_
        rw [fixRib _ (ysRib l hl).1,fixRib _ (ysRib l hl).2,fixRib _ (legRib _ (link_next_mem f.leg f.links l hl))]
        rfl
      · simp only [List.map_cons,List.map_nil,ymFix,gFix,uFix U.y₁ (by simp)]
    simp only [FringeLeaf.renameAll,slideLeafBefore,links,fixRib f.input (by simp [leafRibbons]),
      fixRib f.leg (legRib _ (head_mem_linkLegs _ _)),sb,sbo]
  have R'map : R'.map (renameNode σ) = [copyNode T.L (U.n :: U.r :: U.others),
      stripNode (T.strip s) U.ℓ (sweepName base k 0) U.y₂ U.n,cornerNode (T.L.corner s) U.ℓ uIn f.hostOut] ++
      (FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1) U.bin) ++
        [cornerNode (T.L.corner s) U.r U.bin U.bout]) := by
    simp only [hR',slideNewNodesAfterPlane,List.map_cons,List.map_append,List.map_nil,List.cons_append,
      List.nil_append]
    rw [fringeNodes_renameAll T σ,leafRen]
    congr 1
    · refine renNode _ fun p hp => ?_
      simp only [copyNode,List.mem_map,List.mem_cons] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      rcases hx with rfl | rfl | hx
      · exact uFix _ (by simp)
      · exact uFix _ (by simp)
      · exact othFix x hx
    congr 1
    · refine renNode _ fun p hp => ?_
      simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact uFix _ (by simp)
      · exact ymFix
      · exact uFix _ (by simp)
      · exact uFix _ (by simp)
    congr 1
    · refine renNode _ fun p hp => ?_
      simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact uFix _ (by simp)
      · exact uFix _ (by simp)
      · exact hostOutFix
    congr 1
    simp only [renameNode,cornerNode,List.map_cons,List.map_nil,uFix U.r (by simp),uFix U.bout (by simp),sb]
  show ((eraseAll m.2.2 R ++ R').map (renameNode σ)).Perm _
  rw [List.map_append]
  refine ((pE.map (renameNode σ)).append_right _).trans ?_
  rw [hY,List.map_append,List.map_append,VNfix,restFix,R'map]
  rw [List.perm_iff_count]; intro v
  simp only [sideNodes,List.count_append,List.count_cons,List.count_nil]; omega

/-- The words after the slide of a leaf of the shore of the first corner: those of the far end are kept. -/
theorem sweepCore_after_words (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others
    T.SideWords (macroWord m') s { U with y₁ := sweepName base k 0 } ∧
    (∀ x ∈ VNames ++ VOthers, macroWord m' x = macroWord m x) ∧
    (∀ e ∈ [uIn,f.hostOut,vIn], macroWord m' e = [(T.L.host,false)]) ∧
    (∀ g ∈ rest, macroWord m' g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ rest, T.LeafShape (macroWord m') g ∧ PathChain T.letterPath 1 (macroWord m' g.input)) := by
  intro m'
  have wf' := (T.sweepCore_after_value m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf).2
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨nd,othersOut,sub⟩ := T.sweepCore_after_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  -- the drawing after the slide
  have hm' : m' =
      (m.replaceRegion (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
        (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
          (sweepName base k 1) (sweepName base k 2) U.others)
        (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links)
        (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
          (sweepName base k 2))).rename (Equiv.swap (sweepName base k 1) U.bin) := rfl
  rw [hm']
  set R := T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others with hR
  set R' := T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
    (sweepName base k 1) (sweepName base k 2) U.others with hR'
  set I := U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn (sweepName base k 2)
    with hfr
  set σ := Equiv.swap (sweepName base k 1) U.bin with hσ
  set m₀ := m.replaceRegion R R' I fr with hm₀
  -- distinctness
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndAll := St.nd
  have binApart : (U.bin :: ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout] ++ (VNames ++ [uIn] ++
      (f.hostIn :: (f :: rest).flatMap leafRibbons)))).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨binOut,-⟩ := List.nodup_cons.mp binApart
  have nameNe : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 1 := fun x hx e => new 1 (e ▸ hx)
  have fixes : ∀ x, x ≠ sweepName base k 1 → x ≠ U.bin → σ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have binCore : U.bin ∈ coreNames U VNames uIn := by simp [coreNames]
  have uNames : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout,uIn], x ∈ m.2.1.map Prod.fst ∧ x ≠ U.bin := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    refine ⟨names x (by rcases hx with h | h | h | h | h | h | h <;> simp [coreNames,h]),fun e => binOut ?_⟩
    rw [← e]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have uFix : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout,uIn], σ x = x := fun x hx =>
    fixes x (nameNe x (uNames x hx).1) (uNames x hx).2
  have binName : U.bin ∈ m.2.1.map Prod.fst := names U.bin (by simp [coreNames])
  have ymFix : σ (sweepName base k 0) = sweepName base k 0 :=
    fixes _ (sn (by decide)) (fun e => new 0 (e ▸ binName))
  have sbo : σ U.bin = sweepName base k 1 := by rw [hσ]; exact Equiv.swap_apply_right _ _
  -- words of the new drawing
  have ndF : (fr.map Prod.fst).Nodup := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have frNames : fr.map Prod.fst = U.n :: U.r :: U.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
      (linkLegs f.leg f.links ++ [sweepName base k 2]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  have wRen : ∀ e, macroWord (m₀.rename σ) e = macroWord m₀ (σ e) := fun e => macroWord_rename_swap m₀ _ _ e
  have kept : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I → e ≠ U.bin → macroWord (m₀.rename σ) e = macroWord m e := by
    intro e he eI eb
    rw [wRen,fixes e (nameNe e he) eb]
    refine macroWord_replaceRegion m R R' I fr e eI fun hf => ?_
    rw [frNames] at hf
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hf
    rcases hf with h | h | h | h | h | h | h
    · exact eI (by simp [hI,h])
    · exact eI (by simp [hI,h])
    · exact eI (by simp [hI,h])
    · exact new 0 (h ▸ he)
    · exact new 1 (h ▸ he)
    · exact eI (by simp [hI,h])
    · exact new 2 (h ▸ he)
  have reused : ∀ e ∈ [U.n,U.r,U.ℓ], macroWord (m₀.rename σ) e = macroWord m e := by
    intro e he
    rw [wRen,uFix e (by simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢; (first | (clear * -; tauto) | tauto))]
    have mem : (e,m.address e) ∈ fr := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      simp only [hfr,slideFresh,List.mem_append,List.mem_cons,Prod.mk.injEq]
      rcases he with rfl | rfl | rfl <;> simp
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF e _ mem (fun _ => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he; simp only [hI,List.mem_cons]; (first | (clear * -; tauto) | tauto))]
    rfl
  have ymWord : macroWord (m₀.rename σ) (sweepName base k 0) = macroWord m U.y₁ := by
    rw [wRen,ymFix,macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address U.y₁) (by simp [hfr,slideFresh])
      (fun h => absurd h (new 0))]
    rfl
  have binWord : macroWord (m₀.rename σ) U.bin = [(T.L.host,false)] := by
    rw [wRen,sbo,macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address f.hostIn) (by simp [hfr,slideFresh])
      (fun h => absurd h (new 1))]
    exact St.hosts f.hostIn (by simp)
  obtain ⟨wℓ,wn,wr,wy,oldW,basedW,-,wbout⟩ := St.wordsU
  have vInMem : vIn = f.hostOut ∨ vIn ∈ rest.flatMap leafRibbons := by
    rcases rest with _ | ⟨g,rest'⟩
    · left; exact rpath
    · right; exact path_finish_mem _ _ _ rpath (List.cons_ne_nil _ _)
  set E := [U.y₂,U.bout,uIn,f.hostOut] ++ VNames ++ rest.flatMap leafRibbons with hE
  have ndE : (E ++ ([U.n,U.r,U.ℓ,f.hostIn] ++ linkLegs f.leg f.links)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hE,coreNames,List.flatMap_cons,leafRibbons,List.count_cons,List.count_append,List.count_nil]; omega
  have EsubOL : ∀ x ∈ E, x ∈ coreNames U VNames uIn ++ (f.hostIn :: (f :: rest).flatMap leafRibbons) :=
    mem_of_count_le fun x => by
      simp only [hE,coreNames,List.flatMap_cons,leafRibbons,List.count_cons,List.count_append,List.count_nil]; omega
  have binE : U.bin ∉ E := (List.nodup_cons.mp (nodup_of_count_le ndAll fun x => by
    simp only [hE,coreNames,List.flatMap_cons,leafRibbons,List.count_cons,List.count_append,List.count_nil]
    omega : (U.bin :: E).Nodup)).1
  have kE : ∀ x ∈ E, macroWord (m₀.rename σ) x = macroWord m x := fun x hx =>
    kept x (names x (EsubOL x hx)) (fun h => List.disjoint_of_nodup_append ndE hx h)
      (fun e => binE (e ▸ hx))
  have vInKept : macroWord (m₀.rename σ) vIn = macroWord m vIn := by
    rcases vInMem with h | h
    · rw [h]; exact kE _ (by simp [hE])
    · exact kE _ (by simp [hE,h])
  have restKept : ∀ g ∈ rest, ∀ x ∈ leafRibbons g, macroWord (m₀.rename σ) x = macroWord m x := fun g hg x hx =>
    kE x (by simp only [hE,List.mem_append]; right; exact List.mem_flatMap.mpr ⟨g,hg,hx⟩)
  have othKept : ∀ o ∈ VOthers, macroWord (m₀.rename σ) o = macroWord m o := by
    intro o ho
    have oOut := St.others o (List.mem_append_right _ ho)
    refine kept o (St.othersIn T o (List.mem_append_right _ ho)) (fun h => oOut ?_)
      (fun e => oOut (List.mem_append_left _ (by rw [e]; exact binCore)))
    simp only [hI,List.mem_cons] at h
    simp only [coreNames,List.mem_append,List.mem_cons,List.flatMap_cons,leafRibbons,List.not_mem_nil,or_false]
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨(reused U.ℓ (by simp)).trans wℓ,(reused U.n (by simp)).trans wn,(reused U.r (by simp)).trans wr,
      by rw [kE U.y₂ (by simp [hE]),ymWord]; exact wy,by rw [ymWord]; exact oldW,
      by rw [ymWord]; exact basedW,binWord,by rw [kE U.bout (by simp [hE])]; exact wbout⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact kE x (by simp [hE,h])
    · exact othKept x h
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [kE _ (by simp [hE])]; exact St.hosts _ (by simp)
    · rw [kE _ (by simp [hE])]; exact St.leafHosts f List.mem_cons_self
    · rw [vInKept]; exact St.hosts _ (by simp)
  · intro g hg
    rw [restKept g hg g.hostOut (by simp [leafRibbons])]
    exact St.leafHosts g (List.mem_cons_of_mem _ hg)
  · intro g hg
    obtain ⟨shape,based⟩ := St.leaves g (List.mem_cons_of_mem _ hg)
    exact ⟨LeafShape.congr T shape (restKept g hg),by rw [restKept g hg g.input (by simp [leafRibbons])]; exact based⟩

/-- The names after the slide of a leaf of the shore of the first corner. -/
theorem sweepCore_after_names (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    (coreNames { U with y₁ := sweepName base k 0 } VNames uIn ++ (f.hostOut :: rest.flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ U.others ++ VOthers,
      o ∉ coreNames { U with y₁ := sweepName base k 0 } VNames uIn ++ (f.hostOut :: rest.flatMap leafRibbons)) ∧
    (∀ e ∈ (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others).2.1.map Prod.fst,
      e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  have wf' := (T.sweepCore_after_value m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf).2
  obtain ⟨fin,rpath⟩ := St.path
  subst fin
  obtain ⟨nd,othersOut,sub⟩ := T.sweepCore_after_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  -- the drawing after the slide
  have hm' : T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others =
      (m.replaceRegion (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
        (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
          (sweepName base k 1) (sweepName base k 2) U.others)
        (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links)
        (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
          (sweepName base k 2))).rename (Equiv.swap (sweepName base k 1) U.bin) := rfl
  rw [hm'] at wf' ⊢
  set R := T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others with hR
  set R' := T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
    (sweepName base k 1) (sweepName base k 2) U.others with hR'
  set I := U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn (sweepName base k 2)
    with hfr
  set σ := Equiv.swap (sweepName base k 1) U.bin with hσ
  set m₀ := m.replaceRegion R R' I fr with hm₀
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndAll := St.nd
  have binApart : (U.bin :: ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout] ++ (VNames ++ [uIn] ++
      (f.hostIn :: (f :: rest).flatMap leafRibbons)))).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [coreNames,List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨binOut,-⟩ := List.nodup_cons.mp binApart
  have nameNe : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 1 := fun x hx e => new 1 (e ▸ hx)
  have fixes : ∀ x, x ≠ sweepName base k 1 → x ≠ U.bin → σ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have uNames : ∀ x ∈ [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bout,uIn], x ∈ m.2.1.map Prod.fst ∧ x ≠ U.bin := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    refine ⟨names x (by rcases hx with h | h | h | h | h | h | h <;> simp [coreNames,h]),fun e => binOut ?_⟩
    rw [← e]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have binName : U.bin ∈ m.2.1.map Prod.fst := names U.bin (by simp [coreNames])
  have ymFix : σ (sweepName base k 0) = sweepName base k 0 :=
    fixes _ (sn (by decide)) (fun e => new 0 (e ▸ binName))
  have gFix : σ (sweepName base k 2) = sweepName base k 2 :=
    fixes _ (sn (by decide)) (fun e => new 2 (e ▸ binName))
  have sb : σ (sweepName base k 1) = U.bin := by rw [hσ]; exact Equiv.swap_apply_left _ _
  have sbo : σ U.bin = sweepName base k 1 := by rw [hσ]; exact Equiv.swap_apply_right _ _
  have frNames : fr.map Prod.fst = U.n :: U.r :: U.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
      (linkLegs f.leg f.links ++ [sweepName base k 2]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  obtain ⟨OL,hOL⟩ : ∃ OL, OL = coreNames U VNames uIn ++ (f.hostIn :: (f :: rest).flatMap leafRibbons) := ⟨_,rfl⟩
  have ndOL : OL.Nodup := hOL ▸ ndAll
  have namesOL : ∀ x ∈ OL, x ∈ m.2.1.map Prod.fst := fun x hx => names x (hOL ▸ hx)
  have ymOL : sweepName base k 0 ∉ OL := fun h => new 0 (namesOL _ h)
  have ndYm : (sweepName base k 0 :: OL).Nodup := List.nodup_cons.mpr ⟨ymOL,ndOL⟩
  have cntNew : ∀ x, (coreNames { U with y₁ := sweepName base k 0 } VNames uIn ++
      (f.hostOut :: rest.flatMap leafRibbons)).count x ≤ (sweepName base k 0 :: OL).count x := fun x => by
    simp only [hOL,coreNames,List.flatMap_cons,leafRibbons,List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨nodup_of_count_le ndYm cntNew,?_,?_⟩
  · intro o ho h
    have oN : o ∈ m.2.1.map Prod.fst := St.othersIn T o ho
    rcases List.mem_cons.mp (mem_of_count_le cntNew o h) with e | h'
    · exact new 0 (e ▸ oN)
    · exact St.others o ho (hOL ▸ h')
  · intro e he
    have keepCase : ∀ y ∈ m.2.1.map Prod.fst, σ y < base ∨ ∃ k' j, k' < k + 1 ∧ σ y = sweepName base k' j := by
      intro y hy
      by_cases yb : y = U.bin
      · rw [yb,sbo]; exact Or.inr ⟨k,1,Nat.lt_succ_self k,rfl⟩
      · rw [fixes y (nameNe y hy) yb]
        rcases St.fresh y hy with h | ⟨k',j,hk,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
    have he' : e ∈ (m₀.2.1.map Prod.fst).map σ := by simpa [Macro.rename,List.map_map,Function.comp_def] using he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he'
    rcases Macro.names_replaceRegion_sub m R R' I fr x hx with hx | hx
    · exact keepCase x hx
    · rw [frNames] at hx
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx
      rcases hx with h | h | h | h | h | h | h
      · subst h; exact keepCase _ (uNames _ (by simp)).1
      · subst h; exact keepCase _ (uNames _ (by simp)).1
      · subst h; exact keepCase _ (uNames _ (by simp)).1
      · subst h; rw [ymFix]; exact Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩
      · subst h; rw [sb]; rcases St.fresh _ binName with h | ⟨k',j,hk,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
      · exact keepCase x (names x (by simp [leafRibbons,h]))
      · subst h; rw [gFix]; exact Or.inr ⟨k,2,Nat.lt_succ_self k,rfl⟩

/-- **A leaf of the shore of the first corner slides** (Lemma 14.9): the drawing after the slide is again a state with
the same far end, on the rest of the interval, and the words of the far end are kept. -/
theorem sweepCore_after_next (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X)
    (hf : f.shore = s) :
    let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others
    T.SweepCore m' s { U with y₁ := sweepName base k 0 } VN VNames VOthers uIn f.hostOut vIn rest base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin)) ++
        FringeLeaf.nodes T (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1)
          U.bin)) ∧
    ∀ x ∈ VNames ++ VOthers, macroWord m' x = macroWord m x := by
  intro m'
  obtain ⟨wU,keepV,hs,lh,lv⟩ := T.sweepCore_after_words m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf
  obtain ⟨nd',oth,fr'⟩ := T.sweepCore_after_names m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf
  exact ⟨⟨(T.sweepCore_after_value m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf).2,
    T.sweepCore_after_nodes m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St hf,St.path.2,wU,hs,lh,lv,nd',
    oth,fr',St.empty,St.vports,St.vnames⟩,keepV⟩

end ReplayTable

end SymPlGH.Record.Direct
