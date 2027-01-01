module

public import SymPlGH.Even.Direct.Bigon.BigonSweepAfter

/-!
# One step of the sweep: the last leaf, of the shore of the second corner

See Lemma 14.9. In a state of the sweep whose last leaf has the shore
`!s` of the corner `V`, the leaf slides to the bare corner of the vertex of `V` (`macroDenote_slideBeforePlane`):
the value is kept and the drawing is again a state of the sweep, on the interval without its last leaf,
with the corner of `V` reading the host ribbon the leaf read and the wire of the strip of `V` cut at the new
ribbon `y_m`.

* `hostPath_append_single`, `ReplayTable.sweepState_before_data`, `ReplayTable.sweepState_before_value`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A host path ends with a leaf exactly when the path before it reaches the leaf's input and the
end is the leaf's output. -/
theorem hostPath_append_single : ∀ (fs : List FringeLeaf) (f : FringeLeaf) (a b : ℕ),
    HostPath a (fs ++ [f]) b ↔ HostPath a fs f.hostIn ∧ b = f.hostOut
  | [], f, a, b => by
      simp only [List.nil_append,HostPath]
  | g :: fs, f, a, b => by
      simp only [List.cons_append,HostPath]
      rw [hostPath_append_single fs f g.hostOut b]
      (first | (clear * -; tauto) | tauto)

/-- The end of a nonempty host path is the output of one of its leaves. -/
theorem hostPath_last : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b → fs ≠ [] → ∃ g ∈ fs, g.hostOut = b
  | [], _, _, _, h => absurd rfl h
  | [f], _, b, ⟨_,e⟩, _ => ⟨f,List.mem_singleton_self _,(show b = f.hostOut from e).symm⟩
  | f :: g :: rest, _, b, ⟨_,path⟩, _ => by
      obtain ⟨g',hg',e⟩ := hostPath_last (g :: rest) f.hostOut b path (List.cons_ne_nil _ _)
      exact ⟨g',List.mem_cons_of_mem _ hg',e⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The end of a host path is its start or a ribbon of one of its leaves. -/
theorem hostPath_last' (fs : List FringeLeaf) (a b : ℕ) (h : HostPath a fs b) : b = a ∨ b ∈ fs.flatMap leafRibbons := by
  rcases fs with _ | ⟨g,gs⟩
  · exact Or.inl h
  · exact Or.inr (path_finish_mem _ _ _ h (List.cons_ne_nil _ _))


/-- The host ribbon read by the last leaf of a host path is the start or a ribbon of the leaves before it,
and the list of the state can be rearranged to show it. -/
theorem lastIn_perm (fs : List FringeLeaf) (f : FringeLeaf) (uOut : ℕ) (path : HostPath uOut fs f.hostIn) :
    ∃ Rest : List ℕ, (uOut :: fs.flatMap leafRibbons).Perm (f.hostIn :: Rest) := by
  rcases fs with _ | ⟨g,gs⟩
  · have e : f.hostIn = uOut := path
    exact ⟨[],by rw [e]; rfl⟩
  · have h := path_finish_mem (g :: gs) uOut f.hostIn path (List.cons_ne_nil _ _)
    refine ⟨uOut :: ((g :: gs).flatMap leafRibbons).erase f.hostIn,?_⟩
    exact ((List.perm_cons_erase h).cons uOut).trans (List.Perm.swap _ _ _)

/-- The data of the slide of the last leaf of a state of the sweep, when it has the shore of `V`. -/
theorem sweepState_before_data (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: V.bin :: V.bout :: sweepName base k 1 ::
      sweepName base k 2 :: f.hostIn :: f.hostOut :: f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup ∧
    (∀ o ∈ V.others, o ∉ V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: V.bin :: V.bout ::
      sweepName base k 1 :: sweepName base k 2 :: f.hostIn :: f.hostOut :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)) ∧
    (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others).Subperm m.2.2 := by
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have path := ((hostPath_append_single fs f uOut f.hostOut).mp St.path).1
  obtain ⟨Rest,pRest⟩ := lastIn_perm fs f uOut path
  have pBig : (sideNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons)).Perm
      (sideNames U V uIn ++ ((f.hostIn :: Rest) ++ leafRibbons f)) := by
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.cons_append]
    exact List.Perm.append_left _ (pRest.append_right _)
  have ndAll := pBig.nodup_iff.mp St.nd
  simp only [leafRibbons] at ndAll
  have cnt : ∀ x, ([V.n,V.r,V.ℓ,V.y₁,V.y₂,uIn,V.bin,V.bout,f.hostIn,f.hostOut,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (sideNames U V uIn ++ ((f.hostIn :: Rest) ++ (f.hostOut :: f.input :: (linkLegs f.leg f.links ++
        f.links.flatMap fun l => [l.1,l.2.1])))).count x := fun x => by
    simp only [sideNames,chainYs,List.count_cons,List.count_append,List.count_nil]; omega
  have ndL0 := nodup_of_count_le ndAll cnt
  have memBig : ∀ x ∈ sideNames U V uIn ++ ((f.hostIn :: Rest) ++ (f.hostOut :: f.input :: (linkLegs f.leg f.links ++
      f.links.flatMap fun l => [l.1,l.2.1]))), x ∈ m.2.1.map Prod.fst := fun x hx => by
    refine names x (pBig.symm.subset ?_)
    simpa [leafRibbons] using hx
  have L0names : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,uIn,V.bin,V.bout,f.hostIn,f.hostOut,f.input] ++
      (linkLegs f.leg f.links ++ chainYs f.links), x ∈ m.2.1.map Prod.fst := fun x hx =>
    memBig x (mem_of_count_le cnt x hx)
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndBig := nodup_three_append ndL0 (fun h => new 0 (L0names _ h)) (fun h => new 1 (L0names _ h))
    (fun h => new 2 (L0names _ h)) (sn (by decide)) (sn (by decide)) (sn (by decide))
  have cnt' : ∀ x, (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: V.bin :: V.bout ::
      sweepName base k 1 :: sweepName base k 2 :: f.hostIn :: f.hostOut :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).count x ≤
      (sweepName base k 0 :: sweepName base k 1 :: sweepName base k 2 ::
        ([V.n,V.r,V.ℓ,V.y₁,V.y₂,uIn,V.bin,V.bout,f.hostIn,f.hostOut,f.input] ++
          (linkLegs f.leg f.links ++ chainYs f.links))).count x := fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨nodup_of_count_le ndBig cnt',fun o ho h => ?_,?_⟩
  · have oN : o ∈ m.2.1.map Prod.fst := St.portNames T o (by
      rw [portList_append,portList_append,portList_append]
      simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])
    have oOut := St.others o (List.mem_append_right _ ho)
    have h' := mem_of_count_le cnt' o h
    simp only [List.mem_cons] at h'
    rcases h' with e | e | e | h'
    · exact new 0 (e ▸ oN)
    · exact new 1 (e ▸ oN)
    · exact new 2 (e ▸ oN)
    · exact oOut (pBig.symm.subset (by simpa [leafRibbons] using mem_of_count_le cnt o h'))
  · have p : (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others ++
        (T.sideNodes s U uIn uOut ++ fs.flatMap (FringeLeaf.nodes T) ++ X)).Perm
        (T.sideNodes s U uIn uOut ++ T.sideNodesV (!s) V f.hostOut uIn ++
            (fs ++ [f]).flatMap (FringeLeaf.nodes T) ++ X) := by
      rw [List.perm_iff_count]; intro v
      simp only [slideBeforeOldPlane,sideNodes,sideNodesV,List.flatMap_append,List.flatMap_cons,
          List.flatMap_nil,List.append_nil,
        List.count_append,List.count_cons,List.cons_append,List.nil_append,List.count_nil]; omega
    exact (List.sublist_append_left _ _).subperm.trans (p.trans St.nodes.symm).subperm

/-- **The last leaf, of the shore of the second corner, slides** (Lemma 14.9): the value is kept. -/
theorem sweepState_before_value (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
      (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout (sweepName base k 1) (sweepName base k 2) V.others) ∧
    (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout
      (sweepName base k 1) (sweepName base k 2) V.others).WellFormed := by
  have hv := ((hostPath_append_single fs f uOut vIn).mp St.path).2
  subst hv
  obtain ⟨nd,othersOut,sub⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  obtain ⟨wℓ,wn,wr,wy,oldW,basedW,wbin,wbout⟩ := St.wordsV
  have shape := (St.leaves f (by simp)).1
  have path := ((hostPath_append_single fs f uOut f.hostOut).mp St.path).1
  have hin_host : macroWord m f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord m) _ _ (fs ++ [f]) uOut St.path (St.hosts uOut (by simp)) St.leafHosts f (by simp)
  exact T.macroDenote_slideBeforePlane m St.wf (!s) f hf V.ℓ V.n V.r V.y₁ V.y₂ _ f.hostIn f.hostOut uIn V.bin V.bout _ _
    (macroWord m V.y₁) V.others sub rfl rfl nd othersOut (new 0) (new 1) (new 2) wℓ wn wr
    hin_host (St.hosts _ (by simp)) (St.hosts uIn (by simp)) wbin wbout rfl wy
    oldW basedW shape.member shape.flags shape.chain shape.oldInput

/-- The nodes after the slide of the last leaf, of the shore of the second corner. -/
theorem sweepState_before_nodes (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others).2.2.Perm
      (T.sideNodes s U uIn uOut ++ T.sideNodesV (!s) { V with y₂ := sweepName base k 0 } f.hostIn uIn ++
        fs.flatMap (FringeLeaf.nodes T) ++
        (X.map (renameNode (Equiv.swap (sweepName base k 1) V.bout)) ++
          FringeLeaf.nodes T (slideLeaf f (sweepName base k 0) V.y₂
              (sweepName base k 2) V.bout (sweepName base k 1)))) := by
  have wf' := (T.sweepState_before_value m s U V uIn uOut vIn fs f base e₀ k X St hf).2
  have hv := ((hostPath_append_single fs f uOut vIn).mp St.path).2
  subst hv
  have rpath := ((hostPath_append_single fs f uOut f.hostOut).mp St.path).1
  obtain ⟨nd,othersOut,sub⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have hm' : T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn V.bin V.bout
      (sweepName base k 1) (sweepName base k 2) V.others =
      (m.replaceRegion (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others)
        (T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
            f.hostIn uIn V.bin V.bout (sweepName base k 1)
          (sweepName base k 2) V.others)
        (V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links)
        (slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂
            (sweepName base k 1) f.hostOut (sweepName base k 2))).rename
        (Equiv.swap (sweepName base k 1) V.bout) := rfl
  rw [hm'] at wf' ⊢
  set R := T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others with hR
  set R' := T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
      f.hostIn uIn V.bin V.bout (sweepName base k 1)
    (sweepName base k 2) V.others with hR'
  set I := V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1)
      f.hostOut (sweepName base k 2) with hfr
  set σ := Equiv.swap (sweepName base k 1) V.bout with hσ
  set m₀ := m.replaceRegion R R' I fr with hm₀
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndAll := St.nd
  have boutApart : (V.bout :: ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin] ++ ([uIn] ++
      (uOut :: (fs ++ [f]).flatMap leafRibbons)))).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨boutOut,-⟩ := List.nodup_cons.mp boutApart
  have nameNe : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 1 := fun x hx e => new 1 (e ▸ hx)
  have fixes : ∀ x, x ≠ sweepName base k 1 → x ≠ V.bout → σ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have bigMem : ∀ x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons, x ≠ V.bout := fun x hx e =>
    boutOut (e ▸ List.mem_append_right _ (List.mem_append_right _ hx))
  have hinMem : f.hostIn ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := by
    rcases hostPath_last' fs uOut f.hostIn rpath with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by rw [List.flatMap_append]; exact List.mem_append_left _ h)
  have fRibMem : ∀ x ∈ leafRibbons f, x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := fun x hx =>
    List.mem_cons_of_mem _ (by simp [List.flatMap_append,hx])
  have fsRibMem : ∀ x ∈ fs.flatMap leafRibbons, x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := fun x hx =>
    List.mem_cons_of_mem _ (by simp only [List.flatMap_append,List.mem_append]; exact Or.inl hx)
  have vNames : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,uIn], x ∈ m.2.1.map Prod.fst ∧ x ≠ V.bout := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    refine ⟨names x (by rcases hx with h | h | h | h | h | h | h <;> simp [sideNames,h]),fun e => boutOut ?_⟩
    rw [← e]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have vFix : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,uIn], σ x = x := fun x hx =>
    fixes x (nameNe x (vNames x hx).1) (vNames x hx).2
  have boutName : V.bout ∈ m.2.1.map Prod.fst := names V.bout (by simp [sideNames])
  have ymFix : σ (sweepName base k 0) = sweepName base k 0 :=
    fixes _ (sn (by decide)) (fun e => new 0 (e ▸ boutName))
  have gFix : σ (sweepName base k 2) = sweepName base k 2 :=
    fixes _ (sn (by decide)) (fun e => new 2 (e ▸ boutName))
  have sb : σ (sweepName base k 1) = V.bout := by rw [hσ]; exact Equiv.swap_apply_left _ _
  have sbo : σ V.bout = sweepName base k 1 := by rw [hσ]; exact Equiv.swap_apply_right _ _
  have bigFix : ∀ x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons, σ x = x := fun x hx =>
    fixes x (nameNe x (names x (List.mem_append_right _ hx))) (bigMem x hx)
  have oldFix : ∀ v ∈ m.2.2, (∀ p ∈ v.2, p.1 ≠ V.bout) → renameNode σ v = v := fun v hv h =>
    renameNode_swap_eq_self _ _ v (fun hp => by
      obtain ⟨p,hp,e⟩ := List.mem_map.mp hp
      exact nameNe _ (St.wf.ports v hv p hp) e) (fun hp => by
      obtain ⟨p,hp,e⟩ := List.mem_map.mp hp
      exact h p hp e)
  set Y := T.sideNodes s U uIn uOut ++ fs.flatMap (FringeLeaf.nodes T) ++ X with hY
  have pR : (R ++ Y).Perm m.2.2 := by
    refine List.Perm.trans ?_ St.nodes.symm
    rw [List.perm_iff_count]; intro v
    simp only [hR,slideBeforeOldPlane,sideNodes,sideNodesV,hY,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_append,List.count_cons,List.cons_append,List.nil_append,List.count_nil]; omega
  have pE : (eraseAll m.2.2 R).Perm Y := (List.perm_append_right_iff R).mp
    (((eraseAll_append_perm m.2.2 R sub).trans pR.symm).trans List.perm_append_comm)
  have inM : ∀ v ∈ Y, v ∈ m.2.2 := fun v hv => pR.subset (List.mem_append_right _ hv)
  have sideUfix : (T.sideNodes s U uIn uOut).map (renameNode σ) = T.sideNodes s U uIn uOut := by
    refine (List.map_congr_left fun v hv => oldFix v (inM v (by simp [hY,hv])) fun p hp e => ?_).trans (List.map_id _)
    have mem : p.1 ∈ portList (T.sideNodes s U uIn uOut) := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
    have hUp : portList (T.sideNodes s U uIn uOut) =
        U.n :: U.r :: (U.others ++ [U.ℓ,U.y₁,U.n,U.y₂,U.r,U.bin,U.bout,U.ℓ,uIn,uOut]) := by
      simp [sideNodes,sideNodesV,portList,ports_copyNode,stripNode,cornerNode]
    rw [hUp,e] at mem
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at mem
    rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact St.others V.bout (List.mem_append_left _ h) (by simp [sideNames])
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact boutOut (by rw [h]; simp)
    · exact bigMem _ List.mem_cons_self h.symm
  have fsFix : (fs.flatMap (FringeLeaf.nodes T)).map (renameNode σ) = fs.flatMap (FringeLeaf.nodes T) := by
    refine (List.map_congr_left fun v hv => oldFix v (inM v (by simp [hY,hv])) fun p hp e => ?_).trans (List.map_id _)
    obtain ⟨g,hg,hv⟩ := List.mem_flatMap.mp hv
    have hp' := leaf_ports T g v hv p hp
    rcases List.mem_cons.mp hp' with h | h
    · rcases hostPath_hostIn_mem fs uOut f.hostIn rpath g hg with h' | h'
      · exact bigMem uOut List.mem_cons_self (by rw [← e,h,h'])
      · exact bigMem _ (fsRibMem _ h') (by rw [← e,h])
    · exact bigMem _ (fsRibMem _ (List.mem_flatMap.mpr ⟨g,hg,h⟩)) (by rw [← e])
  have legRib : ∀ e ∈ linkLegs f.leg f.links, e ∈ leafRibbons f := fun e he => by simp [leafRibbons,he]
  have ysRib : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := fun l hl =>
    ⟨by simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap];
        right; right; right; exact ⟨l,hl,by simp⟩,
      by simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap];
          right; right; right; exact ⟨l,hl,by simp⟩⟩
  have fixRib : ∀ x ∈ leafRibbons f, σ x = x := fun x hx => bigFix x (fRibMem x hx)
  have othFix : ∀ o ∈ V.others, σ o = o := fun o ho => by
    have oN : o ∈ m.2.1.map Prod.fst := St.portNames T o (by
      rw [portList_append,portList_append,portList_append]
      simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])
    exact fixes o (nameNe o oN) (fun e => St.others o (List.mem_append_right _ ho) (by simp [sideNames,e]))
  have renNode : ∀ v : MacroVertex, (∀ p ∈ v.2, σ p.1 = p.1) → renameNode σ v = v := fun v h => by
    unfold renameNode
    obtain ⟨l,ps⟩ := v
    simp only [Prod.mk.injEq,true_and]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun p hp => by rw [h p hp]; rfl
  have leafRen : (slideLeaf f (sweepName base k 0) V.y₂ (sweepName base k 2) (sweepName base k 1) V.bout).renameAll σ =
      slideLeaf f (sweepName base k 0) V.y₂ (sweepName base k 2) V.bout (sweepName base k 1) := by
    have links : (f.links ++ [(sweepName base k 0,V.y₂,sweepName base k 2,true)]).map
        (fun l => (σ l.1,σ l.2.1,σ l.2.2.1,l.2.2.2)) =
            f.links ++ [(sweepName base k 0,V.y₂,sweepName base k 2,true)] := by
      rw [List.map_append]
      congr 1
      · conv_rhs => rw [← List.map_id f.links]
        refine List.map_congr_left fun l hl => ?_
        rw [fixRib _ (ysRib l hl).1,fixRib _ (ysRib l hl).2,fixRib _ (legRib _ (link_next_mem f.leg f.links l hl))]
        rfl
      · simp only [List.map_cons,List.map_nil,ymFix,gFix,vFix V.y₂ (by simp)]
    simp only [FringeLeaf.renameAll,slideLeaf,links,fixRib f.input (by simp [leafRibbons]),
      fixRib f.leg (legRib _ (head_mem_linkLegs _ _)),sb,sbo]
  have R'map : R'.map (renameNode σ) = [copyNode T.L (V.n :: (V.others ++ [V.r])),
      stripNode (T.strip (!s)) V.ℓ V.y₁ (sweepName base k 0) V.n,cornerNode (T.L.corner (!s)) V.ℓ f.hostIn uIn,
      cornerNode (T.L.corner (!s)) V.r V.bin V.bout] ++
      FringeLeaf.nodes T (slideLeaf f (sweepName base k 0) V.y₂ (sweepName base k 2) V.bout (sweepName base k 1)) := by
    simp only [hR',slideNewNodesPlane,List.map_cons,List.cons_append,List.nil_append]
    rw [fringeNodes_renameAll T σ,leafRen]
    congr 1
    · refine renNode _ fun p hp => ?_
      simp only [copyNode,List.mem_map,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,
        or_false] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      rcases hx with rfl | hx | rfl
      · exact vFix _ (by simp)
      · exact othFix x hx
      · exact vFix _ (by simp)
    congr 1
    · refine renNode _ fun p hp => ?_
      simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact vFix _ (by simp)
      · exact vFix _ (by simp)
      · exact vFix _ (by simp)
      · exact ymFix
    congr 1
    · refine renNode _ fun p hp => ?_
      simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact vFix _ (by simp)
      · exact bigFix _ hinMem
      · exact vFix _ (by simp)
    congr 1
    simp only [renameNode,cornerNode,List.map_cons,List.map_nil,vFix V.r (by simp),vFix V.bin (by simp),sb]
  show ((eraseAll m.2.2 R ++ R').map (renameNode σ)).Perm _
  rw [List.map_append]
  refine ((pE.map (renameNode σ)).append_right _).trans ?_
  rw [hY,List.map_append,List.map_append,sideUfix,fsFix,R'map]
  rw [List.perm_iff_count]; intro v
  simp only [sideNodes,sideNodesV,List.count_append,List.count_cons,List.count_nil]; omega

/-- The words after the slide of the last leaf, of the shore of the second corner. -/
theorem sweepState_before_words (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    T.SideWords (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
        f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others)) s U ∧
    T.SideWords (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
        f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others)) (!s) { V with y₂ := sweepName base k 0 } ∧
    (∀ e ∈ [uIn,uOut,f.hostIn], macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
        (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others) e = [(T.L.host,false)]) ∧
    (∀ g ∈ fs, macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
        f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others) g.hostOut = [(T.L.host,false)]) ∧
    (∀ g ∈ fs, T.LeafShape (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂
        (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others)) g ∧
      PathChain T.letterPath 1 (macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
        f.hostIn vIn uIn V.bin V.bout (sweepName base k 1) (sweepName base k 2) V.others) g.input)) := by
  have wf' := (T.sweepState_before_value m s U V uIn uOut vIn fs f base e₀ k X St hf).2
  have hv := ((hostPath_append_single fs f uOut vIn).mp St.path).2
  subst hv
  have rpath := ((hostPath_append_single fs f uOut f.hostOut).mp St.path).1
  obtain ⟨nd,othersOut,sub⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have hm' : T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn V.bin V.bout
      (sweepName base k 1) (sweepName base k 2) V.others =
      (m.replaceRegion (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others)
        (T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
            f.hostIn uIn V.bin V.bout (sweepName base k 1)
          (sweepName base k 2) V.others)
        (V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links)
        (slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂
            (sweepName base k 1) f.hostOut (sweepName base k 2))).rename
        (Equiv.swap (sweepName base k 1) V.bout) := rfl
  rw [hm'] at wf' ⊢
  set R := T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others with hR
  set R' := T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
      f.hostIn uIn V.bin V.bout (sweepName base k 1)
    (sweepName base k 2) V.others with hR'
  set I := V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1)
      f.hostOut (sweepName base k 2) with hfr
  set σ := Equiv.swap (sweepName base k 1) V.bout with hσ
  set m₀ := m.replaceRegion R R' I fr with hm₀
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndAll := St.nd
  have boutApart : (V.bout :: ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin] ++ ([uIn] ++
      (uOut :: (fs ++ [f]).flatMap leafRibbons)))).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨boutOut,-⟩ := List.nodup_cons.mp boutApart
  have nameNe : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 1 := fun x hx e => new 1 (e ▸ hx)
  have fixes : ∀ x, x ≠ sweepName base k 1 → x ≠ V.bout → σ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have bigMem : ∀ x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons, x ≠ V.bout := fun x hx e =>
    boutOut (e ▸ List.mem_append_right _ (List.mem_append_right _ hx))
  have hinMem : f.hostIn ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := by
    rcases hostPath_last' fs uOut f.hostIn rpath with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by rw [List.flatMap_append]; exact List.mem_append_left _ h)
  have fRibMem : ∀ x ∈ leafRibbons f, x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := fun x hx =>
    List.mem_cons_of_mem _ (by simp [List.flatMap_append,hx])
  have fsRibMem : ∀ x ∈ fs.flatMap leafRibbons, x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := fun x hx =>
    List.mem_cons_of_mem _ (by simp only [List.flatMap_append,List.mem_append]; exact Or.inl hx)
  have vNames : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,uIn], x ∈ m.2.1.map Prod.fst ∧ x ≠ V.bout := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    refine ⟨names x (by rcases hx with h | h | h | h | h | h | h <;> simp [sideNames,h]),fun e => boutOut ?_⟩
    rw [← e]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have vFix : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,uIn], σ x = x := fun x hx =>
    fixes x (nameNe x (vNames x hx).1) (vNames x hx).2
  have boutName : V.bout ∈ m.2.1.map Prod.fst := names V.bout (by simp [sideNames])
  have ymFix : σ (sweepName base k 0) = sweepName base k 0 :=
    fixes _ (sn (by decide)) (fun e => new 0 (e ▸ boutName))
  have gFix : σ (sweepName base k 2) = sweepName base k 2 :=
    fixes _ (sn (by decide)) (fun e => new 2 (e ▸ boutName))
  have sb : σ (sweepName base k 1) = V.bout := by rw [hσ]; exact Equiv.swap_apply_left _ _
  have sbo : σ V.bout = sweepName base k 1 := by rw [hσ]; exact Equiv.swap_apply_right _ _
  have bigFix : ∀ x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons, σ x = x := fun x hx =>
    fixes x (nameNe x (names x (List.mem_append_right _ hx))) (bigMem x hx)
  have ndF : (fr.map Prod.fst).Nodup := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have frNames : fr.map Prod.fst = V.n :: V.r :: V.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
      (linkLegs f.leg f.links ++ [sweepName base k 2]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  have wRen : ∀ e, macroWord (m₀.rename σ) e = macroWord m₀ (σ e) := fun e => macroWord_rename_swap m₀ _ _ e
  have kept : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I → e ≠ V.bout → macroWord (m₀.rename σ) e = macroWord m e := by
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
  have reused : ∀ e ∈ [V.n,V.r,V.ℓ], macroWord (m₀.rename σ) e = macroWord m e := by
    intro e he
    rw [wRen,vFix e (by simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢; (first | (clear * -; tauto) | tauto))]
    have mem : (e,m.address e) ∈ fr := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      simp only [hfr,slideFresh,List.mem_append,List.mem_cons,Prod.mk.injEq]
      rcases he with rfl | rfl | rfl <;> simp
    rw [macroWord_replaceRegion_fresh m R R' I fr ndF e _ mem (fun _ => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he; simp only [hI,List.mem_cons]; (first | (clear * -; tauto) | tauto))]
    rfl
  have ymWord : macroWord (m₀.rename σ) (sweepName base k 0) = macroWord m V.y₂ := by
    rw [wRen,ymFix,macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address V.y₂) (by simp [hfr,slideFresh])
      (fun h => absurd h (new 0))]
    rfl
  have boutWord : macroWord (m₀.rename σ) V.bout = [(T.L.host,false)] := by
    rw [wRen,sbo,macroWord_replaceRegion_fresh m R R' I fr ndF _ (m.address f.hostOut) (by simp [hfr,slideFresh])
      (fun h => absurd h (new 1))]
    exact St.leafHosts f (by simp)
  obtain ⟨wℓ,wn,wr,wy,oldW,basedW,wbin,wbout⟩ := St.wordsU
  obtain ⟨vℓ,vn,vr,vy,voldW,vbasedW,vbin,vbout⟩ := St.wordsV
  set E := [U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,uIn,uOut,V.y₁,V.bin] ++ fs.flatMap leafRibbons with hE
  have ndE : (E ++ ([V.n,V.r,V.ℓ,f.hostOut] ++ linkLegs f.leg f.links)).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [hE,sideNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,
      List.count_cons,List.count_append,List.count_nil]; omega
  have EsubOL : ∀ x ∈ E, x ∈ sideNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons) :=
    mem_of_count_le fun x => by
      simp only [hE,sideNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,
        List.count_cons,List.count_append,List.count_nil]; omega
  have boutE : V.bout ∉ E := (List.nodup_cons.mp (nodup_of_count_le ndAll fun x => by
    simp only [hE,sideNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,
      List.count_cons,List.count_append,List.count_nil]
    omega : (V.bout :: E).Nodup)).1
  have kE : ∀ x ∈ E, macroWord (m₀.rename σ) x = macroWord m x := fun x hx =>
    kept x (names x (EsubOL x hx)) (fun h => List.disjoint_of_nodup_append ndE hx h) (fun e => boutE (e ▸ hx))
  have hinKept : macroWord (m₀.rename σ) f.hostIn = macroWord m f.hostIn := by
    rcases hostPath_last' fs uOut f.hostIn rpath with h | h
    · rw [h]; exact kE _ (by simp [hE])
    · exact kE _ (by simp [hE,h])
  have fsKept : ∀ g ∈ fs, ∀ x ∈ leafRibbons g, macroWord (m₀.rename σ) x = macroWord m x := fun g hg x hx =>
    kE x (by simp only [hE,List.mem_append]; right; exact List.mem_flatMap.mpr ⟨g,hg,hx⟩)
  have hin_host : macroWord m f.hostIn = [(T.L.host,false)] :=
    hostPath_hostIn_word (macroWord m) _ _ (fs ++ [f]) uOut St.path (St.hosts uOut (by simp)) St.leafHosts f (by simp)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨by rw [kE U.ℓ (by simp [hE])]; exact wℓ,by rw [kE U.n (by simp [hE])]; exact wn,
      by rw [kE U.r (by simp [hE])]; exact wr,by rw [kE U.y₂ (by simp [hE]),kE U.y₁ (by simp [hE])]; exact wy,
      by rw [kE U.y₁ (by simp [hE])]; exact oldW,by rw [kE U.y₁ (by simp [hE])]; exact basedW,
      by rw [kE U.bin (by simp [hE])]; exact wbin,by rw [kE U.bout (by simp [hE])]; exact wbout⟩
  · exact ⟨(reused V.ℓ (by simp)).trans vℓ,(reused V.n (by simp)).trans vn,(reused V.r (by simp)).trans vr,
      by rw [ymWord,kE V.y₁ (by simp [hE])]; exact vy,by rw [kE V.y₁ (by simp [hE])]; exact voldW,
      by rw [kE V.y₁ (by simp [hE])]; exact vbasedW,by rw [kE V.bin (by simp [hE])]; exact vbin,boutWord⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [kE _ (by simp [hE])]; exact St.hosts _ (by simp)
    · rw [kE _ (by simp [hE])]; exact St.hosts _ (by simp)
    · rw [hinKept]; exact hin_host
  · intro g hg
    rw [fsKept g hg g.hostOut (by simp [leafRibbons])]
    exact St.leafHosts g (List.mem_append_left _ hg)
  · intro g hg
    obtain ⟨shape,based⟩ := St.leaves g (List.mem_append_left _ hg)
    exact ⟨LeafShape.congr T shape (fsKept g hg),by rw [fsKept g hg g.input (by simp [leafRibbons])]; exact based⟩

/-- The names after the slide of the last leaf, of the shore of the second corner. -/
theorem sweepState_before_names (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    (sideNames U { V with y₂ := sweepName base k 0 } uIn ++ (uOut :: fs.flatMap leafRibbons)).Nodup ∧
    (∀ o ∈ U.others ++ V.others, o ∉ sideNames U { V with y₂ := sweepName base k 0 } uIn ++
      (uOut :: fs.flatMap leafRibbons)) ∧
    (∀ e ∈ (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others).2.1.map Prod.fst,
            e < base ∨ ∃ k' j, k' < k + 1 ∧ e = sweepName base k' j) := by
  have wf' := (T.sweepState_before_value m s U V uIn uOut vIn fs f base e₀ k X St hf).2
  have hv := ((hostPath_append_single fs f uOut vIn).mp St.path).2
  subst hv
  have rpath := ((hostPath_append_single fs f uOut f.hostOut).mp St.path).1
  obtain ⟨nd,othersOut,sub⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have hm' : T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn V.bin V.bout
      (sweepName base k 1) (sweepName base k 2) V.others =
      (m.replaceRegion (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others)
        (T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
            f.hostIn uIn V.bin V.bout (sweepName base k 1)
          (sweepName base k 2) V.others)
        (V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links)
        (slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂
            (sweepName base k 1) f.hostOut (sweepName base k 2))).rename
        (Equiv.swap (sweepName base k 1) V.bout) := rfl
  rw [hm'] at wf' ⊢
  set R := T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others with hR
  set R' := T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0)
      f.hostIn uIn V.bin V.bout (sweepName base k 1)
    (sweepName base k 2) V.others with hR'
  set I := V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links with hI
  set fr := slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1)
      f.hostOut (sweepName base k 2) with hfr
  set σ := Equiv.swap (sweepName base k 1) V.bout with hσ
  set m₀ := m.replaceRegion R R' I fr with hm₀
  have sn : ∀ {j j'}, j ≠ j' → sweepName base k j ≠ sweepName base k j' := fun h e =>
    h (sweepName_injective base e).2
  have ndAll := St.nd
  have boutApart : (V.bout :: ([U.n,U.r,U.ℓ,U.y₁,U.y₂,U.bin,U.bout,V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin] ++ ([uIn] ++
      (uOut :: (fs ++ [f]).flatMap leafRibbons)))).Nodup := nodup_of_count_le ndAll fun x => by
    simp only [sideNames,List.count_cons,List.count_append,List.count_nil]; omega
  obtain ⟨boutOut,-⟩ := List.nodup_cons.mp boutApart
  have nameNe : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 1 := fun x hx e => new 1 (e ▸ hx)
  have fixes : ∀ x, x ≠ sweepName base k 1 → x ≠ V.bout → σ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have bigMem : ∀ x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons, x ≠ V.bout := fun x hx e =>
    boutOut (e ▸ List.mem_append_right _ (List.mem_append_right _ hx))
  have hinMem : f.hostIn ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := by
    rcases hostPath_last' fs uOut f.hostIn rpath with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by rw [List.flatMap_append]; exact List.mem_append_left _ h)
  have fRibMem : ∀ x ∈ leafRibbons f, x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := fun x hx =>
    List.mem_cons_of_mem _ (by simp [List.flatMap_append,hx])
  have fsRibMem : ∀ x ∈ fs.flatMap leafRibbons, x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons := fun x hx =>
    List.mem_cons_of_mem _ (by simp only [List.flatMap_append,List.mem_append]; exact Or.inl hx)
  have vNames : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,uIn], x ∈ m.2.1.map Prod.fst ∧ x ≠ V.bout := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    refine ⟨names x (by rcases hx with h | h | h | h | h | h | h <;> simp [sideNames,h]),fun e => boutOut ?_⟩
    rw [← e]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have vFix : ∀ x ∈ [V.n,V.r,V.ℓ,V.y₁,V.y₂,V.bin,uIn], σ x = x := fun x hx =>
    fixes x (nameNe x (vNames x hx).1) (vNames x hx).2
  have boutName : V.bout ∈ m.2.1.map Prod.fst := names V.bout (by simp [sideNames])
  have ymFix : σ (sweepName base k 0) = sweepName base k 0 :=
    fixes _ (sn (by decide)) (fun e => new 0 (e ▸ boutName))
  have gFix : σ (sweepName base k 2) = sweepName base k 2 :=
    fixes _ (sn (by decide)) (fun e => new 2 (e ▸ boutName))
  have sb : σ (sweepName base k 1) = V.bout := by rw [hσ]; exact Equiv.swap_apply_left _ _
  have sbo : σ V.bout = sweepName base k 1 := by rw [hσ]; exact Equiv.swap_apply_right _ _
  have bigFix : ∀ x ∈ uOut :: (fs ++ [f]).flatMap leafRibbons, σ x = x := fun x hx =>
    fixes x (nameNe x (names x (List.mem_append_right _ hx))) (bigMem x hx)
  have frNames : fr.map Prod.fst = V.n :: V.r :: V.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
      (linkLegs f.leg f.links ++ [sweepName base k 2]) := by
    rw [hfr,slideFresh_names,linkLegs_append_single]
  have ymOL : sweepName base k 0 ∉ sideNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons) :=
    fun h => new 0 (names _ h)
  have ndYm := List.nodup_cons.mpr ⟨ymOL,ndAll⟩
  have cntNew : ∀ x, (sideNames U { V with y₂ := sweepName base k 0 } uIn ++ (uOut :: fs.flatMap leafRibbons)).count x ≤
      (sweepName base k 0 :: (sideNames U V uIn ++ (uOut :: (fs ++ [f]).flatMap leafRibbons))).count x := fun x => by
    simp only [sideNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,
      List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨nodup_of_count_le ndYm cntNew,?_,?_⟩
  · intro o ho h
    have oN : o ∈ m.2.1.map Prod.fst := by
      rcases List.mem_append.mp ho with ho | ho
      · exact St.portNames T o (by
          rw [portList_append,portList_append,portList_append]; simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])
      · exact St.portNames T o (by
          rw [portList_append,portList_append,portList_append]; simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])
    rcases List.mem_cons.mp (mem_of_count_le cntNew o h) with e | h'
    · exact new 0 (e ▸ oN)
    · exact St.others o ho h'
  · intro e he
    have keepCase : ∀ y ∈ m.2.1.map Prod.fst, σ y < base ∨ ∃ k' j, k' < k + 1 ∧ σ y = sweepName base k' j := by
      intro y hy
      by_cases yb : y = V.bout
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
      · subst h; exact keepCase _ (vNames _ (by simp)).1
      · subst h; exact keepCase _ (vNames _ (by simp)).1
      · subst h; exact keepCase _ (vNames _ (by simp)).1
      · subst h; rw [ymFix]; exact Or.inr ⟨k,0,Nat.lt_succ_self k,rfl⟩
      · subst h; rw [sb]; rcases St.fresh _ boutName with h | ⟨k',j,hk,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
      · exact keepCase x (names x (List.mem_append_right _ (fRibMem x (by simp [leafRibbons,h]))))
      · subst h; rw [gFix]; exact Or.inr ⟨k,2,Nat.lt_succ_self k,rfl⟩

/-- **The last leaf, of the shore of the second corner, slides** (Lemma 14.9): the drawing after the slide is again a
state of the sweep, on the interval without its last leaf. -/
theorem sweepState_before_next (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) (hf : f.shore = !s) :
    T.SweepState (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn vIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others) s U { V with y₂ := sweepName base k 0 }
            uIn uOut f.hostIn fs base e₀ (k+1)
      (X.map (renameNode (Equiv.swap (sweepName base k 1) V.bout)) ++
        FringeLeaf.nodes T (slideLeaf f (sweepName base k 0) V.y₂ (sweepName base k 2) V.bout
          (sweepName base k 1))) := by
  obtain ⟨wU,wV,hs,lh,lv⟩ := T.sweepState_before_words m s U V uIn uOut vIn fs f base e₀ k X St hf
  obtain ⟨nd',oth,fr'⟩ := T.sweepState_before_names m s U V uIn uOut vIn fs f base e₀ k X St hf
  exact ⟨(T.sweepState_before_value m s U V uIn uOut vIn fs f base e₀ k X St hf).2,
    T.sweepState_before_nodes m s U V uIn uOut vIn fs f base e₀ k X St hf,
    ((hostPath_append_single fs f uOut vIn).mp St.path).1,wU,wV,hs,lh,lv,nd',oth,fr',St.empty⟩

end ReplayTable

end SymPlGH.Record.Direct
