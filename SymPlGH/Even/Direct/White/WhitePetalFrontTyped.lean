module

public import SymPlGH.Even.Direct.White.WhitePetalTyped
public import SymPlGH.Even.Direct.White.WhitePetalFront

/-!
# The front of the move of a white leaf petal keeps the typing of the route

Lemmas 14.11 and 14.34. The contraction of the stem of the
leaf identifies ribbons with equal words (the host ribbons of its corner, the two `Y` ribbons of each strip), so it is a
typed step (`typedStep_mergeRegion`), and the loop passage is typed (`petalConnect_typed`): `petalFront_typed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The front of the move of a white leaf petal keeps the typing of the route** (Lemmas 14.11 and 14.34),
under the hypotheses of `petalFront_spec` and with the physical labels of list `1`. -/
theorem petalFront_typed (R : RouteTyping) (Pone : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool) (rv : ℕ) (Lv : List StripLink) (av bv : ℕ)
    (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fv : List FringeLeaf) (bx rb : ℕ) (Ob : List ℕ)
    (Lb : List StripLink) (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (hn : m.2.2.Perm (T.stemRegion (!s) rv av bv Lv ++
      ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fv).flatMap (FringeLeaf.nodes T)) ++
        (linkNodes (T.strip s) rx Lx ++ ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++
          ([cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb] ++ X₀))))))
    (ndv : (av :: bv :: (linkLegs rv Lv ++ chainYs Lv)).Nodup)
    (cwv : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rv Lv)
    (wav : macroWord m av = [(T.L.host,false)]) (wbv : macroWord m bv = [(T.L.host,false)])
    (rxOb : rx ∈ Ob)
    (pathx : HostPath hx fx av) (pathv : HostPath bv fv bx)
    (ndPath : (hx :: (fx ++ fv).flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fx ++ fv, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fx ++ fv, macroWord m f.hostOut = [(T.L.host,false)])
    (inputsBased : ∀ f ∈ fx ++ fv, PathChain T.letterPath 1 (macroWord m f.input))
    (wax : macroWord m ax = [(T.L.host,false)]) (whx : macroWord m hx = [(T.L.host,false)])
    (wbx : macroWord m bx = [(T.L.host,false)]) (whb : macroWord m hb = [(T.L.host,false)])
    (cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (cwb : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rb Lb)
    (wOb : ∀ o ∈ Ob, macroWord m o = [(T.L.strand s,false)])
    (ndb : (Ob ++ (linkLegs rb Lb ++ chainYs Lb)).Nodup)
    (ndx : ((linkLegs rx Lx).tail ++ chainYs Lx).Nodup)
    (phys : (Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail ++ (ax :: hx :: (fx ++ fv).flatMap leafRibbons ++ [hb])).Nodup)
    (ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lb,
      y ∉ Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail ++ hx :: pathInternal (fx ++ fv))
    (fixed : ∀ e ∈ ax :: hx :: (fx ++ fv).flatMap leafRibbons ++ (Ob ++ (linkLegs rb Lb ++ chainYs Lb)) ++
        ((linkLegs rx Lx).tail ++ chainYs Lx) ++ [hb],
      e ∉ linkLegs rv Lv ∧ e ∉ (stemPairs av bv Lv).map Prod.snd)
    (fresh : ((fx ++ fv).flatMap leafOld).map σ ++ [g,B,B'] ++ (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb))
      |>.Nodup)
    (freshOut : ∀ x ∈ ((fx ++ fv).flatMap leafOld).map σ ++ [g,B,B'] ++
      (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb)), x ∉ m.2.1.map Prod.fst)
    (tbO : tb.map (·.1) = Ob) (tbOut : chainOut Bc tb = Bc')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m (T.petalFront m s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) := by
  set ρ := mergeRename (stemPairs av bv Lv) with hρ
  set m₁ := m.mergeRegion (T.stemRegion (!s) rv av bv Lv) (linkLegs rv Lv) (stemPairs av bv Lv) with hm₁
  set fv' := fv.map (FringeLeaf.renameAll ρ) with hfv'
  obtain ⟨v₁,wf₁,nodes₁⟩ := T.mergeStem_spec m wf (!s) rv av bv Lv _ hn ndv cwv wav wbv
  set FL := ax :: hx :: (fx ++ fv).flatMap leafRibbons ++ (Ob ++ (linkLegs rb Lb ++ chainYs Lb)) ++
    ((linkLegs rx Lx).tail ++ chainYs Lx) ++ [hb] with hFL
  have ndPairs : ((stemPairs av bv Lv).map Prod.fst ++ (stemPairs av bv Lv).map Prod.snd).Nodup := by
    have sub : (av :: bv :: chainYs Lv).Sublist (av :: bv :: (linkLegs rv Lv ++ chainYs Lv)) :=
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right _ _))
    refine (List.Perm.nodup_iff ?_).mp (ndv.sublist sub)
    rw [List.perm_iff_count]; intro x
    have c₃ := count_flatMap_pair Lv x
    simp only [stemPairs,chainYs,List.map_cons,List.map_map,Function.comp_def,List.count_append,List.count_cons,
      List.count_nil] at c₃ ⊢
    omega
  have fixE : ∀ e ∈ FL, ρ e = e := fun e he => mergeRename_off_snd _ e (fixed e he).2
  have keepW : ∀ e ∈ FL, macroWord m₁ e = macroWord m e := fun e he =>
    Macro.macroWord_mergeRegion m _ _ _ e (fixed e he).1 (fixed e he).2
  have inFL_LR : ∀ e ∈ (fx ++ fv).flatMap leafRibbons, e ∈ FL := fun e he => by
    simp only [hFL,List.mem_cons,List.mem_append] at he ⊢; tauto
  have memL : ∀ e ∈ fx.flatMap leafRibbons, e ∈ (fx ++ fv).flatMap leafRibbons := fun e he => by
    rw [List.flatMap_append]; exact List.mem_append_left _ he
  have mem_r : ∀ e ∈ fv.flatMap leafRibbons, e ∈ (fx ++ fv).flatMap leafRibbons := fun e he => by
    rw [List.flatMap_append]; exact List.mem_append_right _ he
  have inFL_b : ∀ e ∈ Ob ++ (linkLegs rb Lb ++ chainYs Lb), e ∈ FL := fun e he => by
    simp only [hFL,List.mem_cons,List.mem_append] at he ⊢; tauto
  have inFL_x : ∀ e ∈ (linkLegs rx Lx).tail ++ chainYs Lx, e ∈ FL := fun e he => by
    simp only [hFL,List.mem_cons,List.mem_append] at he ⊢; tauto
  have rxFL : rx ∈ FL := inFL_b rx (List.mem_append_left _ rxOb)
  have inFL_xs : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∈ FL := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · rw [linkLegs_eq_cons_tail] at h
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact rxFL
      · exact inFL_x e (List.mem_append_left _ h)
    · exact inFL_x e (List.mem_append_right _ h)
  have axFL : ax ∈ FL := by simp [hFL]
  have hxFL : hx ∈ FL := by simp [hFL]
  have hbFL : hb ∈ FL := by simp [hFL]
  have ρbv : ρ bv = av := mergeRename_snd _ ndPairs (av,bv) (by simp [stemPairs])
  -- the leaves after the contraction
  have hostInsX : ∀ f ∈ fx, ρ f.hostIn = f.hostIn := by
    intro f hf
    rcases hostIn_of_hostPath fx hx av pathx f hf with h | h
    · rw [h]; exact fixE _ hxFL
    · exact fixE _ (inFL_LR _ (memL _ h))
  have ribFix : ∀ f ∈ fx ++ fv, ∀ x ∈ leafRibbons f, ρ x = x := fun f hf x hx =>
    fixE x (inFL_LR x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  have join : fx ++ fv' = (fx ++ fv).map fun f => { f with hostIn := ρ f.hostIn } := by
    rw [List.map_append,hfv']
    congr 1
    · conv_lhs => rw [← List.map_id fx]
      refine List.map_congr_left fun f hf => ?_
      rw [hostInsX f hf]; rfl
    · exact List.map_congr_left fun f hf => FringeLeaf.renameAll_eq_hostIn ρ f (ribFix f (List.mem_append_right _ hf))
  have LR : (fx ++ fv').flatMap leafRibbons = (fx ++ fv).flatMap leafRibbons := by rw [join,leafRibbons_hostIn]
  have LO : (fx ++ fv').flatMap leafOld = (fx ++ fv).flatMap leafOld := by rw [join,leafOld_hostIn]
  have PI : pathInternal (fx ++ fv') = pathInternal (fx ++ fv) := by rw [join,pathInternal_hostIn]
  have avFL : av ∈ FL := by
    by_cases hfx : fx = []
    · subst hfx; have : av = hx := pathx; rw [this]; exact hxFL
    · have perm := leafRibbons_perm fx hx hfx
      rw [pathFinish_of_hostPath fx hx av pathx] at perm
      exact inFL_LR _ (memL _ (perm.symm.subset List.mem_cons_self))
  have path' : HostPath hx (fx ++ fv') (ρ bx) := by
    refine hostPath_append fx fv' hx av _ pathx ?_
    have := hostPath_hostIn ρ fv bv bx pathv fun f hf => ribFix f (List.mem_append_right _ hf)
    rwa [ρbv] at this
  have wbx₁ : macroWord m₁ (ρ bx) = [(T.L.host,false)] := by
    by_cases hfv : fv = []
    · subst hfv
      have : bx = bv := pathv
      rw [this,ρbv,keepW av avFL]; exact wav
    · have perm := leafRibbons_perm fv bv hfv
      rw [pathFinish_of_hostPath fv bv bx pathv] at perm
      have bxFL : bx ∈ FL := inFL_LR _ (mem_r _ (perm.symm.subset List.mem_cons_self))
      rw [fixE bx bxFL,keepW bx bxFL]; exact wbx
  -- the nodes after the contraction
  have cornerFix : ∀ (lab a b c : ℕ), a ∈ FL → b ∈ FL → c ∈ FL →
      renameNode ρ (cornerNode lab a b c) = cornerNode lab a b c := fun lab a b c ha hb hc => by
    simp [renameNode,cornerNode,fixE a ha,fixE b hb,fixE c hc]
  have linkFix : ∀ (root : ℕ) (links : List StripLink), (∀ e ∈ linkLegs root links ++ chainYs links, e ∈ FL) →
      (linkNodes (T.strip s) root links).map (renameNode ρ) = linkNodes (T.strip s) root links := by
    intro root links h
    refine map_renameNode_eq_self ρ _ fun x hx => fixE x (h x ?_)
    have := (linkNodes_portList (T.strip s) root links).subset hx
    rcases List.mem_append.mp this with h' | h'
    · exact List.mem_append_left _ (List.dropLast_subset _ h')
    · rcases List.mem_append.mp h' with h' | h'
      · exact List.mem_append_left _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_of_mem _ h')
      · exact List.mem_append_right _ h'
  have stemFix : (copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb).map (renameNode ρ) =
      copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb := by
    refine map_renameNode_eq_self ρ _ fun x hx => fixE x (inFL_b x ?_)
    rw [portList_cons] at hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [copyNode,List.map_map,Function.comp_def,List.map_id'] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_right _ (List.mem_append_left _ (head_mem_linkLegs _ _))
      · exact List.mem_append_left _ hx
    · have := (linkNodes_portList (T.strip s) rb Lb).subset hx
      rcases List.mem_append.mp this with h | h
      · exact List.mem_append_right _ (List.mem_append_left _ (List.dropLast_subset _ h))
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_append_left _ (by
            rw [linkLegs_eq_cons_tail]; exact List.mem_cons_of_mem _ h))
        · exact List.mem_append_right _ (List.mem_append_right _ h)
  have leavesMap : ((fx ++ fv).flatMap (FringeLeaf.nodes T)).map (renameNode ρ) =
      (fx ++ fv').flatMap (FringeLeaf.nodes T) := by
    rw [List.map_flatMap,join,List.flatMap_map]
    refine List.flatMap_congr fun f hf => ?_
    rw [fringeNodes_renameAll,FringeLeaf.renameAll_eq_hostIn ρ f (ribFix f hf)]
  have lbEnd : linkEnd rb Lb ∈ FL := inFL_b _ (List.mem_append_right _ (List.mem_append_left _ (linkEnd_mem rb Lb)))
  have lxEnd : linkEnd rx Lx ∈ FL := inFL_xs _ (List.mem_append_left _ (linkEnd_mem rx Lx))
  have hn₁ : m₁.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx ::
        (fx ++ fv').flatMap (FringeLeaf.nodes T)) ++
      (linkNodes (T.strip s) rx Lx ++ ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++
        ([cornerNode (T.L.corner s) (linkEnd rb Lb) (ρ bx) hb] ++ X₀.map (renameNode ρ))))) := by
    have e₁ : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fv).flatMap (FringeLeaf.nodes T)).map
        (renameNode ρ) = cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fv').flatMap (FringeLeaf.nodes T) := by
      rw [List.map_cons,leavesMap,cornerFix _ _ _ _ lxEnd axFL hxFL]
    have e₄ : [cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb].map (renameNode ρ) =
        [cornerNode (T.L.corner s) (linkEnd rb Lb) (ρ bx) hb] := by
      simp [renameNode,cornerNode,fixE _ lbEnd,fixE hb hbFL]
    refine nodes₁.trans (List.Perm.of_eq ?_)
    rw [List.map_append,List.map_append,List.map_append,List.map_append,e₁,linkFix rx Lx inFL_xs,stemFix,e₄]
  have kw : ∀ e ∈ FL, ∀ W, macroWord m e = W → macroWord m₁ e = W := fun e he W h => by rw [keepW e he,h]
  have ribFL : ∀ f ∈ fx ++ fv, ∀ x ∈ leafRibbons f, x ∈ FL := fun f hf x hx =>
    inFL_LR x (List.mem_flatMap.mpr ⟨f,hf,hx⟩)
  have shapes' : ∀ f ∈ fx ++ fv', T.LeafShape (macroWord m₁) f := by
    intro f hf
    rw [join] at hf
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    have h := (shapes f₀ hf₀).congr T fun x hx => keepW x (ribFL f₀ hf₀ x hx)
    exact ⟨h.member,h.flags,h.chain,h.oldInput⟩
  have hostsOld' : ∀ f ∈ fx ++ fv', macroWord m₁ f.hostOut = [(T.L.host,false)] := by
    intro f hf
    rw [join] at hf
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    exact kw _ (ribFL f₀ hf₀ _ (by simp [leafRibbons])) _ (hostsOld f₀ hf₀)
  have inputs' : ∀ f ∈ fx ++ fv', PathChain T.letterPath 1 (macroWord m₁ f.input) := by
    intro f hf
    rw [join] at hf
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    show PathChain T.letterPath 1 (macroWord m₁ f₀.input)
    rw [keepW _ (ribFL f₀ hf₀ _ (by simp [leafRibbons]))]
    exact inputsBased f₀ hf₀
  have cwT : ∀ (root : ℕ) (links : List StripLink) (t : Bool),
      (∀ e ∈ linkLegs root links ++ chainYs links, e ∈ FL) →
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) root links →
      ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand t) root links := by
    intro root links t hF cw
    refine ⟨fun e he => by rw [keepW e (hF e (List.mem_append_left _ he))]; exact cw.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [keepW _ (hF _ (List.mem_append_right _ y₁)),keepW _ (hF _ (List.mem_append_right _ y₂))]
    exact cw.2 l hl
  have C := T.petalConnect_typed R Pone m₁ wf₁ s rx Lx ax hx (fx ++ fv') (ρ bx) rb Ob Lb hb σ g B B' tb Bc Bc' e₀
    (X₀.map (renameNode ρ)) hn₁ rxOb path' (by rw [LR]; exact ndPath) shapes' hostsOld' inputs'
    (kw ax axFL _ wax) (kw hx hxFL _ whx) wbx₁ (kw hb hbFL _ whb)
    (cwT rx Lx s inFL_xs cwx)
    (cwT rb Lb s (fun e he => inFL_b e (List.mem_append_right _ he)) cwb)
    (fun o ho => kw o (inFL_b o (List.mem_append_left _ ho)) _ (wOb o ho)) ndb ndx
    (by rw [LR]; exact phys) (by rw [PI]; exact ysPhys) (by rw [LO]; exact fresh)
    (fun x hx hN => by
      rw [LO] at hx
      exact freshOut x hx ((Macro.mem_names_mergeRegion m _ _ _ x).mp hN).1)
    tbO tbOut empty helen mates
  -- the contraction of the stem of the leaf is a typed step
  have subV : (T.stemRegion (!s) rv av bv Lv).Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  set L := linkLegs rv Lv with hL
  have dropEnd := linkLegs_dropLast_end rv Lv
  have consTail := linkLegs_eq_cons_tail rv Lv
  have portsV : (portList (T.stemRegion (!s) rv av bv Lv)).Perm
      (L ++ (L ++ ((stemPairs av bv Lv).map Prod.fst ++ (stemPairs av bv Lv).map Prod.snd))) := by
    rw [List.perm_iff_count]
    intro x
    have chain := List.perm_iff_count.mp (linkNodes_portList (T.strip (!s)) rv Lv) x
    have c₁ := congrArg (List.count x) dropEnd
    have c₂ := congrArg (List.count x) consTail
    have c₃ := count_flatMap_pair Lv x
    simp only [stemRegion,portList_cons,portList_append,copyNode,cornerNode,stemPairs,List.map_cons,List.map_map,
      List.map_nil,Function.comp_def,List.count_append,List.count_cons,List.count_nil] at chain c₁ c₂ c₃ ⊢
    simp only [portList,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
      List.count_cons,List.count_nil] at chain ⊢
    rw [← hL] at c₁ c₂ chain
    omega
  have ndAll : (L ++ ((stemPairs av bv Lv).map Prod.fst ++ (stemPairs av bv Lv).map Prod.snd)).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp ndv
    rw [List.perm_iff_count]
    intro x
    have c₃ := count_flatMap_pair Lv x
    simp only [stemPairs,chainYs,List.map_cons,List.map_map,Function.comp_def,List.count_append,List.count_cons,
      List.count_nil] at c₃ ⊢
    omega
  have two : ∀ e ∈ L, (portList (T.stemRegion (!s) rv av bv Lv)).count e = 2 := by
    intro e he
    rw [List.perm_iff_count.mp portsV e,List.count_append,List.count_append,
      List.count_eq_one_of_mem (List.nodup_append.mp ndAll).1 he,
      List.count_eq_zero_of_not_mem fun h => (List.nodup_append.mp ndAll).2.2 e he e h rfl]
  have hostIn' : macroWord m bv = macroWord m av := by rw [wbv,wav]
  have Mv : TypedStep T R m m₁ := typedStep_mergeRegion T R m wf _ L _ subV two
    (fun p hp => by
      simp only [stemPairs,List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hostIn'
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
        exact (cwv.2 l hl).1)
    (fun p hp => by
      have hfst : p.1 ∈ (stemPairs av bv Lv).map Prod.fst := List.mem_map_of_mem hp
      refine ⟨fun h => (List.nodup_append.mp ndAll).2.2 p.1 h p.1 (List.mem_append_left _ hfst) rfl,fun h => ?_⟩
      exact (List.nodup_append.mp (List.nodup_append.mp ndAll).2.1).2.2 p.1 hfst p.1 h rfl)
    (List.nodup_append.mp ndAll).2.1
  exact Mv.trans T C


end ReplayTable

end SymPlGH.Record.Direct
