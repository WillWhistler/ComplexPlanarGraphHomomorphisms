module

public import SymPlGH.Even.Direct.ChainStep
public import SymPlGH.Even.Direct.WellFormedStep

/-!
# Clearing a stem through its root tree

See Section 14. The chain of strips on the stem of a corner from the leg `root` of a COPY node
is first made one bundled strip (`macroDenote_chainBundle`), which is then moved through the COPY node
onto its other legs (`macroDenote_moveStrip`): the corner leg becomes a leg of the COPY node, and every
other leg gets one strip on the concatenated word.

* `ReplayTable.wellFormed_chainBundle`: the bundled drawing is well formed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The chain names are a permutation of the three projections of the chain. -/
theorem chainNames_perm (ts : List (ℕ × ℕ × ℕ)) :
    (chainNames ts).Perm (ts.map (·.1) ++ (ts.map (·.2.1) ++ ts.map (·.2.2))) := by
  rw [List.perm_iff_count]
  intro x
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      obtain ⟨o,f,w⟩ := t
      simp only [chainNames,List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil] at ih ⊢
      omega

/-- The outputs of a nonempty chain are its middles followed by its output. -/
theorem chainOuts_eq : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), ts ≠ [] →
    ts.map (·.2.2) = chainMiddles ts ++ [chainOut yIn ts]
  | _, [], h => absurd rfl h
  | _, [(o,f,w)], _ => rfl
  | _, (o,f,w) :: t :: rest, _ => by
      have := chainOuts_eq w (t :: rest) (List.cons_ne_nil _ _)
      simp only [List.map_cons,chainMiddles,chainOut] at this ⊢
      rw [this]
      rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Up to permutation, the port list of the bundle, strip and unbundle nodes is `ℓ`, `g`, the
    bundle names `B` and `B'` twice each, the names of `ξ`, and the names of the reversed `ξ`
    renamed by `σ`. -/
theorem portList_bundle (label e₀ w B B' ℓ g : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    (portList [bundleNode e₀ w B' ξ,stripNode label ℓ B B' g,unbundleNode e₀ w B σ ξ]).Perm
      (ℓ :: g :: B :: B :: B' :: B' :: (ξ.map Prod.fst ++ ξ.reverse.map (fun p => σ p.1))) := by
  rw [List.perm_iff_count]
  intro x
  simp only [portList,bundleNode,unbundleNode,stripNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,List.count_append,List.count_cons,
    List.count_nil,List.map_reverse,List.count_reverse]
  have e : List.map (fun x : ℕ × Bool => x.1) ξ = List.map Prod.fst ξ := rfl
  rw [e]
  omega

/-- **The bundled chain keeps the drawing well formed.** -/
theorem wellFormed_chainBundle (m : Macro) (wf : m.WellFormed) (s : Bool) (prev B B' e₀ w : ℕ)
    (links : List StripLink) (ne : links ≠ [])
    (sub : (linkNodes (T.strip s) prev links).Subperm m.2.2)
    (nd : (linkLegs prev links ++ chainYs links).Nodup)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (hw : w < m.1.length) (he : e₀ < m.1.length) :
    (m.replaceRegion (linkNodes (T.strip s) prev links)
      [bundleNode e₀ w B' (chainCross links),stripNode (T.strip s) prev B B' (linkEnd prev links),
        unbundleNode e₀ w B (chainPartner links) (chainCross links)]
      (linkLegs prev links).tail.dropLast [(B,w),(B',w)]).WellFormed := by
  set L := linkLegs prev links with hL
  set I := L.tail.dropLast with hI
  obtain ⟨ndL,ndY,-⟩ := List.nodup_append.mp nd
  have disLY := nodup_append_disj nd
  have permY := chainYs_outer_inner links
  have ndOI : ((links.map linkOuter) ++ (links.map linkInner)).Nodup := permY.nodup_iff.mp ndY
  have Ltail : L = prev :: L.tail := linkLegs_eq_cons_tail prev links
  have tailNe : L.tail ≠ [] := by rw [hL,linkLegs_tail_map]; simpa using ne
  have dropEq : L.dropLast = prev :: I := by
    conv_lhs => rw [Ltail]
    exact List.dropLast_cons_of_ne_nil tailNe
  have tailEq : L.tail = I ++ [linkEnd prev links] := by
    have e := linkEnd_getLastD prev links
    rw [← hL,Ltail,List.getLastD_cons] at e
    obtain ⟨g₀,gs₀,eq⟩ := List.exists_cons_of_ne_nil tailNe
    rw [hI,e,eq]
    exact cons_eq_dropLast_getLastD g₀ gs₀ prev
  have σmap : (chainCross links).reverse.map (fun p => chainPartner links p.1) = (links.map linkInner).reverse := by
    rw [List.map_reverse]
    congr 1
    simp only [chainCross,List.map_map,Function.comp_def]
    exact List.map_congr_left fun l hl => chainPartner_outer links (List.nodup_append.mp ndOI).1 l hl
  have ξfst : (chainCross links).map Prod.fst = links.map linkOuter := by simp [chainCross,Function.comp_def]
  have full : (prev :: (I ++ [linkEnd prev links]) ++ chainYs links).Nodup := by
    have : (L ++ chainYs links).Nodup := nd
    rwa [Ltail,tailEq] at this
  set Bd := prev :: linkEnd prev links :: chainYs links with hBd
  refine Macro.wellFormed_replaceRegion_ports m wf _ _ I [(B,w),(B',w)] sub Bd ?_ ?_ ?_ (by simp [BB']) ?_ ?_
    (fun e h hN => by
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact absurd hN BNew
      · exact absurd hN B'New)
    (fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> exact hw)
    (fun v hv recipe hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · cases hr; exact ⟨⟨he,he⟩,hw⟩
      · simp [stripNode] at hr
      · cases hr; exact ⟨⟨he,he⟩,hw⟩)
  · refine (linkNodes_portList (T.strip s) prev links).trans ?_
    rw [dropEq,tailEq,List.perm_iff_count]
    intro x
    simp only [hBd,chainYs,List.count_append,List.count_cons,List.count_nil]
    omega
  · refine (portList_bundle (T.strip s) e₀ w B B' prev (linkEnd prev links) (chainPartner links) (chainCross links)).trans ?_
    rw [ξfst,σmap,List.perm_iff_count]
    intro x
    have py := List.perm_iff_count.mp permY x
    simp only [hBd,chainYs,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,
      List.count_reverse] at py ⊢
    omega
  · exact (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp full).1).2).1
  · intro x hx hb
    simp only [hBd,List.mem_cons] at hb
    have nd₁ := List.nodup_append.mp full
    have nd₂ := List.nodup_cons.mp nd₁.1
    rcases hb with rfl | rfl | hy
    · exact nd₂.1 (List.mem_append_left _ hx)
    · exact (List.nodup_append.mp nd₂.2).2.2 _ hx _ (List.mem_singleton_self _) rfl
    · exact nd₁.2.2 _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) _ hy rfl
  · intro x hx hb
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
    have inR : ∀ y ∈ Bd, y ∈ m.2.1.map Prod.fst := by
      intro y hy
      have mem : y ∈ portList (linkNodes (T.strip s) prev links) := by
        refine (linkNodes_portList (T.strip s) prev links).symm.subset ?_
        rw [dropEq,tailEq]
        simp only [hBd,List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        · exact List.mem_append_right _ (List.mem_append_right _ hy)
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp mem
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      exact wf.ports v (sub.subset hv) p hp'
    rcases hx with rfl | rfl
    · exact BNew (inR x hb)
    · exact B'New (inR x hb)

/-- A member of `X` and a member of `Y` form a sublist of `X ++ Y` up to permutation. -/
theorem subperm_pair_of_mem {α : Type} [DecidableEq α] {a b : α} {X Y : List α} (ha : a ∈ X) (hb : b ∈ Y) :
    [a,b].Subperm (X ++ Y) :=
  ((List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)).subperm

/-- **A stem is cleared through its root tree** (Section 14): its chain of strips becomes one
bundled strip, which is moved through the COPY node onto its other legs. -/
theorem macroDenote_clearStem (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (ne : links ≠ [])
    (sub : (copyNode T.L (root :: others) :: linkNodes (T.strip s) root links).Subperm m.2.2)
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ others, macroWord m o = [(T.L.strand s,false)])
    (B B' e₀ w : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (hw : m.1.word w = crossWord (macroWord m) (chainCross links)) (hwlen : w < m.1.length)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord m l.1)) (oldV : ∀ x ∈ m.1.word w, x.1 ∈ T.oldLetters)
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    macroDenote T.alphabet m = macroDenote T.alphabet
      ((m.replaceRegion (linkNodes (T.strip s) root links)
        [bundleNode e₀ w B' (chainCross links),stripNode (T.strip s) root B B' (linkEnd root links),
          unbundleNode e₀ w B (chainPartner links) (chainCross links)]
        (linkLegs root links).tail.dropLast [(B,w),(B',w)]).replaceRegion
        [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) (linkEnd root links)]
        (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root]
        (moveStripFresh (m.replaceRegion (linkNodes (T.strip s) root links)
          [bundleNode e₀ w B' (chainCross links),stripNode (T.strip s) root B B' (linkEnd root links),
            unbundleNode e₀ w B (chainPartner links) (chainCross links)]
          (linkLegs root links).tail.dropLast [(B,w),(B',w)]) root B ts)) := by
  set R := linkNodes (T.strip s) root links with hR
  set m₁ := m.replaceRegion R [bundleNode e₀ w B' (chainCross links),stripNode (T.strip s) root B B' (linkEnd root links),
    unbundleNode e₀ w B (chainPartner links) (chainCross links)] (linkLegs root links).tail.dropLast [(B,w),(B',w)] with hm₁
  have subR : R.Subperm m.2.2 := (List.sublist_cons_self _ _).subperm.trans sub
  obtain ⟨ndO,ndC,-⟩ := List.nodup_append.mp nd
  have disOC := nodup_append_disj nd
  have step₁ := T.macroDenote_chainBundle m wf s root B B' e₀ w links ne subR ndC cw BNew B'New BB' hw empty mates
  have wf₁ : m₁.WellFormed := T.wellFormed_chainBundle m wf s root B B' e₀ w links ne subR ndC BNew B'New BB' hwlen helen
  rw [step₁]
  set L := linkLegs root links with hL
  set I := L.tail.dropLast with hI
  set ℓ := linkEnd root links with hℓ
  obtain ⟨ndL,ndY,-⟩ := List.nodup_append.mp ndC
  have disLY := nodup_append_disj ndC
  have Ltail : L = root :: L.tail := linkLegs_eq_cons_tail root links
  have tailNe : L.tail ≠ [] := by rw [hL,linkLegs_tail_map]; simpa using ne
  have tailEq : L.tail = I ++ [ℓ] := by
    have e := linkEnd_getLastD root links
    rw [← hL,Ltail,List.getLastD_cons] at e
    obtain ⟨g₀,gs₀,eq⟩ := List.exists_cons_of_ne_nil tailNe
    rw [hI,hℓ,e,eq]
    exact cons_eq_dropLast_getLastD g₀ gs₀ root
  have Lfull : L = root :: (I ++ [ℓ]) := by rw [Ltail,tailEq]
  have ndL' := ndL
  rw [Lfull] at ndL'
  have rootI : root ∉ I := fun h => (List.nodup_cons.mp ndL').1 (List.mem_append_left _ h)
  have ℓI : ℓ ∉ I := fun h => (List.nodup_append.mp (List.nodup_cons.mp ndL').2).2.2 _ h _ (List.mem_singleton_self _) rfl
  have rootℓ : root ≠ ℓ := fun h => (List.nodup_cons.mp ndL').1 (by rw [h]; simp)
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have copyMem : copyNode T.L (root :: others) ∈ m.2.2 := sub.subset List.mem_cons_self
  have copyPorts : ∀ x ∈ root :: others, x ∈ m.2.1.map Prod.fst := fun x hx =>
    inM _ copyMem (x,false) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have dropEq : L.dropLast = root :: I := by
    rw [Lfull,List.dropLast_cons_of_ne_nil (by simp),List.dropLast_concat]
  have chainPorts : ∀ x ∈ L, x ∈ m.2.1.map Prod.fst := fun x hx => by
    have mem : x ∈ portList R := by
      refine (linkNodes_portList (T.strip s) root links).symm.subset ?_
      have hx' : x ∈ L := hx
      rw [Lfull] at hx'
      rcases List.mem_cons.mp hx' with h | h
      · exact List.mem_append_left _ (by rw [← hL,dropEq,h]; exact List.mem_cons_self)
      · exact List.mem_append_right _ (List.mem_append_left _ (by rw [← hL,tailEq]; exact h))
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (subR.subset hv) p hp'
  have rootN := chainPorts root (by rw [Lfull]; exact List.mem_cons_self)
  have ℓN := chainPorts ℓ (by rw [Lfull]; simp)
  have names₁ : m₁.2.1.map Prod.fst = (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) ++ [B,B'] := by
    simp [hm₁,Macro.replaceRegion,List.filter_map,Function.comp_def]
  have keep : ∀ x ∈ m.2.1.map Prod.fst, x ∉ I → macroWord m₁ x = macroWord m x := fun x hx xI =>
    macroWord_replaceRegion m R _ I [(B,w),(B',w)] x xI (by
      intro h
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact BNew hx
      · exact B'New hx)
  have WB : macroWord m₁ B = m.1.word w :=
    macroWord_replaceRegion_fresh m R _ I _ (by simp [BB']) B w (by simp) fun h => absurd h BNew
  have WB' : macroWord m₁ B' = m.1.word w :=
    macroWord_replaceRegion_fresh m R _ I _ (by simp [BB']) B' w (by simp) fun h => absurd h B'New
  have othersI : ∀ o ∈ others, o ∉ I := fun o ho h => disOC ho (List.mem_append_left _ (by
    rw [Lfull]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h))) rfl
  have othersN : ∀ o ∈ others, o ∈ m.2.1.map Prod.fst := fun o ho => copyPorts o (List.mem_cons_of_mem _ ho)
  have copyIn₁ : copyNode T.L (root :: ts.map (·.1)) ∈ eraseAll m.2.2 R := by
    rw [tsOthers]; exact mem_eraseAll_of_subperm m.2.2 R _ sub
  have sub₁ : [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ].Subperm m₁.2.2 := by
    rw [tsOut]
    exact subperm_pair_of_mem copyIn₁ (List.mem_cons_of_mem _ List.mem_cons_self)
  have outs := chainOuts_eq B ts tsne
  rw [tsOut] at outs
  have namesPerm : (root :: ℓ :: B :: chainNames ts).Perm
      (root :: ℓ :: B :: (others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B']))) := by
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
    refine (chainNames_perm ts).trans ?_
    rw [tsOthers,outs,List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  have distinct : (root :: ℓ :: B :: chainNames ts).Nodup := by
    refine namesPerm.nodup_iff.mpr ?_
    have freshN : ∀ x ∈ (ts.map (·.2.1) ++ chainMiddles ts), x ∉ m.2.1.map Prod.fst := fun x hx => (tsFresh x hx).1
    have avoid : ∀ y ∈ m.2.1.map Prod.fst, y ∉ (ts.map (·.2.1) ++ chainMiddles ts) ++ [B'] := by
      intro y hy h
      rcases List.mem_append.mp h with h | h
      · exact freshN _ h hy
      · rw [List.mem_singleton] at h
        exact B'New (h ▸ hy)
    have rootOthers : root ∉ others := fun h => disOC h (List.mem_append_left _ (by rw [Lfull]; exact List.mem_cons_self)) rfl
    have ℓOthers : ℓ ∉ others := fun h => disOC h (List.mem_append_left _ (by rw [Lfull]; simp)) rfl
    have tailNd : (others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B'])).Nodup := by
      refine List.nodup_append.mpr ⟨ndO,List.nodup_append.mpr ⟨ndts,List.nodup_singleton _,?_⟩,?_⟩
      · intro x hx y hy e
        rw [List.mem_singleton] at hy
        subst e; subst hy
        exact (tsFresh _ hx).2.2 rfl
      · intro x hx y hy e
        subst e
        exact avoid x (othersN _ hx) hy
    have notTail : ∀ y ∈ m.2.1.map Prod.fst, y ∉ others → y ∉ others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B']) :=
      fun y hy ho h => by
        rcases List.mem_append.mp h with h | h
        · exact ho h
        · exact avoid y hy h
    have BTail : B ∉ others ++ ((ts.map (·.2.1) ++ chainMiddles ts) ++ [B']) := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact BNew (othersN _ h)
      · rcases List.mem_append.mp h with h | h
        · exact (tsFresh _ h).2.1 rfl
        · rw [List.mem_singleton] at h
          exact BB' h
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨BTail,tailNd⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact rootℓ h
      rcases List.mem_cons.mp h with h | h
      · exact BNew (h ▸ rootN)
      exact notTail root rootN rootOthers h
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact BNew (h ▸ ℓN)
      exact notTail ℓ ℓN ℓOthers h
  have rootWord : macroWord m root = [(T.L.strand s,false)] := cw.1 root (by rw [← hL,Lfull]; exact List.mem_cons_self)
  have ℓWord : macroWord m ℓ = [(T.L.strand s,false)] := cw.1 ℓ (by rw [← hL,Lfull]; simp)
  exact T.macroDenote_moveStrip m₁ wf₁ s (m.1.word w) oldV root ℓ B ts tsne sub₁ distinct
    (fun x hx h₁ => by
      rw [names₁] at h₁
      rcases List.mem_append.mp h₁ with h | h
      · exact (tsFresh x hx).1 (List.mem_filter.mp h).1
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact (tsFresh _ hx).2.1 rfl
        · exact (tsFresh _ hx).2.2 rfl) ndts
    (by rw [tsOut,names₁]; simp)
    (by rw [keep root rootN rootI]; exact rootWord) (by rw [keep ℓ ℓN ℓI]; exact ℓWord) WB (by rw [tsOut]; exact WB')
    (fun t ht => by
      have ho : t.1 ∈ others := tsOthers ▸ List.mem_map_of_mem ht
      rw [keep _ (othersN _ ho) (othersI _ ho)]
      exact wOthers _ ho)

end ReplayTable

end SymPlGH.Record.Direct
