module

public import SymPlGH.Even.Direct.Connect
public import SymPlGH.Even.Direct.MergeWell

/-!
# The degree-two move on the drawing

See Section 14. The degree-two vertex `z` (shore `!s`) sits between the
corners of its neighbours `x` and `x'` (shore `s`) in the black face `F`: the corner of `x` writes the host
ribbon `hx`, the fringe leaves `fx` run from `hx` to `az`, the corner of `z` reads `az` and writes `bz`,
the fringe leaves `fz` run from `bz` to `bx`, and the corner of `x'` reads `bx`. The stem of `z` contracts
to deltas (its COPY node has one leg, `mergeStem_spec`), which joins `fx` and `fz` into the interval `Fz`
of Lemma 14.8; then the connection between `x` and `x'` is passed, cleared and fused (`connect_spec`).

* `renameNode_eq_self`, `FringeLeaf.renameAll_eq_hostIn`, `Macro.macroWord_mergeRegion`.
* `ReplayTable.degreeTwoWrite`, `ReplayTable.degreeTwo_spec`.
* `ReplayTable.DegreeTwoHyps`, `ReplayTable.degreeTwo_connectHyps`: the hypotheses of the move, and those of the
  connection after the contraction.
* `ReplayTable.DegreeTwoLeafHyps`, `ReplayTable.DegreeTwoLeafHyps.mid`, `ReplayTable.degreeTwoLeaf_spec`: the move when
  a neighbour has degree two, its hypotheses, and the drawing after the contraction of the stem of `z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- A renaming fixing the ports of a node fixes the node. -/
theorem renameNode_eq_self (ρ : ℕ → ℕ) (v : MacroVertex) (h : ∀ p ∈ v.2, ρ p.1 = p.1) : renameNode ρ v = v := by
  unfold renameNode
  obtain ⟨l,ps⟩ := v
  simp only [Prod.mk.injEq,true_and]
  conv_rhs => rw [← List.map_id ps]
  exact List.map_congr_left fun p hp => by rw [h p hp]; rfl

/-- A renaming fixing all ports of a list of nodes fixes the list. -/
theorem map_renameNode_eq_self (ρ : ℕ → ℕ) (L : List MacroVertex) (h : ∀ x ∈ portList L, ρ x = x) :
    L.map (renameNode ρ) = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun v hv => renameNode_eq_self ρ v fun p hp =>
    h p.1 (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩)

/-- A leaf whose ribbons other than its incoming host ribbon are fixed by `ρ` is only moved to a new start. -/
theorem FringeLeaf.renameAll_eq_hostIn (ρ : ℕ → ℕ) (f : FringeLeaf) (h : ∀ x ∈ leafRibbons f, ρ x = x) :
    f.renameAll ρ = { f with hostIn := ρ f.hostIn } := by
  have hOut : ρ f.hostOut = f.hostOut := h _ (by simp [leafRibbons])
  have hIn : ρ f.input = f.input := h _ (by simp [leafRibbons])
  have hLeg : ρ f.leg = f.leg := h _ (by simp [leafRibbons,head_mem_linkLegs])
  have hLinks : f.links.map (fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2)) = f.links := by
    conv_rhs => rw [← List.map_id f.links]
    refine List.map_congr_left fun l hl => ?_
    have y₁ : ρ l.1 = l.1 := h _ (by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩)))
    have y₂ : ρ l.2.1 = l.2.1 := h _ (by
      simp only [leafRibbons,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact Or.inr (Or.inr (Or.inr ⟨l,hl,by simp⟩)))
    have nx : ρ l.2.2.1 = l.2.2.1 := h _ (by
      simp only [leafRibbons,List.mem_cons,List.mem_append]
      refine Or.inr (Or.inr (Or.inl ?_))
      rw [linkLegs_eq_cons_tail,linkLegs_tail_map]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hl))
    rw [y₁,y₂,nx]
    rfl
  cases f
  simp only [FringeLeaf.renameAll] at hOut hIn hLeg hLinks ⊢
  rw [hOut,hIn,hLeg,hLinks]

/-- Merging a region keeps the ribbon words. -/
theorem Macro.macroWord_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) (e : ℕ)
    (eI : e ∉ I) (eS : e ∉ pairs.map Prod.snd) : macroWord (m.mergeRegion R I pairs) e = macroWord m e := by
  unfold macroWord Macro.mergeRegion
  simp only
  rw [lookup_filter_of_keep _ _ e fun v => by simp [eI,eS]]

/-- The names after merging a region are the old names outside the interior and the merged names. -/
theorem Macro.mem_names_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) (e : ℕ) :
    e ∈ (m.mergeRegion R I pairs).2.1.map Prod.fst ↔
      e ∈ m.2.1.map Prod.fst ∧ e ∉ I ∧ e ∉ pairs.map Prod.snd := by
  simp only [Macro.mergeRegion,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨hr,h1,h2⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,h1,h2⟩
  · rintro ⟨⟨r,hr,rfl⟩,h1,h2⟩
    exact ⟨r,⟨hr,h1,h2⟩,rfl⟩

/-- Host paths compose. -/
theorem hostPath_append : ∀ (fs gs : List FringeLeaf) (a b c : ℕ), HostPath a fs b → HostPath b gs c →
    HostPath a (fs ++ gs) c
  | [], _, a, b, c, h₁, h₂ => by simp only [HostPath] at h₁; subst h₁; exact h₂
  | f :: fs, gs, a, b, c, h₁, h₂ => ⟨h₁.1,hostPath_append fs gs f.hostOut b c h₁.2 h₂⟩

/-- A renaming fixing the leaf ribbons maps a host path to a host path between the renamed ends. -/
theorem hostPath_hostIn (ρ : ℕ → ℕ) : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b →
    (∀ f ∈ fs, ∀ x ∈ leafRibbons f, ρ x = x) →
    HostPath (ρ a) (fs.map (FringeLeaf.renameAll ρ)) (ρ b)
  | [], a, b, h, _ => by simp only [HostPath,List.map_nil] at h ⊢; rw [h]
  | f :: fs, a, b, ⟨hin,path⟩, fix => by
      simp only [List.map_cons,HostPath]
      rw [FringeLeaf.renameAll_eq_hostIn ρ f (fix f List.mem_cons_self)]
      refine ⟨by rw [hin],?_⟩
      have := hostPath_hostIn ρ fs f.hostOut b path fun g hg => fix g (List.mem_cons_of_mem _ hg)
      rwa [fix f List.mem_cons_self f.hostOut (by simp [leafRibbons])] at this

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The host input of a leaf of a host path is its start or a ribbon of the path. -/
theorem hostIn_of_hostPath : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b →
    ∀ f ∈ fs, f.hostIn = a ∨ f.hostIn ∈ fs.flatMap leafRibbons
  | [], _, _, _, f, hf => absurd hf List.not_mem_nil
  | g :: gs, a, b, ⟨hin,path⟩, f, hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inl hin
      · rcases hostIn_of_hostPath gs g.hostOut b path f hf with h | h
        · exact Or.inr (List.mem_append_left _ (by simp [leafRibbons,h]))
        · exact Or.inr (List.mem_append_right _ h)

/-- Changing the host inputs does not change the internal ribbons. -/
theorem pathInternal_hostIn (k : FringeLeaf → ℕ) : ∀ fs : List FringeLeaf,
    pathInternal (fs.map fun f => { f with hostIn := k f }) = pathInternal fs
  | [] => rfl
  | [f] => rfl
  | f :: g :: rest => by
      have := pathInternal_hostIn k (g :: rest)
      simp only [List.map_cons] at this ⊢
      simp only [pathInternal,this]

/-- Changing the host inputs does not change the leaf ribbons. -/
theorem leafRibbons_hostIn (k : FringeLeaf → ℕ) (fs : List FringeLeaf) :
    (fs.map fun f => { f with hostIn := k f }).flatMap leafRibbons = fs.flatMap leafRibbons := by
  simp [List.flatMap_map,leafRibbons]; rfl

/-- Changing the host inputs does not change the old ribbons. -/
theorem leafOld_hostIn (k : FringeLeaf → ℕ) (fs : List FringeLeaf) :
    (fs.map fun f => { f with hostIn := k f }).flatMap leafOld = fs.flatMap leafOld := by
  simp [List.flatMap_map,leafOld]; rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of the degree-two move** (Section 14), when both neighbours keep other edges: the stem of
`z` contracts, then the connection of `x` and `x'` over the joined interval is passed, cleared and fused. -/
def degreeTwoWrite (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) : Macro :=
  T.connectWrite (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) s rx Ox Lx ax hx
    (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))) (mergeRename (stemPairs az bz Lz) bx)
    rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀

/-- **The hypotheses of the degree-two move** (Lemma 14.8, those of `degreeTwo_spec_full`), when both neighbours keep
other edges: the stem region of `z`, the corner of `x` with the leaves of the joined interval, the COPY nodes and
strips of the stems of `x` and `x'` and the corner of `x'` among the nodes, the ribbons of the stem of `z` distinct, the
words of its chain and of its host ribbons, the two host paths with distinct ribbons, the shapes, outgoing host words
and based inputs of the leaves, the words of the host ribbons, the chains and the other legs, the legs and `Y` ribbons
distinct and apart, the ribbons of the region outside the stem of `z` kept by its contraction, the fresh names and the
empty word. -/
structure DegreeTwoHyps (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex) : Prop where
  wf : m.WellFormed
  hn : m.2.2.Perm (T.stemRegion (!s) rz az bz Lz ++
    ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fz).flatMap (FringeLeaf.nodes T)) ++
    ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
      ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X₀)))))
  ndz : (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)).Nodup
  cwz : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rz Lz
  waz : macroWord m az = [(T.L.host,false)]
  wbz : macroWord m bz = [(T.L.host,false)]
  pathx : HostPath hx fx az
  pathz : HostPath bz fz bx
  ndPath : (hx :: (fx ++ fz).flatMap leafRibbons).Nodup
  shapes : ∀ f ∈ fx ++ fz, T.LeafShape (macroWord m) f
  hostsOld : ∀ f ∈ fx ++ fz, macroWord m f.hostOut = [(T.L.host,false)]
  inputsBased : ∀ f ∈ fx ++ fz, PathChain T.letterPath 1 (macroWord m f.input)
  wax : macroWord m ax = [(T.L.host,false)]
  whx : macroWord m hx = [(T.L.host,false)]
  wbx : macroWord m bx = [(T.L.host,false)]
  whx' : macroWord m hx' = [(T.L.host,false)]
  cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx
  cwx' : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx' Lx'
  wOx : ∀ o ∈ Ox, macroWord m o = [(T.L.strand s,false)]
  wOx' : ∀ o ∈ Ox', macroWord m o = [(T.L.strand s,false)]
  ndx : (Ox ++ (linkLegs rx Lx ++ chainYs Lx)).Nodup
  ndx' : (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')).Nodup
  phys : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ (ax :: hx :: (fx ++ fz).flatMap leafRibbons ++
      [hx'])).Nodup
  ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lx',
    y ∉ Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ hx :: pathInternal (fx ++ fz)
  fixed : ∀ e ∈ ax :: hx :: (fx ++ fz).flatMap leafRibbons ++ (Ox ++ (linkLegs rx Lx ++ chainYs Lx)) ++
      (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')) ++ [hx'],
    e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd
  fresh : (((fx ++ fz).flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
    (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup
  freshOut : ∀ x ∈ ((fx ++ fz).flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx)
      ++
    (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))), x ∉ m.2.1.map Prod.fst
  txne : tx ≠ []
  txO : tx.map (·.1) = Ox
  txOut : chainOut Bx tx = Bx'
  txne' : tx' ≠ []
  txO' : tx'.map (·.1) = Ox'
  txOut' : chainOut By tx' = By'
  empty : m.1.word e₀ = []
  helen : e₀ < m.1.length

/-- **The contraction of the stem of `z` prepares the connection** (Section 14): after the contraction the hypotheses of
the connection hold, over the joined interval (the leaves of `z` renamed by the contraction) up to the renamed host
ribbon of `x'`; the contraction keeps the value. -/
theorem degreeTwo_connectHyps (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (H : T.DegreeTwoHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) ∧
      T.ConnectHyps (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) s rx Ox Lx
        ax hx (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz))))
        (mergeRename (stemPairs az bz Lz) bx) rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀
        (X₀.map (renameNode (mergeRename (stemPairs az bz Lz)))) := by
  obtain ⟨wf,hn,ndz,cwz,waz,wbz,pathx,pathz,ndPath,shapes,hostsOld,inputsBased,wax,whx,wbx,whx',cwx,cwx',wOx,wOx',
    ndx,ndx',phys,ysPhys,fixed,fresh,freshOut,txne,txO,txOut,txne',txO',txOut',empty,helen⟩ := H
  set ρ := mergeRename (stemPairs az bz Lz) with hρ
  set m₁ := m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz) with hm₁
  set fz' := fz.map (FringeLeaf.renameAll ρ) with hfz'
  have S := T.mergeStem_spec m wf (!s) rz az bz Lz _ hn ndz cwz waz wbz
  obtain ⟨v₁,wf₁,nodes₁⟩ := S
  set FL := ax :: hx :: (fx ++ fz).flatMap leafRibbons ++ (Ox ++ (linkLegs rx Lx ++ chainYs Lx)) ++
    (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')) ++ [hx'] with hFL
  have ndPairs : ((stemPairs az bz Lz).map Prod.fst ++ (stemPairs az bz Lz).map Prod.snd).Nodup := by
    have sub : (az :: bz :: chainYs Lz).Sublist (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)) :=
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right _ _))
    refine (List.Perm.nodup_iff ?_).mp (ndz.sublist sub)
    rw [List.perm_iff_count]; intro x
    have c₃ := count_flatMap_pair Lz x
    simp only [stemPairs,chainYs,List.map_cons,List.map_map,Function.comp_def,List.count_append,List.count_cons,
      List.count_nil] at c₃ ⊢
    omega
  have fixE : ∀ e ∈ FL, ρ e = e := fun e he => mergeRename_off_snd _ e (fixed e he).2
  have keepW : ∀ e ∈ FL, macroWord m₁ e = macroWord m e := fun e he =>
    Macro.macroWord_mergeRegion m _ _ _ e (fixed e he).1 (fixed e he).2
  have inFL_LR : ∀ e ∈ (fx ++ fz).flatMap leafRibbons, e ∈ FL := fun e he => by
    simp only [hFL,List.mem_cons,List.mem_append] at he ⊢; tauto
  have memL : ∀ e ∈ fx.flatMap leafRibbons, e ∈ (fx ++ fz).flatMap leafRibbons := fun e he => by
    rw [List.flatMap_append]; exact List.mem_append_left _ he
  have mem_r : ∀ e ∈ fz.flatMap leafRibbons, e ∈ (fx ++ fz).flatMap leafRibbons := fun e he => by
    rw [List.flatMap_append]; exact List.mem_append_right _ he
  have inFL_x : ∀ e ∈ Ox ++ (linkLegs rx Lx ++ chainYs Lx), e ∈ FL := fun e he => by
    simp only [hFL,List.mem_cons,List.mem_append] at he ⊢; tauto
  have inFL_x' : ∀ e ∈ Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx'), e ∈ FL := fun e he => by
    simp only [hFL,List.mem_cons,List.mem_append] at he ⊢; tauto
  have axFL : ax ∈ FL := by simp [hFL]
  have hxFL : hx ∈ FL := by simp [hFL]
  have hx'FL : hx' ∈ FL := by simp [hFL]
  have ρbz : ρ bz = az := mergeRename_snd _ ndPairs (az,bz) (by simp [stemPairs])
  -- the leaves after the contraction
  have hostInsX : ∀ f ∈ fx, ρ f.hostIn = f.hostIn := by
    intro f hf
    rcases hostIn_of_hostPath fx hx az pathx f hf with h | h
    · rw [h]; exact fixE _ hxFL
    · exact fixE _ (inFL_LR _ (memL _ h))
  have ribFix : ∀ f ∈ fx ++ fz, ∀ x ∈ leafRibbons f, ρ x = x := fun f hf x hx =>
    fixE x (inFL_LR x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  have join : fx ++ fz' = (fx ++ fz).map fun f => { f with hostIn := ρ f.hostIn } := by
    rw [List.map_append,hfz']
    congr 1
    · conv_lhs => rw [← List.map_id fx]
      refine List.map_congr_left fun f hf => ?_
      rw [hostInsX f hf]; rfl
    · exact List.map_congr_left fun f hf => FringeLeaf.renameAll_eq_hostIn ρ f (ribFix f (List.mem_append_right _ hf))
  have LR : (fx ++ fz').flatMap leafRibbons = (fx ++ fz).flatMap leafRibbons := by rw [join,leafRibbons_hostIn]
  have LO : (fx ++ fz').flatMap leafOld = (fx ++ fz).flatMap leafOld := by rw [join,leafOld_hostIn]
  have PI : pathInternal (fx ++ fz') = pathInternal (fx ++ fz) := by rw [join,pathInternal_hostIn]
  have azFL : az ∈ FL := by
    by_cases hfx : fx = []
    · subst hfx; have : az = hx := pathx; rw [this]; exact hxFL
    · have perm := leafRibbons_perm fx hx hfx
      rw [pathFinish_of_hostPath fx hx az pathx] at perm
      exact inFL_LR _ (memL _ (perm.symm.subset List.mem_cons_self))
  have path' : HostPath hx (fx ++ fz') (ρ bx) := by
    refine hostPath_append fx fz' hx az _ pathx ?_
    have := hostPath_hostIn ρ fz bz bx pathz fun f hf => ribFix f (List.mem_append_right _ hf)
    rwa [ρbz] at this
  have wbx₁ : macroWord m₁ (ρ bx) = [(T.L.host,false)] := by
    by_cases hfz : fz = []
    · subst hfz
      have : bx = bz := pathz
      rw [this,ρbz,keepW az azFL]; exact waz
    · have perm := leafRibbons_perm fz bz hfz
      rw [pathFinish_of_hostPath fz bz bx pathz] at perm
      have bxFL : bx ∈ FL := inFL_LR _ (mem_r _ (perm.symm.subset List.mem_cons_self))
      rw [fixE bx bxFL,keepW bx bxFL]; exact wbx
  -- the nodes after the contraction
  have cornerFix : ∀ (lab a b c : ℕ), a ∈ FL → b ∈ FL → c ∈ FL →
      renameNode ρ (cornerNode lab a b c) = cornerNode lab a b c := fun lab a b c ha hb hc => by
    simp [renameNode,cornerNode,fixE a ha,fixE b hb,fixE c hc]
  have stemFix : ∀ (root : ℕ) (others : List ℕ) (links : List StripLink),
      (∀ e ∈ others ++ (linkLegs root links ++ chainYs links), e ∈ FL) →
      (copyNode T.L (root :: others) :: linkNodes (T.strip s) root links).map (renameNode ρ) =
        copyNode T.L (root :: others) :: linkNodes (T.strip s) root links := by
    intro root others links h
    refine map_renameNode_eq_self ρ _ fun x hx => fixE x (h x ?_)
    rw [portList_cons] at hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [copyNode,List.map_map,Function.comp_def,List.map_id'] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_right _ (List.mem_append_left _ (head_mem_linkLegs _ _))
      · exact List.mem_append_left _ hx
    · have := (linkNodes_portList (T.strip s) root links).subset hx
      rcases List.mem_append.mp this with h | h
      · exact List.mem_append_right _ (List.mem_append_left _ (List.dropLast_subset _ h))
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_append_left _ (by
            rw [linkLegs_eq_cons_tail]; exact List.mem_cons_of_mem _ h))
        · exact List.mem_append_right _ (List.mem_append_right _ h)
  have leavesMap : ((fx ++ fz).flatMap (FringeLeaf.nodes T)).map (renameNode ρ) = (fx ++ fz').flatMap
      (FringeLeaf.nodes T) := by
    rw [List.map_flatMap,join,List.flatMap_map]
    refine List.flatMap_congr fun f hf => ?_
    rw [fringeNodes_renameAll,FringeLeaf.renameAll_eq_hostIn ρ f (ribFix f hf)]
  have hn₁ : m₁.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fz').flatMap (FringeLeaf.nodes
      T)) ++
      ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
        ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
          ([cornerNode (T.L.corner s) (linkEnd rx' Lx') (ρ bx) hx'] ++ X₀.map (renameNode ρ))))) := by
    have e₁ : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fz).flatMap (FringeLeaf.nodes T)).map
        (renameNode ρ) = cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fz').flatMap (FringeLeaf.nodes
            T) := by
      rw [List.map_cons,leavesMap,cornerFix _ _ _ _
        (inFL_x _ (List.mem_append_right _ (List.mem_append_left _ (linkEnd_mem rx Lx)))) axFL hxFL]
    have e₄ : [cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'].map (renameNode ρ) =
        [cornerNode (T.L.corner s) (linkEnd rx' Lx') (ρ bx) hx'] := by
      have f₁ : ρ (linkEnd rx' Lx') = linkEnd rx' Lx' :=
        fixE _ (inFL_x' _ (List.mem_append_right _ (List.mem_append_left _ (linkEnd_mem rx' Lx'))))
      simp [renameNode,cornerNode,f₁,fixE hx' hx'FL]
    refine nodes₁.trans (List.Perm.of_eq ?_)
    rw [List.map_append,List.map_append,List.map_append,List.map_append,e₁,stemFix rx Ox Lx inFL_x,
      stemFix rx' Ox' Lx' inFL_x',e₄]
  have kw : ∀ e ∈ FL, ∀ W, macroWord m e = W → macroWord m₁ e = W := fun e he W h => by rw [keepW e he,h]
  have ribFL : ∀ f ∈ fx ++ fz, ∀ x ∈ leafRibbons f, x ∈ FL := fun f hf x hx =>
    inFL_LR x (List.mem_flatMap.mpr ⟨f,hf,hx⟩)
  have shapes' : ∀ f ∈ fx ++ fz', T.LeafShape (macroWord m₁) f := by
    intro f hf
    rw [join] at hf
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    have h := (shapes f₀ hf₀).congr T fun x hx => keepW x (ribFL f₀ hf₀ x hx)
    exact ⟨h.member,h.flags,h.chain,h.oldInput⟩
  have hostsOld' : ∀ f ∈ fx ++ fz', macroWord m₁ f.hostOut = [(T.L.host,false)] := by
    intro f hf
    rw [join] at hf
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    exact kw _ (ribFL f₀ hf₀ _ (by simp [leafRibbons])) _ (hostsOld f₀ hf₀)
  have inputs' : ∀ f ∈ fx ++ fz', PathChain T.letterPath 1 (macroWord m₁ f.input) := by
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
  refine ⟨v₁,wf₁,hn₁,path',by rw [LR]; exact ndPath,shapes',hostsOld',inputs',kw ax axFL _ wax,kw hx hxFL _ whx,
    wbx₁,kw hx' hx'FL _ whx',cwT rx Lx s (fun e he => inFL_x e (List.mem_append_right _ he)) cwx,
    cwT rx' Lx' s (fun e he => inFL_x' e (List.mem_append_right _ he)) cwx',
    fun o ho => kw o (inFL_x o (List.mem_append_left _ ho)) _ (wOx o ho),
    fun o ho => kw o (inFL_x' o (List.mem_append_left _ ho)) _ (wOx' o ho),ndx,ndx',by rw [LR]; exact phys,
    by rw [PI]; exact ysPhys,by rw [LO]; exact fresh,fun x hx hN => by
      rw [LO] at hx
      exact freshOut x hx ((Macro.mem_names_mergeRegion m _ _ _ x).mp hN).1,
    txne,txO,txOut,txne',txO',txOut',empty,helen⟩

/-- **The degree-two move** (Section 14), when both neighbours keep other edges: value,
well-formedness, planarity and the
nodes of the written drawing. `F` lists the ribbons of the region of the move outside the stem of `z`;
none of them is a leg of the stem of `z` or a ribbon merged away by its contraction. -/
theorem degreeTwo_spec_full (m : Macro) (wf : m.WellFormed) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (hn : m.2.2.Perm (T.stemRegion (!s) rz az bz Lz ++
      ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: (fx ++ fz).flatMap (FringeLeaf.nodes T)) ++
      ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
        ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
          ([cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X₀))))))
    (ndz : (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)).Nodup)
    (cwz : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rz Lz)
    (waz : macroWord m az = [(T.L.host,false)]) (wbz : macroWord m bz = [(T.L.host,false)])
    (pathx : HostPath hx fx az) (pathz : HostPath bz fz bx)
    (ndPath : (hx :: (fx ++ fz).flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fx ++ fz, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fx ++ fz, macroWord m f.hostOut = [(T.L.host,false)])
    (inputsBased : ∀ f ∈ fx ++ fz, PathChain T.letterPath 1 (macroWord m f.input))
    (wax : macroWord m ax = [(T.L.host,false)]) (whx : macroWord m hx = [(T.L.host,false)])
    (wbx : macroWord m bx = [(T.L.host,false)]) (whx' : macroWord m hx' = [(T.L.host,false)])
    (cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (cwx' : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx' Lx')
    (wOx : ∀ o ∈ Ox, macroWord m o = [(T.L.strand s,false)]) (wOx' : ∀ o ∈ Ox', macroWord m o = [(T.L.strand s,false)])
    (ndx : (Ox ++ (linkLegs rx Lx ++ chainYs Lx)).Nodup) (ndx' : (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')).Nodup)
    (phys : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++
      (ax :: hx :: (fx ++ fz).flatMap leafRibbons ++ [hx'])).Nodup)
    (ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lx',
      y ∉ Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ hx :: pathInternal (fx ++ fz))
    (fixed : ∀ e ∈ ax :: hx :: (fx ++ fz).flatMap leafRibbons ++ (Ox ++ (linkLegs rx Lx ++ chainYs Lx)) ++
        (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')) ++ [hx'],
      e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd)
    (fresh : ((fx ++ fz).flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
      (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))) |>.Nodup)
    (freshOut : ∀ x ∈ ((fx ++ fz).flatMap leafOld).map σ ++ [g,B,B'] ++ (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles
        tx) ++
      (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))), x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ []) (txO : tx.map (·.1) = Ox) (txOut : chainOut Bx tx = Bx')
    (txne' : tx' ≠ []) (txO' : tx'.map (·.1) = Ox') (txOut' : chainOut By tx' = By')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (T.degreeTwoWrite m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) ∧
      (T.degreeTwoWrite m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By'
          e₀).WellFormed ∧
      ((m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)).toMap.IsPlanar →
        (T.degreeTwoWrite m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By'
            e₀).toMap.IsPlanar) := by
  obtain ⟨v₁,H⟩ := T.degreeTwo_connectHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx'
    tx' By By' e₀ X₀ ⟨wf,hn,ndz,cwz,waz,wbz,pathx,pathz,ndPath,shapes,hostsOld,inputsBased,wax,whx,wbx,whx',cwx,cwx',
      wOx,wOx',ndx,ndx',phys,ysPhys,fixed,fresh,freshOut,txne,txO,txOut,txne',txO',txOut',empty,helen⟩
  have C := T.connect_spec_full (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz))
    H.wf s rx Ox Lx ax hx (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz))))
    (mergeRename (stemPairs az bz Lz) bx) rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀
    (X₀.map (renameNode (mergeRename (stemPairs az bz Lz)))) H.hn H.path H.ndPath H.shapes H.hostsOld H.inputsBased
    H.wax H.whx H.wbx H.whx' H.cwx H.cwx' H.wOx H.wOx' H.ndx H.ndx' H.phys H.ysPhys H.fresh H.freshOut H.txne H.txO
    H.txOut H.txne' H.txO' H.txOut' H.empty H.helen mates
  exact ⟨v₁.trans C.1,C.2.1,C.2.2.2⟩

/-- **The degree-two move when a neighbour has degree two** (for Lemma 14.13): the stem of `z` contracts, then the
stem of the neighbour `y` of degree two (its COPY node has one leg) contracts as well; the host interval
runs on through both former corners. -/
def degreeTwoWriteLeaf (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (ry : ℕ) (Ly : List StripLink) (ay hy : ℕ) : Macro :=
  (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)).mergeRegion
    (T.stemRegion s ry ay hy Ly) (linkLegs ry Ly) (stemPairs ay hy Ly)

/-- **The hypotheses of the degree-two move when a neighbour has degree two** (Section 14), those of
`degreeTwoLeaf_spec`: the stem regions of `z` and of the neighbour `y` among the nodes, the ribbons of each stem
distinct, the words of their chains and of their host ribbons, and the ribbons of the stem of `y` kept by the
contraction of the stem of `z`. -/
structure DegreeTwoLeafHyps (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ) (ry : ℕ)
    (Ly : List StripLink) (ay hy : ℕ) (X₀ : List MacroVertex) : Prop where
  nodes : m.2.2.Perm (T.stemRegion (!s) rz az bz Lz ++ (T.stemRegion s ry ay hy Ly ++ X₀))
  ndz : (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)).Nodup
  cwz : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rz Lz
  waz : macroWord m az = [(T.L.host,false)]
  wbz : macroWord m bz = [(T.L.host,false)]
  ndy : (ay :: hy :: (linkLegs ry Ly ++ chainYs Ly)).Nodup
  cwy : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) ry Ly
  way : macroWord m ay = [(T.L.host,false)]
  why : macroWord m hy = [(T.L.host,false)]
  fixed : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly),
    e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd

variable {T} in
/-- **The contraction of the stem of `z` when a neighbour has degree two** (Section 14): the drawing after it has the
value of the drawing and is well formed, its nodes are the stem region of the neighbour `y` and the other nodes renamed,
and the stem of `y` keeps its words. -/
theorem DegreeTwoLeafHyps.mid {m : Macro} {s : Bool} {rz : ℕ} {Lz : List StripLink} {az bz ry : ℕ}
    {Ly : List StripLink} {ay hy : ℕ} {X₀ : List MacroVertex} (h : T.DegreeTwoLeafHyps m s rz Lz az bz ry Ly ay hy X₀)
    (wf : m.WellFormed) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) ∧
      (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)).WellFormed ∧
      (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)).2.2.Perm
        (T.stemRegion s ry ay hy Ly ++ X₀.map (renameNode (mergeRename (stemPairs az bz Lz)))) ∧
      ChainWords (macroWord (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)))
        T.oldLetters T.letterPath (T.L.strand s) ry Ly ∧
      macroWord (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) ay =
        [(T.L.host,false)] ∧
      macroWord (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) hy =
        [(T.L.host,false)] := by
  set ρ := mergeRename (stemPairs az bz Lz) with hρ
  set m₁ := m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz) with hm₁
  obtain ⟨v₁,wf₁,nodes₁⟩ := T.mergeStem_spec m wf (!s) rz az bz Lz _ h.nodes h.ndz h.cwz h.waz h.wbz
  have fixE : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly), ρ e = e := fun e he =>
    mergeRename_off_snd _ e (h.fixed e he).2
  have keepW : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly), macroWord m₁ e = macroWord m e := fun e he =>
    Macro.macroWord_mergeRegion m _ _ _ e (h.fixed e he).1 (h.fixed e he).2
  have regionFix : (T.stemRegion s ry ay hy Ly).map (renameNode ρ) = T.stemRegion s ry ay hy Ly := by
    refine map_renameNode_eq_self ρ _ fun x hx => fixE x ?_
    simp only [stemRegion,portList_cons,portList_append,copyNode,cornerNode,List.map_cons,List.map_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [portList,List.flatMap_nil,List.mem_nil_iff,or_false] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (head_mem_linkLegs _ _)))
    · have := (linkNodes_portList (T.strip s) ry Ly).subset hx
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rcases List.mem_append.mp this with h | h
      · exact List.mem_append_left _ (List.dropLast_subset _ h)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_of_mem _ h)
        · exact List.mem_append_right _ h
    · rcases hx with hx | hx | hx
      · rw [hx]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (linkEnd_mem _ _)))
      · rw [hx]; exact List.mem_cons_self
      · rw [hx]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hn₁ : m₁.2.2.Perm (T.stemRegion s ry ay hy Ly ++ X₀.map (renameNode ρ)) := by
    refine nodes₁.trans (List.Perm.of_eq ?_)
    rw [List.map_append,regionFix]
  have cwy₁ : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand s) ry Ly := by
    refine ⟨fun e he => by rw [keepW e (by simp [he])]; exact h.cwy.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs Ly := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs Ly := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [keepW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ y₁))),
      keepW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ y₂)))]
    exact h.cwy.2 l hl
  exact ⟨v₁,wf₁,hn₁,cwy₁,by rw [keepW ay (by simp)]; exact h.way,by rw [keepW hy (by simp)]; exact h.why⟩

/-- **The degree-two move when a neighbour has degree two**: value, well-formedness and nodes. -/
theorem degreeTwoLeaf_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (ry : ℕ) (Ly : List StripLink) (ay hy : ℕ) (X₀ : List MacroVertex)
    (hn : m.2.2.Perm (T.stemRegion (!s) rz az bz Lz ++ (T.stemRegion s ry ay hy Ly ++ X₀)))
    (ndz : (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)).Nodup)
    (cwz : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rz Lz)
    (waz : macroWord m az = [(T.L.host,false)]) (wbz : macroWord m bz = [(T.L.host,false)])
    (ndy : (ay :: hy :: (linkLegs ry Ly ++ chainYs Ly)).Nodup)
    (cwy : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) ry Ly)
    (way : macroWord m ay = [(T.L.host,false)]) (why : macroWord m hy = [(T.L.host,false)])
    (fixed : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly),
      e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy) ∧
      (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy).WellFormed ∧
      (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy).2.2.Perm
        ((X₀.map (renameNode (mergeRename (stemPairs az bz Lz)))).map (renameNode (mergeRename (stemPairs ay hy
            Ly)))) := by
  obtain ⟨v₁,wf₁,hn₁,cwy₁,way₁,why₁⟩ :=
    (⟨hn,ndz,cwz,waz,wbz,ndy,cwy,way,why,fixed⟩ : T.DegreeTwoLeafHyps m s rz Lz az bz ry Ly ay hy X₀).mid wf
  obtain ⟨v₂,wf₂,nodes₂⟩ := T.mergeStem_spec _ wf₁ s ry ay hy Ly _ hn₁ ndy cwy₁ way₁ why₁
  exact ⟨v₁.trans v₂,wf₂,nodes₂⟩

/-- **The surviving dart takes over the names of the merged corner** (for Lemma 14.13): renaming by two
transpositions keeps the value and the well-formedness. -/
theorem renameTwo_spec (m : Macro) (wf : m.WellFormed) (a b c d : ℕ) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.rename ((Equiv.swap a b).trans (Equiv.swap c d))) ∧
      (m.rename ((Equiv.swap a b).trans (Equiv.swap c d))).WellFormed :=
  ⟨(macroDenote_rename T.alphabet ((Equiv.swap a b).trans (Equiv.swap c d)).injective m).symm,
    Macro.wellFormed_rename m wf _ ((Equiv.swap a b).trans (Equiv.swap c d)).injective⟩

end ReplayTable

end SymPlGH.Record.Direct
