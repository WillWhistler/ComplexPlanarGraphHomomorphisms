module

public import SymPlGH.Even.Direct.StepOwners
public import SymPlGH.Even.Direct.WriterStepLabels
public import SymPlGH.Even.Direct.StripJunctionOwnerLabels
public import SymPlGH.Even.Direct.FaceDeleteLabels
public import SymPlGH.Even.Direct.StepOptLabels
public import SymPlGH.Even.Direct.StemClearLabels
public import SymPlGH.Even.Direct.ClearJunctionOwnerLabels

/-!
# The owner labels through the steps of the writers

Lemmas 14.7, 14.9, 14.23 and 14.34. Every step of a
writer in region form keeps the owner labels (`RegionStep.ownerLabels`), its new owners typed by the labels of their
ports:

* the reordering of the legs of a COPY node (`ReplayTable.permCopy_owners`), the insertion of a two-leg COPY node
  before a corner (`ReplayTable.insertHostCopy_owners`, `ReplayTable.insertHostCopy_self_owners`), the deletion of a
  black face (`ReplayTable.deleteFace_owners`) and a step extending the word program or keeping the drawing
  (`ReplayTable.extendWords_owners`, `ReplayTable.sameDrawing_owners`) write coupons only;
* the strip on the empty word (`ReplayTable.insertStrip_owners`) writes two junctions on wires without labelled
  segments (`ReplayTable.insertStrip_ownerLabels`);
* the clearing step (`ReplayTable.clearStep_owners`), on a state whose strips carry equal replays, writes two grouping
  junctions reading the concatenated word of the crossings and the crossed ribbons (`clearJunctions_ownerLabels`).

A step in region form that appends crossings keeps the old words and reads the concatenated word of the crossings at
the crossing address (`RegionStep.word_cross_old`, `RegionStep.word_crossAt`); the `Y` ribbons and the crossed ribbons
of a clearing are ribbons of the drawing (`ReplayTable.clearStep_ysIn`, `ReplayTable.clearStep_crossIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace RegionStep

variable {s s' : MacroState} {E : List WiringEvent} {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}
  {ξ : List (ℕ × Bool)}

/-- **A step in region form that appends the crossings `ξ` keeps the words below the old length** of the word
program. -/
theorem word_cross_old (h : RegionStep s s' E (crossNodes s.1.address s.1.1.length ξ) R R' I fresh) {e : ℕ}
    (he : e < s.1.1.length) : s'.1.1.word e = s.1.1.word e := by
  have hprog := congrArg Prod.fst h.drawing
  rw [hprog]
  show (s.1.1 ++ crossNodes s.1.address s.1.1.length ξ).word e = _
  exact WordProgram.word_append _ _ he

/-- **A step in region form that appends the crossings `ξ` reads their concatenated word at the crossing address.** -/
theorem word_crossAt (h : RegionStep s s' E (crossNodes s.1.address s.1.1.length ξ) R R' I fresh)
    (pos : 0 < s.1.1.length) : s'.1.1.word (s.1.crossAt ξ) = crossWord (macroWord s.1) ξ := by
  have hprog : s'.1.1 = (s.1.withCross ξ).1 := by
    have e := congrArg Prod.fst h.drawing
    exact e
  rw [hprog, word_crossAt_pos s.1 (NamesOK.of_wellFormed h.wf) pos]

end RegionStep

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The reordering of the legs of a COPY node keeps the owner labels.** -/
theorem permCopy_owners (s : MacroState) (l l' : List ℕ) (p : l.Perm l') (rec : WiringWellFormed s.wiring)
    (wf : s.1.WellFormed) (X : List MacroVertex) (hn : s.1.2.2.Perm ([copyNode T.L l] ++ X))
    (phys : ∀ e ∈ l, ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) (hs : OwnerLabels listOne tsrc s) :
    OwnerLabels listOne tsrc (s.afterMove (T.permCopy s.1 l l') []) :=
  (T.permCopy_labels listOne tsrc s l l' p rec wf X hn phys).1.ownerLabels_of_inl hs fun v hv =>
    ⟨T.L.copy, by rw [List.mem_singleton.mp hv]; rfl⟩

/-- **The insertion of a two-leg COPY node before a corner keeps the owner labels.** -/
theorem insertHostCopy_owners (s : MacroState) (more : WordProgram) (label r bin bout u : ℕ)
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (X : List MacroVertex)
    (hn : s.1.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ s.1.ribbonNames)
    (phys : ∀ e ∈ [r, bout], ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) (hs : OwnerLabels listOne tsrc s) :
    OwnerLabels listOne tsrc (s.afterMove (T.insertHostCopy (s.1.extendWords more) label r bin bout u) []) :=
  (T.insertHostCopy_labels listOne tsrc s more label r bin bout u rec wf X hn wbin nd new phys).1.ownerLabels_of_inl
    hs fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨label, rfl⟩
      · exact ⟨T.L.copy, rfl⟩

/-- **The insertion of a two-leg COPY node before a corner of the drawing itself keeps the owner labels.** -/
theorem insertHostCopy_self_owners (s : MacroState) (label r bin bout u : ℕ)
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (X : List MacroVertex)
    (hn : s.1.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord s.1 bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ s.1.ribbonNames)
    (phys : ∀ e ∈ [r, bout], ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters) (hs : OwnerLabels listOne tsrc s) :
    OwnerLabels listOne tsrc (s.afterMove (T.insertHostCopy s.1 label r bin bout u) []) := by
  have h := T.insertHostCopy_owners listOne tsrc s [] label r bin bout u rec wf X hn wbin nd new phys hs
  rwa [Macro.extendWords_nil] at h

/-- **The strip on the empty word keeps the owner labels** when the labelled replay is empty on its two wires. -/
theorem insertStrip_owners (s : MacroState) (sh : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (X : List MacroVertex)
    (hn : s.1.2.2.Perm (copyNode T.L (ra :: others) :: X)) (wra : macroWord s.1 ra = [(T.L.strand sh,false)])
    (new : ∀ e ∈ [ra',y,y'], e ∉ s.1.ribbonNames) (nd : [ra',y,y'].Nodup) (empty : s.1.1.word e₀ = [])
    (helen : e₀ < s.1.1.length) (phys : ∀ e ∈ others, ∀ a ∈ macroWord s.1 e, a.1 ∉ T.oldLetters)
    (hy : replayRecord (startsLabelled s.strands) s.wiring y = [])
    (hy' : replayRecord (startsLabelled s.strands) s.wiring y' = []) (hs : OwnerLabels listOne tsrc s) :
    OwnerLabels listOne tsrc (s.afterMove (T.insertStrip s.1 sh ra ra' y y' e₀ others) []) :=
  (T.insertStrip_labels listOne tsrc s sh ra ra' y y' e₀ others rec wf X hn wra new nd empty helen phys hy
    hy').1.ownerLabels hs (T.insertStrip_ownerLabels listOne tsrc s sh ra ra' y y' e₀ others empty hy hy')

/-- **The deletion of a black face keeps the owner labels**: its new nodes are COPY nodes. -/
theorem deleteFace_owners (st : MacroState) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (oxne : ox ≠ []) (oyne : oy ≠ []) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm st.1.2.2)
    (nd : [ℓA,ℓQ,h₁,h₂].Nodup) (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂])
    (wℓA : macroWord st.1 ℓA = [(T.L.strand s,false)]) (wℓQ : macroWord st.1 ℓQ = [(T.L.strand (!s),false)])
    (wh₁ : macroWord st.1 h₁ = [(T.L.host,false)]) (wh₂ : macroWord st.1 h₂ = [(T.L.host,false)])
    (wox : ∀ o ∈ ox, macroWord st.1 o = [(T.L.strand s,false)])
    (woy : ∀ o ∈ oy, macroWord st.1 o = [(T.L.strand (!s),false)]) (hs : OwnerLabels listOne tsrc st) :
    OwnerLabels listOne tsrc (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) :=
  (T.deleteFace_labels listOne tsrc st s ℓA ℓQ h₁ h₂ ox oy rec wf oxne oyne sub nd away wℓA wℓQ wh₁ wh₂ wox
    woy).1.ownerLabels_of_inl hs fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨T.L.copy, rfl⟩

include T in
/-- **A step that extends the word program and writes no event keeps the owner labels.** -/
theorem extendWords_owners (st : MacroState) (more : WordProgram) (rec : WiringWellFormed st.wiring)
    (wf : st.1.WellFormed) (hs : OwnerLabels listOne tsrc st) :
    OwnerLabels listOne tsrc (st.afterMove (st.1.extendWords more) []) :=
  (ReplayTable.extendWords_labels T listOne tsrc st more rec wf).1.ownerLabels_of_inl hs fun _ h =>
    absurd h List.not_mem_nil

include T in
/-- **A step that keeps the drawing and writes no event keeps the owner labels**: the extension by no words. -/
theorem sameDrawing_owners (st : MacroState) (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (hs : OwnerLabels listOne tsrc st) : OwnerLabels listOne tsrc (st.afterMove st.1 []) := by
  have h := T.extendWords_owners listOne tsrc st [] rec wf hs
  rwa [Macro.extendWords_nil] at h

/-- The outer `Y` ribbons of a chain of strips are among its `Y` ribbons, in order. -/
theorem map_linkOuter_sublist : ∀ links : List StripLink, List.Sublist (links.map linkOuter) (chainYs links)
  | [] => List.Sublist.slnil
  | l :: ls => by
      have h1 : linkOuter l ∈ [l.1, l.2.1] := by
        unfold linkOuter
        split <;> simp
      have h2 := map_linkOuter_sublist ls
      simp only [List.map_cons, chainYs, List.flatMap_cons] at h2 ⊢
      exact (List.singleton_sublist.mpr h1).append h2

/-- **The `Y` ribbons of the chain of a clearing are ribbons of the drawing**: they are ports of its strips. -/
theorem clearStep_ysIn (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (X : List MacroVertex) (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X)) :
    ∀ y ∈ chainYs links, y ∈ st.1.ribbonNames := fun y hy =>
  st.1.portList_mem wf (((List.sublist_cons_self _ _).trans (List.sublist_append_left _ _)).subperm.trans
    hn.symm.subperm) (chainYs_mem_portList (T.strip s) root links y hy)

/-- **The crossed ribbons of a clearing are ribbons of the drawing**: each is the outer `Y` ribbon of a link. -/
theorem clearStep_crossIn (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (X : List MacroVertex) (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links) :
    ∀ p ∈ chainCross links, p.1 ∈ st.1.ribbonNames := fun p hp => by
  simp only [chainCross, List.mem_map] at hp
  obtain ⟨l, hl, rfl⟩ := hp
  exact T.clearStep_ysIn st s root links ts X wf hn _ (link_outer_inner cw hl).1

/-- **The clearing step keeps the owner labels** (Lemmas 14.7, 14.8, 14.23 and 14.34) on a state whose strips
carry equal replays: its two grouping junctions read the concatenated word of the crossings and the crossed ribbons
(`clearJunctions_ownerLabels`), its other new nodes are coupons. -/
theorem clearStep_owners (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed)
    (ne : links ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ ts.map (·.1), macroWord st.1 o = [(T.L.strand s,false)])
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord st.1 l.1)) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ st.1.ribbonNames ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ∉ ts.map (·.2.1) ++ chainMiddles ts)
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
    (lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length)
    (freshT : ∀ j, replayRecord (startsLabelled st.strands) st.wiring (tmp j) = [])
    (freshB : replayRecord (startsLabelled st.strands) st.wiring B = [])
    (freshO : ∀ w ∈ chainMiddles ts ++ [B'], replayRecord (startsLabelled st.strands) st.wiring w = [])
    (I3 : StripLabels T st) (hs : OwnerLabels listOne tsrc st) :
    OwnerLabels listOne tsrc (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) := by
  have items := T.clearStep_labels listOne tsrc st s root links ts B B' e₀ tmp X wf ne hn nd cw wOthers BNew B'New BB'
    empty helen mates tsne tsOut tsFresh ndts inj tmpNew tmpNe rec lens freshT freshB freshO
  have hR := items.1
  have emptyD : (T.clearStep st.1 s root links ts B B' e₀).1.word e₀ = [] := (hR.word_cross_old helen).trans empty
  have hw : ((T.clearStep st.1 s root links ts B B' e₀).1.word (st.1.crossAt (chainCross links))).length =
      (crossWord (macroWord st.1) (chainCross links)).length :=
    congrArg List.length (hR.word_crossAt (by omega))
  have ysIn := T.clearStep_ysIn st s root links ts X wf hn
  have crossIn := T.clearStep_crossIn st s root links ts X wf hn cw
  have midOut : ∀ x ∈ chainMiddles ts ++ [B'], x ∉ st.1.ribbonNames := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (tsFresh x (List.mem_append_right _ hx)).1
    · rw [List.mem_singleton.mp hx]
      exact B'New
  have ndO : (chainMiddles ts ++ [B']).Nodup :=
    (ndts.sublist (List.sublist_append_right _ _)).append (List.nodup_singleton B') fun x hx hx' => by
      rw [List.mem_singleton.mp hx'] at hx
      exact (tsFresh B' (List.mem_append_right _ hx)).2.2 rfl
  have BO : B ∉ chainMiddles ts ++ [B'] := fun h => by
    rcases List.mem_append.mp h with h | h
    · exact (tsFresh B (List.mem_append_right _ h)).2.1 rfl
    · exact BB' (List.mem_singleton.mp h)
  have tmpNe' : ∀ j, tmp j ≠ B ∧ (∀ p ∈ chainCross links, tmp j ≠ p.1) ∧ ∀ x ∈ chainMiddles ts ++ [B'], tmp j ≠ x :=
    fun j => ⟨(tmpNe j).1, fun p hp e => tmpNew j (e ▸ crossIn p hp), fun x hx e => by
      rcases List.mem_append.mp hx with hx | hx
      · exact (tmpNe j).2.2 (e ▸ List.mem_append_right _ hx)
      · exact (tmpNe j).2.1 (e.trans (List.mem_singleton.mp hx))⟩
  have Bξ : ∀ p ∈ chainCross links, B ≠ p.1 := fun p hp e => BNew (e ▸ crossIn p hp)
  have ndYs : (chainYs links).Nodup :=
    (nd.sublist (List.sublist_append_right _ _)).sublist (List.sublist_append_right _ _)
  have ndOuter : (links.map linkOuter).Nodup := ndYs.sublist (map_linkOuter_sublist links)
  have outerNe : ∀ l ∈ links, linkOuter l ∉ chainMiddles ts ++ [B'] := fun l hl h =>
    midOut _ h (ysIn _ (link_outer_inner cw hl).1)
  have innerNe : ∀ l ∈ links, linkInner l ≠ B ∧ linkInner l ∉ chainMiddles ts ++ [B'] ∧ ∀ j, linkInner l ≠ tmp j :=
    fun l hl => by
      have hin := ysIn _ (link_outer_inner cw hl).2.1
      exact ⟨fun e => BNew (e ▸ hin), fun h => midOut _ h hin, fun j e => tmpNew j (e ▸ hin)⟩
  refine hR.ownerLabels hs fun v hv recipe hrec => ?_
  rcases List.mem_append.mp hv with hj | hc
  · exact clearJunctions_ownerLabels listOne tsrc T st (T.clearStep st.1 s root links ts B B' e₀) tmp inj s root
      links ts B B' e₀ (st.1.crossAt (chainCross links)) emptyD hw I3
      (fun v hv => hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) lens freshT freshB freshO ndO
      BO tmpNe' Bξ ndOuter outerNe innerNe v hj recipe hrec
  · rcases List.mem_cons.mp hc with rfl | hc
    · cases hrec
    · obtain ⟨t, -, y, -, rfl⟩ := mem_stripChain (T.strip s) B ts v hc
      cases hrec

end ReplayTable

end SymPlGH.Record.Direct
