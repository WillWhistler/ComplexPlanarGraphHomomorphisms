module

public import SymPlGH.Even.Direct.OppositeSteps

/-!
# The two ends of the old ribbons through a corner pass

See Section 14. The corner pass keeps every ribbon of old letters with
a port of each flag (`passOpt_opposite`): a ribbon crossed by the path keeps the flag of its leaf port at the bundling
junction, its leaf part has one flag at the unbundling junction and the other at its moved leaf, the two bundles have
both, the host ribbon into the path and the host ribbon out of it stay ports of the moved leaves and of the moved corner,
and the new leg and the internal ribbons of the old region carry letters that are not old.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-! ## Host paths -/

/-- The host ribbon into every leaf of a host path from `h₀` is `h₀` or internal to the path. -/
theorem hostIn_mem_pathInternal : ∀ (fs : List FringeLeaf) (h₀ b : ℕ), HostPath h₀ fs b →
    ∀ f ∈ fs, f.hostIn ∈ h₀ :: pathInternal fs
  | [], _, _, _, _, hf => absurd hf List.not_mem_nil
  | [g], h₀, b, path, f, hf => by
      obtain ⟨hg,-⟩ := path
      rw [List.mem_singleton.mp hf,hg]
      exact List.mem_cons_self
  | g :: g' :: rest, h₀, b, path, f, hf => by
      obtain ⟨hg,path'⟩ := path
      simp only [pathInternal]
      rcases List.mem_cons.mp hf with h | hf
      · rw [h,hg]
        exact List.mem_cons_self
      · rcases List.mem_cons.mp (hostIn_mem_pathInternal (g' :: rest) g.hostOut b path' f hf) with h | h
        · rw [h]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))

/-- The host ribbon out of every leaf of a host path to `b` is internal to the path or `b`. -/
theorem hostOut_mem_pathInternal : ∀ (fs : List FringeLeaf) (h₀ b : ℕ), HostPath h₀ fs b →
    ∀ f ∈ fs, f.hostOut ∈ pathInternal fs ∨ f.hostOut = b
  | [], _, _, _, _, hf => absurd hf List.not_mem_nil
  | [g], h₀, b, path, f, hf => by
      obtain ⟨-,path'⟩ := path
      have e : b = g.hostOut := path'
      rw [List.mem_singleton.mp hf]
      exact Or.inr e.symm
  | g :: g' :: rest, h₀, b, path, f, hf => by
      obtain ⟨-,path'⟩ := path
      simp only [pathInternal]
      rcases List.mem_cons.mp hf with h | hf
      · rw [h]
        exact Or.inl List.mem_cons_self
      · rcases hostOut_mem_pathInternal (g' :: rest) _ b path' f hf with h | h
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))
        · exact Or.inr h

/-- Every leaf of a host path has a moved copy in the shifted path. -/
theorem shiftPath_cover (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ), ∀ f ∈ fs,
    ∃ x y, { f with hostIn := x, hostOut := y } ∈ shiftPath a h fs
  | [], _, _, hf => absurd hf List.not_mem_nil
  | [g], a, f, hf => by
      rw [List.mem_singleton.mp hf]
      exact ⟨a,h,by simp [shiftPath]⟩
  | g :: g' :: rest, a, f, hf => by
      simp only [shiftPath]
      rcases List.mem_cons.mp hf with e | hf
      · rw [e]
        exact ⟨a,g.hostOut,List.mem_cons_self⟩
      · obtain ⟨x,y,hm⟩ := shiftPath_cover h (g' :: rest) g'.hostIn f hf
        exact ⟨x,y,List.mem_cons_of_mem _ hm⟩

/-- The shifted path starts at `a`. -/
theorem shiftPath_head (h a : ℕ) : ∀ fs : List FringeLeaf, fs ≠ [] → ∃ f ∈ shiftPath a h fs, f.hostIn = a
  | [], ne => absurd rfl ne
  | [f], _ => ⟨{ f with hostIn := a, hostOut := h },by simp [shiftPath],rfl⟩
  | f :: _ :: _, _ => ⟨{ f with hostIn := a },by simp [shiftPath],rfl⟩

/-- Every old ribbon of a leaf is crossed by its stem with some flag. -/
theorem leafOld_crossing (f : FringeLeaf) (e : ℕ) (he : e ∈ leafOld f) :
    ∃ fl, (e,fl) ∈ leafCrossings f.input f.links := by
  obtain ⟨c₀,c₁⟩ := leafCrossings_flags f.input f.links
  simp only [leafOld,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at he
  rcases he with h | ⟨l,hl,h | h⟩
  · exact ⟨true,h ▸ c₀⟩
  · exact ⟨true,h ▸ (c₁ l hl).1⟩
  · exact ⟨false,h ▸ (c₁ l hl).2⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner pass keeps the two ends of the old ribbons** (Section 14). -/
theorem passStep_opposite (m : Macro) (wf : m.WellFormed) (opp : OldOpposite T.oldLetters m) (s : Bool)
    (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) (fsne : fs ≠ [])
    (sub : (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2)
    (path : HostPath h₀ fs b)
    (nd : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (gNew : g ∉ m.2.1.map Prod.fst) (wℓ : ∃ x ∈ macroWord m ℓ, x.1 ∉ T.oldLetters)
    (wI : ∀ e ∈ h₀ :: pathInternal fs, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) := by
  have opp₀ : OldOpposite T.oldLetters (m.withCross (pathCrossings fs)) := fun e he old => by
    rw [m.macroWord_withCross wf _ e he] at old
    exact opp e he old
  have wf₀ : (m.withCross (pathCrossings fs)).WellFormed := m.wellFormed_extendWords wf _
  have inR : ∀ x ∈ portList (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)),
      x ∈ m.2.1.map Prod.fst := fun x hx => (m.withCross (pathCrossings fs)).portList_mem wf₀ sub hx
  have inI : ∀ x ∈ h₀ :: pathInternal fs, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    refine inR x ?_
    rw [portList_cons]
    rcases List.mem_cons.mp hx with h | hx
    · rw [h]
      simp [cornerNode]
    · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp ((pathInternal_sublist fs).subset hx)
      refine List.mem_append_right _ ?_
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
  have inℓ : ℓ ∈ m.2.1.map Prod.fst := inR ℓ (by simp [portList,cornerNode])
  have ndF : ((bundlePassFresh (m.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
      (m.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)).map Prod.fst).Nodup := by
    rw [bundlePassFresh_names]
    exact nd
  have nonOld : ∀ e x, (e,(m.withCross (pathCrossings fs)).address x) ∈ bundlePassFresh (m.withCross (pathCrossings fs))
      σ (fs.flatMap leafOld) ℓ g B B' (m.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs) →
      (e ∈ m.2.1.map Prod.fst → e ∈ h₀ :: pathInternal fs) → x ∈ m.2.1.map Prod.fst →
      (∃ y ∈ macroWord m x, y.1 ∉ T.oldLetters) →
      ∃ y ∈ macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) e, y.1 ∉ T.oldLetters := by
    intro e x mem notKept hx w
    unfold passStep
    rw [macroWord_replaceRegion_fresh (m.withCross (pathCrossings fs)) _ _ _ _ ndF e _ mem notKept,
      Macro.address_withCross,m.word_withCross_lt _ _ (m.address_lt wf x hx)]
    exact w
  have node : ∀ v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)), ∀ q ∈ v.2,
      q ∈ (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))).flatMap Prod.snd :=
    fun v hv q hq => List.mem_flatMap.mpr ⟨v,hv,hq⟩
  have nB : bundleNode e₀ (m.crossAt (pathCrossings fs)) B' (pathCrossings fs) ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have nS : stripNode (T.strip s) ℓ B B' g ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have nU : unbundleNode e₀ (m.crossAt (pathCrossings fs)) B σ (pathCrossings fs) ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have nC : cornerNode (T.L.corner s) g h₀ b ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have nL : ∀ f ∈ shiftPath a h₀ (fs.map (renameLeaf σ)), ∀ v ∈ FringeLeaf.nodes T f,
      v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs)) := fun f hf v hv => by
    unfold bundlePassNodes
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,hf,hv⟩))
  unfold passStep
  refine opp₀.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => ?_)
  · rw [List.flatMap_cons] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact node _ nS _ (by simp [stripNode])
      · obtain ⟨f',hf',e⟩ := shiftPath_head h₀ a (fs.map (renameLeaf σ)) (by simpa using fsne)
        have hv : cornerNode (T.L.corner f'.shore) (linkEnd f'.leg f'.links) f'.hostIn f'.hostOut ∈
            FringeLeaf.nodes T f' := by
          simp [FringeLeaf.nodes]
        refine node _ (nL f' hf' _ hv) _ ?_
        simp [cornerNode,e]
      · exact absurd List.mem_cons_self hI
    · obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
      obtain ⟨f,hf,hvf⟩ := List.mem_flatMap.mp hv
      rcases T.leafNode_ports f q (List.mem_flatMap.mpr ⟨v,hvf,hqv⟩) with hl | rfl | rfl | hc
      · exact absurd (List.mem_cons_of_mem _ (legs_internal fs f hf _ hl)) hI
      · exact absurd (hostIn_mem_pathInternal fs h₀ b path f hf) hI
      · rcases hostOut_mem_pathInternal fs h₀ b path f hf with h | h
        · exact absurd (List.mem_cons_of_mem _ h) hI
        · refine node _ nC _ ?_
          simp [cornerNode,h]
      · refine node _ nB _ ?_
        simp only [bundleNode]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(q.1,!q.2),
          List.mem_reverse.mpr (List.mem_flatMap.mpr ⟨f,hf,hc⟩),by simp⟩)
  · rw [bundlePassFresh_names] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
      obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he'
      obtain ⟨fl,hc⟩ := leafOld_crossing f e' he'
      have u : (σ e',fl) ∈
          (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))).flatMap Prod.snd := by
        refine node _ nU _ ?_
        simp only [unbundleNode]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(e',fl),List.mem_flatMap.mpr ⟨f,hf,hc⟩,rfl⟩)
      obtain ⟨x,y,hm⟩ := shiftPath_cover h₀ (fs.map (renameLeaf σ)) a (renameLeaf σ f) (List.mem_map_of_mem hf)
      have hc' : (σ e',fl) ∈ leafCrossings ({ renameLeaf σ f with hostIn := x, hostOut := y }).input
          ({ renameLeaf σ f with hostIn := x, hostOut := y }).links := by
        show (σ e',fl) ∈ leafCrossings (σ f.input) (f.links.map fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2))
        rw [leafCrossings_rename]
        exact List.mem_map.mpr ⟨(e',fl),hc,rfl⟩
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (T.leafNode_crossPorts _ _ hc')
      have r : (σ e',!fl) ∈
          (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt (pathCrossings fs))).flatMap Prod.snd :=
        node v (nL _ hm v hv) _ hp
      left
      cases fl
      · exact ⟨u,r⟩
      · exact ⟨r,u⟩
    · rcases List.mem_cons.mp he with h | he
      · rw [h]
        exact Or.inr (nonOld g ℓ (by simp [bundlePassFresh]) (fun h' => absurd h' gNew) inℓ wℓ)
      rcases List.mem_cons.mp he with h | he
      · rw [h]
        exact Or.inl ⟨node _ nS _ (by simp [stripNode]),node _ nU _ (by simp [unbundleNode])⟩
      rcases List.mem_cons.mp he with h | he
      · rw [h]
        exact Or.inl ⟨node _ nB _ (by simp [bundleNode]),node _ nS _ (by simp [stripNode])⟩
      · exact Or.inr (nonOld e e (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem he)))
          (fun _ => he) (inI e he) (wI e he))

/-- **The corner pass of `passOpt` keeps the two ends of the old ribbons** (Section 14), under the hypotheses
of `passOpt_spec`. -/
theorem passOpt_opposite (m : Macro) (wf : m.WellFormed) (opp : OldOpposite T.oldLetters m) (s : Bool) (σ : ℕ → ℕ)
    (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink) (ax hx bx g B B' e₀ : ℕ) (Y : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++ Y))
    (path : HostPath hx fs bx) (ndPath : (hx :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (whx : macroWord m hx = [(T.L.host,false)])
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx) :
    OldOpposite T.oldLetters (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) := by
  unfold passOpt
  split
  · exact opp
  rename_i hfs
  have sub : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ribIn : ∀ x ∈ hx :: fs.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := by
    intro x hx'
    refine m.portList_mem wf sub ?_
    rw [portList_cons]
    rcases List.mem_cons.mp hx' with h | hx'
    · rw [h]
      simp [cornerNode]
    · obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx'
      refine List.mem_append_right _ ?_
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx')
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
  have Isub : ∀ x ∈ hx :: pathInternal fs, x ∈ hx :: fs.flatMap leafRibbons := by
    intro x hx'
    rcases List.mem_cons.mp hx' with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((pathInternal_sublist fs).subset h)
  have INd : (hx :: pathInternal fs).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndPath).1 ((pathInternal_sublist fs).subset h),
      (List.nodup_cons.mp ndPath).2.sublist (pathInternal_sublist fs)⟩
  have ndF : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup := by
    have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs)) =
        ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ (hx :: pathInternal fs) := by simp
    rw [e]
    exact List.nodup_append.mpr ⟨ndFresh,INd,fun a ha b hb eq => freshNew a ha (eq ▸ ribIn b (Isub b hb))⟩
  have notOld : ∀ e ∈ hx :: pathInternal fs, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters := by
    intro e he
    rcases List.mem_cons.mp he with h | he
    · rw [h,whx]
      exact ⟨_,List.mem_singleton_self _,T.physicalLetters.2.2⟩
    · rcases pathInternal_mem fs he with ho | hl
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho
        rw [hostsOld f hf]
        exact ⟨_,List.mem_singleton_self _,T.physicalLetters.2.2⟩
      · obtain ⟨f,hf,hl⟩ := List.mem_flatMap.mp hl
        rw [(shapes f hf).chain.1 e hl]
        exact ⟨_,List.mem_singleton_self _,T.strand_notOld f.shore⟩
  have wℓ : ∃ x ∈ macroWord m (linkEnd rx Lx), x.1 ∉ T.oldLetters := by
    rw [cw.1 _ (linkEnd_mem rx Lx)]
    exact ⟨_,List.mem_singleton_self _,T.strand_notOld s⟩
  exact T.passStep_opposite m wf opp s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ hfs sub path ndF
    (freshNew g (by simp)) wℓ notOld

end ReplayTable

end SymPlGH.Record.Direct
