module

public import SymPlGH.Even.Direct.ClearStem
public import SymPlGH.Even.Direct.DrawingSame

/-!
# The corner pass keeps the drawing well formed

See Section 14. When the corner
`(ℓ; a → h₀)` of the shore `s` passes the host path `fs` from `h₀` to `b` with one bundled strip
(`macroDenote_bundlePass`), the region of the corner and the path has the ports `ℓ, a, b` and the old
ribbons of the leaves on its boundary, each once, and its internal ribbons `h₀` and the inner ribbons
of the path twice; the new region (the two grouping junctions, the strip, the renamed path from `a` to
`h₀` and the corner `(g; h₀ → b)`) has the same boundary and its new ribbons twice. So the rewritten
drawing is well formed.

* `Macro.address_lt`: the address of a ribbon is an address of the word program.
* `ReplayTable.wellFormed_bundlePass`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The address of a ribbon of the drawing lies inside its program. -/
theorem Macro.address_lt (m : Macro) (wf : m.WellFormed) (e : ℕ) (he : e ∈ m.2.1.map Prod.fst) :
    m.address e < m.1.length := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  have lk : m.2.1.lookup r.1 = some r.2 := lookup_of_mem_nodup _ wf.names r.1 r.2 hr
  simp only [Macro.address,lk,Option.getD_some]
  exact wf.addresses r hr

/-- The ribbons of a node of a well-formed drawing are ribbons of the drawing. -/
theorem Macro.portList_mem (m : Macro) (wf : m.WellFormed) {R : List MacroVertex} (sub : R.Subperm m.2.2)
    {x : ℕ} (hx : x ∈ portList R) : x ∈ m.2.1.map Prod.fst := by
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact wf.ports v (sub.subset hv) p hp'

/-- Every node of a chain of strips carries the strip label. -/
theorem linkNodes_label (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes label prev links,
    v.1 = .inl label
  | _, [], v, hv => absurd hv List.not_mem_nil
  | prev, (y₁,y₂,next,fr) :: rest, v, hv => by
      simp only [linkNodes,List.mem_cons] at hv
      rcases hv with rfl | hv
      · cases fr <;> rfl
      · exact linkNodes_label label next rest v hv

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner pass keeps the drawing well formed** (Section 14). -/
theorem wellFormed_bundlePass (m : Macro) (wf : m.WellFormed) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ w : ℕ)
    (sub : (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2)
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (hwlen : w < m.1.length) (helen : e₀ < m.1.length) :
    (m.replaceRegion (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) (h₀ :: pathInternal fs)
      (bundlePassFresh m σ (fs.flatMap leafOld) ℓ g B B' w (h₀ :: pathInternal fs))).WellFormed := by
  set olds := fs.flatMap leafOld with holds
  set PI := pathInternal fs with hPI
  set ξ := pathCrossings fs with hξ
  have ribPerm := leafRibbons_perm fs h₀ fsne
  rw [pathFinish_of_hostPath fs h₀ b pathOld] at ribPerm
  have nd' : (h₀ :: b :: (PI ++ olds)).Nodup := by
    have := List.nodup_cons.mp ndOld
    exact List.nodup_cons.mpr ⟨fun h => this.1 (ribPerm.symm.subset h),ribPerm.nodup_iff.mp this.2⟩
  obtain ⟨h₀Out,nd₂⟩ := List.nodup_cons.mp nd'
  obtain ⟨bOut,nd₃⟩ := List.nodup_cons.mp nd₂
  obtain ⟨ndPI,ndO,-⟩ := List.nodup_append.mp nd₃
  have disPO := nodup_append_disj nd₃
  have inRib : ∀ y ∈ h₀ :: b :: (PI ++ olds), y ∈ h₀ :: fs.flatMap leafRibbons := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ribPerm.symm.subset hy)
  have ξfst : ξ.map Prod.fst = (pathCrossings fs).map Prod.fst := rfl
  have ξperm : (ξ.map Prod.fst).Perm olds := pathCrossings_perm fs
  have renPath : HostPath h₀ (fs.map (renameLeaf σ)) b := hostPath_rename σ fs h₀ b pathOld
  have shifted : HostPath a (shiftPath a h₀ (fs.map (renameLeaf σ))) h₀ :=
    hostPath_shift h₀ _ h₀ b a (by simpa using fsne) renPath
  have shiftNe : shiftPath a h₀ (fs.map (renameLeaf σ)) ≠ [] := shiftPath_ne_nil h₀ a _ (by simpa using fsne)
  have newPath := pathNodes_portList T _ a h₀ shifted shiftNe
  rw [pathInternal_shift,pathInternal_rename,leafOld_shift,leafOld_rename] at newPath
  set Bd := ℓ :: a :: b :: olds with hBd
  set I := h₀ :: PI with hI
  have freshNames := bundlePassFresh_names m σ olds ℓ g B B' w I
  have regionPorts : ∀ y ∈ portList (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)),
      y ∈ m.2.1.map Prod.fst := fun y hy => m.portList_mem wf sub hy
  have portsR : (portList (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))).Perm
      (I ++ (I ++ Bd)) := by
    rw [portList_cons]
    refine (List.Perm.append_left _ (pathNodes_portList T fs h₀ b pathOld fsne)).trans ?_
    rw [List.perm_iff_count]
    intro x
    simp only [hI,hBd,cornerNode,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.count_append,List.count_cons,List.count_nil,← hPI,← holds]
    omega
  have bundlePerm := List.perm_iff_count.mp
    (portList_bundle (T.strip s) e₀ w B B' ℓ g σ ξ)
  have ξrev : (ξ.reverse.map fun p => σ p.1).Perm (olds.map σ) := by
    have : (ξ.reverse.map fun p => σ p.1) = ((ξ.map Prod.fst).map σ).reverse := by
      simp [List.map_reverse,Function.comp_def]
    rw [this]
    exact (List.reverse_perm _).trans (ξperm.map σ)
  have portsR' : (portList (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w)).Perm
      ((bundlePassFresh m σ olds ℓ g B B' w I).map Prod.fst ++
        ((bundlePassFresh m σ olds ℓ g B B' w I).map Prod.fst ++ Bd)) := by
    rw [freshNames]
    unfold bundlePassNodes
    rw [portList_append,portList_append,
      show portList [cornerNode (T.L.corner s) g h₀ b] = [g,h₀,b] by simp [portList,cornerNode]]
    rw [List.perm_iff_count]
    intro x
    have c₁ := bundlePerm x
    have c₂ := List.perm_iff_count.mp newPath x
    have c₃ := List.perm_iff_count.mp ξperm x
    have c₄ := List.perm_iff_count.mp ξrev x
    simp only [List.count_append,List.count_cons,List.count_nil,← hPI,← holds,← hξ] at c₁ c₂ c₃ c₄ ⊢
    simp only [hI,hBd,List.count_append,List.count_cons,List.count_nil]
    omega
  have IBd : ∀ x ∈ I, x ∉ Bd := by
    intro x hx hb
    have xIn : x ∈ h₀ :: b :: (PI ++ olds) := by
      rcases List.mem_cons.mp hx with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    simp only [hBd,List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · exact ℓOld (inRib _ xIn)
    · exact aOld (inRib _ xIn)
    · rcases List.mem_cons.mp hx with h | h
      · exact h₀Out (by rw [← h]; exact List.mem_cons_self)
      · exact bOut (List.mem_append_left _ h)
    · rcases List.mem_cons.mp hx with rfl | h
      · exact h₀Out (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
      · exact disPO h hb rfl
  have BdNames : ∀ x ∈ Bd, x ∈ m.2.1.map Prod.fst := fun x hx =>
    regionPorts x (portsR.symm.subset (List.mem_append_right _ (List.mem_append_right _ hx)))
  refine Macro.wellFormed_replaceRegion_ports m wf _ _ I _ sub Bd portsR portsR' (List.nodup_cons.mpr
      ⟨fun h => h₀Out (List.mem_cons_of_mem _ (List.mem_append_left _ h)),ndPI⟩) ?_ IBd ?_ ?_ ?_ ?_
  · rw [freshNames]; exact ndFresh
  · intro x hx hb
    rw [freshNames] at hx
    rcases List.mem_append.mp hx with h | h
    · exact freshNew x (List.mem_append_left _ h) (BdNames x hb)
    · rcases List.mem_cons.mp h with rfl | h
      · exact freshNew _ (by simp) (BdNames _ hb)
      rcases List.mem_cons.mp h with rfl | h
      · exact freshNew _ (by simp) (BdNames _ hb)
      rcases List.mem_cons.mp h with rfl | h
      · exact freshNew _ (by simp) (BdNames _ hb)
      · exact IBd x h hb
  · intro x hx hN
    rw [freshNames] at hx
    rcases List.mem_append.mp hx with h | h
    · exact absurd hN (freshNew x (List.mem_append_left _ h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hN (freshNew _ (by simp))
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hN (freshNew _ (by simp))
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hN (freshNew _ (by simp))
      · exact h
  · intro r hr
    simp only [bundlePassFresh,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with ⟨e,he,rfl⟩ | (rfl | rfl | rfl) | ⟨e,he,rfl⟩
    · exact m.address_lt wf e (regionPorts e (portsR.symm.subset (List.mem_append_right _
        (List.mem_append_right _ (by simp [hBd,he])))))
    · exact m.address_lt wf ℓ (BdNames ℓ (by simp [hBd]))
    · exact hwlen
    · exact hwlen
    · exact m.address_lt wf e (regionPorts e (portsR.symm.subset (List.mem_append_left _ he)))
  · intro v hv recipe hr
    unfold bundlePassNodes at hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at hv
    rcases hv with (rfl | rfl | rfl) | ⟨f,-,hf⟩ | rfl
    · cases hr; exact ⟨⟨helen,helen⟩,hwlen⟩
    · simp [stripNode] at hr
    · cases hr; exact ⟨⟨helen,helen⟩,hwlen⟩
    · simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append] at hf
      rcases hf with rfl | hf | hf
      · simp [decoderNode] at hr
      · rw [linkNodes_label _ _ _ v hf] at hr; cases hr
      · rcases hf with rfl | hf
        · simp [cornerNode] at hr
        · exact absurd hf List.not_mem_nil
    · simp [cornerNode] at hr

end ReplayTable

end SymPlGH.Record.Direct
