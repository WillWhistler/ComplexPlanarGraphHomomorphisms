module

public import SymPlGH.Even.Direct.CornerPass
public import SymPlGH.Even.Direct.DrawingStep

/-!
# The ribbons of a renamed and shifted host path

See Section 14. After a corner passes a host path `fs` from `h₀` to
`b`, the path is `fs' = shiftPath a h₀ (fs.map (renameLeaf σ))`: the same leaves, their old ribbons
renamed by `σ`, from `a` to `h₀`. Its internal ribbons are those of `fs`, its old ribbons the images of
those of `fs`, and its ribbons are `h₀`, the internal ribbons and the renamed old ribbons.

* `pathInternal_shift`, `pathInternal_rename`, `leafOld_shift`, `leafOld_rename`.
* `leafRibbons_perm`: the ribbons of a path are its last host ribbon, its internal and its old ribbons.
* `mem_shiftPath`: a leaf of the shifted path is a leaf of the path with other host ribbons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH.Record.Direct.ReplayTable

/-- Members of the two parts of a list with no repeats are distinct. -/
theorem nodup_append_disj {l₁ l₂ : List ℕ} (h : (l₁ ++ l₂).Nodup) ⦃a : ℕ⦄ (ha : a ∈ l₁) ⦃b : ℕ⦄ (hb : b ∈ l₂) : a ≠ b :=
  (List.nodup_append.mp h).2.2 a ha b hb

/-- Renaming the leaves keeps a host path. -/
theorem hostPath_rename (σ : ℕ → ℕ) : ∀ (fs : List FringeLeaf) (start finish : ℕ),
    HostPath start fs finish → HostPath start (fs.map (renameLeaf σ)) finish
  | [], _, _, h => h
  | f :: rest, _, finish, ⟨hin,path⟩ => ⟨hin,hostPath_rename σ rest f.hostOut finish path⟩

/-- Renaming the leaves keeps the internal ribbons. -/
theorem pathInternal_rename (σ : ℕ → ℕ) : ∀ fs : List FringeLeaf, pathInternal (fs.map (renameLeaf σ)) = pathInternal fs
  | [] => rfl
  | [f] => by simp [pathInternal,renameLeaf,linkLegs_rename]
  | f :: g :: rest => by
      have := pathInternal_rename σ (g :: rest)
      simp only [List.map_cons] at this
      simp only [List.map_cons,pathInternal]
      rw [this]
      simp [renameLeaf,linkLegs_rename]

/-- Shifting a path keeps the internal ribbons. -/
theorem pathInternal_shift (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ), pathInternal (shiftPath a h fs) = pathInternal fs
  | [], _ => rfl
  | [f], _ => rfl
  | f :: g :: rest, a => by
      have := pathInternal_shift h (g :: rest) g.hostIn
      cases rest with
      | nil => rfl
      | cons k rest' =>
          simp only [shiftPath,pathInternal] at this ⊢
          rw [this]

/-- The old ribbons of a renamed leaf are the renamed old ribbons. -/
theorem leafOld_renameLeaf (σ : ℕ → ℕ) (f : FringeLeaf) : leafOld (renameLeaf σ f) = (leafOld f).map σ := by
  simp [leafOld,renameLeaf,List.map_flatMap,List.flatMap_map]

/-- The old ribbons of renamed leaves are the renamed old ribbons. -/
theorem leafOld_rename (σ : ℕ → ℕ) (fs : List FringeLeaf) :
    (fs.map (renameLeaf σ)).flatMap leafOld = (fs.flatMap leafOld).map σ := by
  simp [List.flatMap_map,leafOld_renameLeaf,List.map_flatMap]

/-- Shifting a path keeps the old ribbons. -/
theorem leafOld_shift (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ), (shiftPath a h fs).flatMap leafOld = fs.flatMap leafOld
  | [], _ => rfl
  | [f], _ => rfl
  | f :: g :: rest, a => by
      have := leafOld_shift h (g :: rest) g.hostIn
      simp only [shiftPath,List.flatMap_cons] at this ⊢
      rw [this]
      rfl

/-- The last host ribbon of a path. -/
def pathFinish (start : ℕ) (fs : List FringeLeaf) : ℕ := (fs.getLast?.map FringeLeaf.hostOut).getD start

/-- **The ribbons of a path** are its last host ribbon, its internal ribbons and its old ribbons. -/
theorem leafRibbons_perm : ∀ (fs : List FringeLeaf) (start : ℕ), fs ≠ [] →
    (fs.flatMap leafRibbons).Perm (pathFinish start fs :: (pathInternal fs ++ fs.flatMap leafOld))
  | [], _, ne => absurd rfl ne
  | [f], _, _ => by
      rw [List.perm_iff_count]
      intro x
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,leafRibbons,pathFinish,pathInternal,leafOld,
        List.getLast?_singleton,Option.map_some,Option.getD_some,List.count_cons,List.count_append]
      omega
  | f :: g :: rest, start, _ => by
      have ih := List.perm_iff_count.mp (leafRibbons_perm (g :: rest) start (List.cons_ne_nil _ _))
      have fin : pathFinish start (f :: g :: rest) = pathFinish start (g :: rest) := by
        simp [pathFinish,List.getLast?_cons_cons]
      rw [fin,List.perm_iff_count]
      intro x
      have := ih x
      simp only [List.flatMap_cons,pathInternal,leafRibbons,leafOld,List.count_cons,List.count_append] at this ⊢
      omega

/-- The end of a host path is its finish. -/
theorem pathFinish_of_hostPath : ∀ (fs : List FringeLeaf) (start finish : ℕ), HostPath start fs finish →
    pathFinish start fs = finish
  | [], _, _, h => h.symm
  | [f], _, _, ⟨_,h⟩ => by
      have e : _ = f.hostOut := h
      simp [pathFinish,e]
  | f :: g :: rest, start, finish, ⟨_,path⟩ => by
      have := pathFinish_of_hostPath (g :: rest) f.hostOut finish path
      simp only [pathFinish,List.getLast?_cons_cons] at this ⊢
      exact this

/-- The end of a shifted nonempty path is the new end. -/
theorem pathFinish_shift (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ), fs ≠ [] → pathFinish a (shiftPath a h fs) = h
  | [], _, ne => absurd rfl ne
  | [f], _, _ => rfl
  | f :: g :: rest, a, _ => by
      have := pathFinish_shift h (g :: rest) g.hostIn (List.cons_ne_nil _ _)
      simp only [shiftPath,pathFinish,List.getLast?_cons] at this ⊢
      cases rest <;> simp_all [shiftPath,List.getLast?_cons]

/-- A leaf of a shifted path is a leaf of the path with other host ribbons, its host output being the
end of the shifted path or the host output of the leaf. -/
theorem mem_shiftPath (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ) (f' : FringeLeaf), f' ∈ shiftPath a h fs →
    ∃ f ∈ fs, ∃ x y, f' = { f with hostIn := x, hostOut := y } ∧ (y = h ∨ y = f.hostOut)
  | [], _, _, hf => absurd hf (by simp [shiftPath])
  | [f], a, _, hf => by
      simp only [shiftPath,List.mem_singleton] at hf
      exact ⟨f,List.mem_singleton_self f,a,h,hf,Or.inl rfl⟩
  | f :: g :: rest, a, f', hf => by
      simp only [shiftPath,List.mem_cons] at hf
      rcases hf with hf | hf
      · exact ⟨f,List.mem_cons_self,a,f.hostOut,by rw [hf],Or.inr rfl⟩
      · obtain ⟨f₀,hf₀,x,y,e,hy⟩ := mem_shiftPath h (g :: rest) g.hostIn f' hf
        exact ⟨f₀,List.mem_cons_of_mem _ hf₀,x,y,e,hy⟩

/-- Shifting a nonempty path gives a nonempty path. -/
theorem shiftPath_ne_nil (h a : ℕ) : ∀ fs : List FringeLeaf, fs ≠ [] → shiftPath a h fs ≠ []
  | [], ne => absurd rfl ne
  | [_], _ => by simp [shiftPath]
  | _ :: _ :: _, _ => by simp [shiftPath]

/-- The `y`-names and later legs of a link chain are ports of its nodes. -/
theorem linkNodes_cover (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    ∀ x ∈ links.flatMap (fun l => [l.1,l.2.1]) ++ (linkLegs prev links).tail, x ∈ portList (linkNodes label prev links)
  | _, [], x, hx => by simp [linkLegs] at hx
  | prev, (y₁,y₂,next,fr) :: rest, x, hx => by
      have ih := linkNodes_cover label next rest
      obtain ⟨t,ht⟩ : ∃ t, linkLegs next rest = next :: t := ⟨_,linkLegs_eq_cons_tail next rest⟩
      have here : ∀ z, z = y₁ ∨ z = y₂ ∨ z = next → z ∈ ((if fr then stripNode label prev y₁ y₂ next
          else stripNode label next y₁ y₂ prev).2.map Prod.fst) := by
        intro z hz
        cases fr <;> simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
          List.mem_cons,List.not_mem_nil,or_false] <;> tauto
      have shape : portList (linkNodes label prev ((y₁,y₂,next,fr) :: rest)) =
          ((if fr then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev).2.map Prod.fst) ++
            portList (linkNodes label next rest) := by
        cases fr <;> rfl
      rw [shape,List.mem_append]
      have hx' : x = y₁ ∨ x = y₂ ∨ x ∈ rest.flatMap (fun l => [l.1,l.2.1]) ∨ x = next ∨ x ∈ t := by
        simp only [List.flatMap_cons,linkLegs,ht,List.tail_cons,List.mem_append,List.mem_cons,List.not_mem_nil,
          or_false] at hx
        tauto
      rcases hx' with h | h | h | h | h
      · exact Or.inl (here x (Or.inl h))
      · exact Or.inl (here x (Or.inr (Or.inl h)))
      · exact Or.inr (ih x (List.mem_append_left _ h))
      · exact Or.inl (here x (Or.inr (Or.inr h)))
      · exact Or.inr (ih x (List.mem_append_right _ (by rw [ht]; exact h)))

/-- Every leaf ribbon is a port of the nodes of the leaf. -/
theorem leafRibbons_ports {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) :
    ∀ x ∈ leafRibbons f, x ∈ portList (FringeLeaf.nodes T f) := by
  intro x hx
  simp only [leafRibbons,List.mem_cons,List.mem_append] at hx
  simp only [FringeLeaf.nodes,portList,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    List.mem_append,decoderNode,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  have cover := linkNodes_cover (T.strip f.shore) f.leg f.links
  rcases hx with h | h | h | h
  · right; right; right; right; exact h
  · left; left; exact h
  · rw [linkLegs_eq_cons_tail] at h
    rcases List.mem_cons.mp h with h | h
    · left; right; exact h
    · right; left; exact cover x (List.mem_append_right _ h)
  · right; left; exact cover x (List.mem_append_left _ h)

/-- A fringe leaf with all its ribbons renamed by `ρ`. -/
def FringeLeaf.renameAll (ρ : ℕ → ℕ) (f : FringeLeaf) : FringeLeaf :=
  ⟨f.shore,f.decoder,ρ f.input,ρ f.leg,f.links.map (fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2)),ρ f.hostIn,ρ f.hostOut⟩

/-- Renaming the link nodes renames the chain. -/
theorem linkNodes_renameAll (ρ : ℕ → ℕ) (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    (linkNodes label prev links).map (renameNode ρ) =
      linkNodes label (ρ prev) (links.map fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2))
  | _, [] => rfl
  | prev, (y₁,y₂,next,fr) :: rest => by
      simp only [linkNodes,List.map_cons]
      rw [linkNodes_renameAll ρ label next rest]
      cases fr <;> rfl

/-- Renaming a link chain renames its end. -/
theorem linkEnd_renameAll (ρ : ℕ → ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    linkEnd (ρ prev) (links.map fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2)) = ρ (linkEnd prev links)
  | _, [] => rfl
  | _, (_,_,next,_) :: rest => linkEnd_renameAll ρ next rest

/-- Renaming the nodes of a fringe leaf gives the nodes of the renamed leaf. -/
theorem fringeNodes_renameAll {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ρ : ℕ → ℕ) (f : FringeLeaf) :
    (FringeLeaf.nodes T f).map (renameNode ρ) = FringeLeaf.nodes T (f.renameAll ρ) := by
  simp only [FringeLeaf.nodes,FringeLeaf.renameAll,List.map_cons,List.map_append,linkNodes_renameAll,
    List.map_nil,linkEnd_renameAll,renameNode,decoderNode,cornerNode]

/-- The end of a link chain is its last leg. -/
theorem linkEnd_getLastD : ∀ (prev : ℕ) (links : List StripLink), linkEnd prev links = (linkLegs prev links).getLastD prev
  | _, [] => rfl
  | prev, (_,_,next,_) :: rest => by
      simp only [linkEnd,linkLegs,List.getLastD_cons]
      rw [linkEnd_getLastD next rest,linkLegs_eq_cons_tail next rest,List.getLastD_cons,List.getLastD_cons]

/-- The legs of a link chain are its legs before the end followed by the end. -/
theorem linkLegs_dropLast_end (prev : ℕ) (links : List StripLink) :
    linkLegs prev links = (linkLegs prev links).dropLast ++ [linkEnd prev links] := by
  rw [linkEnd_getLastD,linkLegs_eq_cons_tail]
  exact cons_eq_dropLast_getLastD prev _ prev

/-- Up to permutation, the ports of the link nodes of a chain are its legs without the last, its
    legs without the first, and the `y`-names of its links. -/
theorem linkNodes_portList (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    (portList (linkNodes label prev links)).Perm
      ((linkLegs prev links).dropLast ++ ((linkLegs prev links).tail ++ links.flatMap fun l => [l.1,l.2.1]))
  | _, [] => by simp [linkNodes,portList,linkLegs]
  | prev, (y₁,y₂,next,fr) :: rest => by
      have ih := List.perm_iff_count.mp (linkNodes_portList label next rest)
      obtain ⟨t,ht⟩ : ∃ t, linkLegs next rest = next :: t := ⟨_,linkLegs_eq_cons_tail next rest⟩
      rw [List.perm_iff_count]
      intro x
      have := ih x
      rw [ht] at this
      have shape : portList (linkNodes label prev ((y₁,y₂,next,fr) :: rest)) =
          ((if fr then stripNode label prev y₁ y₂ next else stripNode label next y₁ y₂ prev).2.map Prod.fst) ++
            portList (linkNodes label next rest) := by
        cases fr <;> rfl
      have legs : linkLegs prev ((y₁,y₂,next,fr) :: rest) = prev :: next :: t := by
        simp only [linkLegs]; rw [ht]
      rw [shape,legs,List.dropLast_cons_cons]
      simp only [List.tail_cons,List.flatMap_cons,List.count_append,List.count_cons] at this ⊢
      cases fr <;> simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,List.count_cons,
        List.count_nil] <;> omega

/-- Up to permutation, the ports of the nodes of a fringe leaf are its host input and output, the
    legs of its links twice, and its old ribbons. -/
theorem leafNodes_portList {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) :
    (portList (FringeLeaf.nodes T f)).Perm
      (f.hostIn :: f.hostOut :: (linkLegs f.leg f.links ++ (linkLegs f.leg f.links ++ leafOld f))) := by
  have chain := List.perm_iff_count.mp (linkNodes_portList (T.strip f.shore) f.leg f.links)
  rw [List.perm_iff_count]
  intro x
  have c := chain x
  have s₁ := congrArg (fun l => List.count x l) (linkLegs_dropLast_end f.leg f.links)
  have s₂ := congrArg (fun l => List.count x l) (linkLegs_eq_cons_tail f.leg f.links)
  simp only [List.count_append,List.count_cons,List.count_nil] at s₁ s₂
  simp only [FringeLeaf.nodes,portList,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    decoderNode,cornerNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,leafOld] at c ⊢
  omega

/-- Up to permutation, the ports of the nodes of a nonempty host path are its start and finish, its
    internal ribbons twice, and the old ribbons of its leaves. -/
theorem pathNodes_portList {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (fs : List FringeLeaf) (start finish : ℕ), HostPath start fs finish → fs ≠ [] →
      (portList (fs.flatMap (FringeLeaf.nodes T))).Perm
        (start :: finish :: (pathInternal fs ++ (pathInternal fs ++ fs.flatMap leafOld)))
  | [], _, _, _, ne => absurd rfl ne
  | [f], start, finish, ⟨hin,hout⟩, _ => by
      have e : finish = f.hostOut := hout
      subst e; subst hin
      simpa [pathInternal] using leafNodes_portList T f
  | f :: g :: rest, start, finish, ⟨hin,path⟩, _ => by
      have ih := List.perm_iff_count.mp (pathNodes_portList T (g :: rest) f.hostOut finish path (List.cons_ne_nil _ _))
      have lf := List.perm_iff_count.mp (leafNodes_portList T f)
      rw [List.perm_iff_count]
      intro x
      have h₁ := ih x
      have h₂ := lf x
      have split : portList ((f :: g :: rest).flatMap (FringeLeaf.nodes T)) =
          portList (FringeLeaf.nodes T f) ++ portList ((g :: rest).flatMap (FringeLeaf.nodes T)) := by
        simp [portList,List.flatMap_append]
      rw [split,List.count_append,h₁,h₂,← hin]
      simp only [pathInternal,List.flatMap_cons,List.count_cons,List.count_append]
      omega

/-- **The internal ribbons of a corner and the host path after it have both ports in the region.** -/
theorem cornerPath_internal_count {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (label ℓ a h₀ b : ℕ)
    (fs : List FringeLeaf) (path : HostPath h₀ fs b) (fsne : fs ≠ []) (nd : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (ℓOut : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOut : a ∉ h₀ :: fs.flatMap leafRibbons) :
    ∀ x ∈ h₀ :: pathInternal fs,
      (portList (cornerNode label ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))).count x = 2 := by
  intro x hx
  have perm := leafRibbons_perm fs h₀ fsne
  rw [pathFinish_of_hostPath fs h₀ b path] at perm
  have nd' : (h₀ :: b :: (pathInternal fs ++ fs.flatMap leafOld)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp nd).1 (perm.symm.subset h),
      perm.nodup_iff.mp (List.nodup_cons.mp nd).2⟩
  have inRib : ∀ y ∈ h₀ :: b :: (pathInternal fs ++ fs.flatMap leafOld), y ∈ h₀ :: fs.flatMap leafRibbons :=
    fun y hy => by
      rcases List.mem_cons.mp hy with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (perm.symm.subset h)
  have xIn : x ∈ h₀ :: b :: (pathInternal fs ++ fs.flatMap leafOld) := by
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have xℓ : ℓ ≠ x := fun h => ℓOut (h ▸ inRib x xIn)
  have xa : a ≠ x := fun h => aOut (h ▸ inRib x xIn)
  have ports := List.perm_iff_count.mp (pathNodes_portList T fs h₀ b path fsne) x
  have split : portList (cornerNode label ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) =
      [ℓ,a,h₀] ++ portList (fs.flatMap (FringeLeaf.nodes T)) := by
    simp [portList,cornerNode]
  rw [split,List.count_append,ports]
  obtain ⟨h₀Out,nd₂⟩ := List.nodup_cons.mp nd'
  obtain ⟨bOut,nd₃⟩ := List.nodup_cons.mp nd₂
  obtain ⟨ndPI,ndO,-⟩ := List.nodup_append.mp nd₃
  have dis := nodup_append_disj nd₃
  have cnt : ∀ (l : List ℕ) (y : ℕ), l.Nodup → l.count y = if y ∈ l then 1 else 0 := fun l y ndl => by
    split_ifs with h
    · exact List.count_eq_one_of_mem ndl h
    · exact List.count_eq_zero_of_not_mem h
  simp only [List.count_cons,List.count_nil,List.count_append,cnt _ x ndPI,cnt _ x ndO]
  rcases List.mem_cons.mp hx with rfl | h
  · have n1 : x ∉ pathInternal fs := fun h => h₀Out (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have n2 : x ∉ fs.flatMap leafOld := fun h => h₀Out (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have n3 : b ≠ x := fun h => h₀Out (h ▸ List.mem_cons_self)
    simp [n1,n2,n3,xℓ,xa]
  · have n2 : x ∉ fs.flatMap leafOld := fun h' => dis h h' rfl
    have n3 : b ≠ x := fun h' => bOut (h' ▸ List.mem_append_left _ h)
    have n4 : h₀ ≠ x := fun h' => h₀Out (h' ▸ List.mem_cons_of_mem _ (List.mem_append_left _ h))
    simp [h,n2,n3,n4,xℓ,xa]

end SymPlGH.Record.Direct
