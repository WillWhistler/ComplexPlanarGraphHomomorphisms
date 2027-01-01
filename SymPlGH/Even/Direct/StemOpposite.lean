module

public import SymPlGH.Even.Direct.StemPlanar
public import SymPlGH.Even.Direct.StemMerge

/-!
# The two ends of the old ribbons after a stem contraction

Lemmas 14.8 and 14.23. In the stem region of a corner every port
carries the flag `false` except the `Y₂` port of each strip (`stemRegion_ports`). So when the stem contracts, every
surviving ribbon of old letters keeps a port with each flag (`mergeStem_opposite`): a `Y₁` ribbon loses its `false`
port in the strip and receives the `false` port of its `Y₂`; every other surviving ribbon of old letters keeps both
ports; the host ribbons carry the host letter, which is not old.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ports of a chain of strips: the `Y₂` ports carry `true`, the legs and the `Y₁` ports `false`. -/
theorem linkNodes_portFlags (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    ∀ q ∈ (linkNodes label prev links).flatMap Prod.snd,
      (q.2 = true → q.1 ∈ links.map fun l => l.2.1) ∧
      (q.2 = false → q.1 ∈ linkLegs prev links ∨ q.1 ∈ links.map fun l => l.1)
  | _, [], q, hq => by simp [linkNodes] at hq
  | prev, (y₁,y₂,next,fromRoot) :: rest, q, hq => by
      have hn : next ∈ linkLegs next rest := by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self
      simp only [linkNodes,List.flatMap_cons,List.mem_append] at hq
      rcases hq with hq | hq
      · cases fromRoot <;>
          simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hq <;>
          rcases hq with h | h | h | h <;> subst h <;> simp [linkLegs,hn]
      · obtain ⟨h₁,h₂⟩ := linkNodes_portFlags label next rest q hq
        refine ⟨fun e => by simp [h₁ e],fun e => ?_⟩
        rcases h₂ e with h | h
        · simp [linkLegs,h]
        · simp [h]

/-- **The ports of a stem region** (Section 14): the `Y₂` ports carry `true`; every other port carries `false` and is a
leg, a `Y₁` ribbon, or one of the two host ribbons of the corner. -/
theorem stemRegion_ports (s : Bool) (r₀ a b : ℕ) (links : List StripLink) :
    ∀ q ∈ (T.stemRegion s r₀ a b links).flatMap Prod.snd,
      (q.2 = true → q.1 ∈ links.map fun l => l.2.1) ∧
      (q.2 = false → q.1 ∈ linkLegs r₀ links ∨ q.1 ∈ (links.map fun l => l.1) ∨ q.1 = a ∨ q.1 = b) := by
  intro q hq
  simp only [stemRegion,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.mem_append,List.append_nil]
    at hq
  rcases hq with hq | hq | hq
  · simp only [copyNode,List.map_cons,List.map_nil,List.mem_singleton] at hq
    subst hq; simp [head_mem_linkLegs]
  · obtain ⟨h₁,h₂⟩ := linkNodes_portFlags (T.strip s) r₀ links q hq
    refine ⟨h₁,fun e => ?_⟩
    rcases h₂ e with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [linkEnd_mem]

/-- The `Y₂` port of every strip of a chain. -/
theorem linkNodes_y₂ (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links,
    ∃ v ∈ linkNodes label prev links, (l.2.1,true) ∈ v.2
  | _, [], _, hl => absurd hl List.not_mem_nil
  | prev, (y₁,y₂,next,fromRoot) :: rest, l, hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨_,List.mem_cons_self,?_⟩
        cases fromRoot <;> simp [stripNode]
      · obtain ⟨v,hv,hp⟩ := linkNodes_y₂ label next rest l hl
        exact ⟨v,List.mem_cons_of_mem _ hv,hp⟩

/-- **The two ends of the old ribbons after a stem contraction** (Section 14). -/
theorem mergeStem_opposite (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ a b : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : m.2.2.Perm (T.stemRegion s r₀ a b links ++ X))
    (nd : (a :: b :: (linkLegs r₀ links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    (wa : macroWord m a = [(T.L.host,false)])
    (opp : ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd) :
    ∀ e ∈ (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)).2.1.map Prod.fst,
      (∀ x ∈ macroWord (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)) e,
        x.1 ∈ T.oldLetters) →
      (e,false) ∈ (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)).2.2.flatMap
        Prod.snd ∧
      (e,true) ∈ (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)).2.2.flatMap
        Prod.snd := by
  set R := T.stemRegion s r₀ a b links with hR
  set ρ := mergeRename (stemPairs a b links) with hρ
  set Y₁ := links.map fun l => l.1 with hY₁
  set Y₂ := links.map fun l => l.2.1 with hY₂
  -- the names of the stem are distinct
  have ys : (chainYs links).Perm (Y₁ ++ Y₂) := by
    rw [List.perm_iff_count]; intro y
    have := count_flatMap_pair links y
    simp only [chainYs,List.count_append] at this ⊢
    exact this
  have nd' : (a :: b :: (linkLegs r₀ links ++ (Y₁ ++ Y₂))).Nodup :=
    (List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left _ ys))).nodup_iff.mp nd
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd'
  obtain ⟨⟨ab,aL,aY₁,aY₂⟩,⟨bL,bY₁,bY₂⟩,ndL⟩ := nd'
  obtain ⟨-,ndY,disjLY⟩ := List.nodup_append.mp ndL
  obtain ⟨ndY₁,ndY₂,disjY⟩ := List.nodup_append.mp ndY
  have pairsNd : ((stemPairs a b links).map Prod.fst ++ (stemPairs a b links).map Prod.snd).Nodup := by
    have e : ((stemPairs a b links).map Prod.fst ++ (stemPairs a b links).map Prod.snd).Perm
        (a :: b :: (Y₁ ++ Y₂)) := by
      simp only [stemPairs,List.map_cons,List.map_map,Function.comp_def,List.cons_append]
      exact List.Perm.cons _ (List.perm_middle)
    refine e.nodup_iff.mpr ?_
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or]
    exact ⟨⟨ab,aY₁,aY₂⟩,⟨bY₁,bY₂⟩,List.nodup_append.mpr ⟨ndY₁,ndY₂,disjY⟩⟩
  -- the nodes kept and their ports
  have kept : ∀ v ∈ X, renameNode ρ v ∈
      (m.mergeRegion R (linkLegs r₀ links) (stemPairs a b links)).2.2 := by
    intro v hv
    have p := eraseAll_perm R hn
    rw [eraseAll_append_left] at p
    exact List.mem_map.mpr ⟨v,p.symm.subset hv,rfl⟩
  have lift : ∀ q ∈ X.flatMap Prod.snd, (ρ q.1,q.2) ∈
      (m.mergeRegion R (linkLegs r₀ links) (stemPairs a b links)).2.2.flatMap Prod.snd := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact List.mem_flatMap.mpr ⟨_,kept v hv,List.mem_map.mpr ⟨q,hqv,rfl⟩⟩
  have toX : ∀ q ∈ m.2.2.flatMap Prod.snd, q ∉ R.flatMap Prod.snd → q ∈ X.flatMap Prod.snd := by
    intro q hq hR'
    have := (hn.flatMap_right Prod.snd).subset hq
    rw [List.flatMap_append] at this
    exact (List.mem_append.mp this).resolve_left hR'
  have regionPorts := stemRegion_ports T s r₀ a b links
  intro e he hold
  obtain ⟨heM,heI,heS⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp he
  rw [Macro.macroWord_mergeRegion _ _ _ _ e heI heS] at hold
  obtain ⟨of,ot⟩ := opp e heM hold
  have ρe : ρ e = e := mergeRename_off_snd _ e heS
  have heY₂ : e ∉ Y₂ := fun h => heS (by simp [stemPairs,hY₂] at h ⊢; exact Or.inr h)
  have heb : e ≠ b := fun h => heS (by simp [stemPairs,h])
  by_cases hea : e = a
  · subst hea
    have := hold _ (by rw [wa]; exact List.mem_cons_self)
    exact absurd this T.physicalLetters.2.2
  by_cases heY : e ∈ Y₁
  · -- a `Y₁` ribbon
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp heY
    have tX : (l.1,true) ∈ X.flatMap Prod.snd := toX _ ot fun h => heY₂ ((regionPorts _ h).1 rfl)
    have y₂In : l.2.1 ∈ m.2.1.map Prod.fst := by
      obtain ⟨v,hv,hp⟩ := linkNodes_y₂ (T.strip s) r₀ links l hl
      have hv : v ∈ R := by
        rw [hR]; simp only [stemRegion,List.mem_cons,List.mem_append]; exact Or.inr (Or.inl hv)
      have := wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) _ hp
      simpa [Macro.ribbonNames] using this
    have y₂old : ∀ x ∈ macroWord m l.2.1, x.1 ∈ T.oldLetters := by
      rw [(cw.2 l hl).1]; exact hold
    have fX : (l.2.1,false) ∈ X.flatMap Prod.snd := toX _ (opp _ y₂In y₂old).1 fun h => by
      rcases (regionPorts _ h).2 rfl with h | h | h | h
      · exact disjLY _ h _ (List.mem_append_right _ (List.mem_map_of_mem hl)) rfl
      · exact disjY _ h _ (List.mem_map_of_mem hl) rfl |>.elim
      · exact aY₂ (h ▸ List.mem_map_of_mem hl)
      · exact bY₂ (h ▸ List.mem_map_of_mem hl)
    have ρy₂ : ρ l.2.1 = l.1 := mergeRename_snd _ pairsNd (l.1,l.2.1) (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun l : StripLink => (l.1,l.2.1)) hl))
    refine ⟨?_,?_⟩
    · have := lift _ fX; rwa [ρy₂] at this
    · have := lift _ tX; rwa [ρe] at this
  · -- every other ribbon keeps both ports
    have notR : ∀ f, (e,f) ∉ R.flatMap Prod.snd := by
      intro f h
      cases f
      · rcases (regionPorts _ h).2 rfl with h | h | h | h
        · exact heI h
        · exact heY h
        · exact hea h
        · exact heb h
      · exact heY₂ ((regionPorts _ h).1 rfl)
    refine ⟨?_,?_⟩
    · have := lift _ (toX _ of (notR false)); rwa [ρe] at this
    · have := lift _ (toX _ ot (notR true)); rwa [ρe] at this

/-- **The two ends of the old ribbons after the two contractions of a degree-two move** (Section 14). -/
theorem degreeTwoLeaf_opposite (m : Macro) (wf : m.WellFormed) (s : Bool) (rz : ℕ) (Lz : List StripLink)
    (az bz : ℕ) (ry : ℕ) (Ly : List StripLink) (ay hy : ℕ) (X₀ : List MacroVertex)
    (hn : m.2.2.Perm (T.stemRegion (!s) rz az bz Lz ++ (T.stemRegion s ry ay hy Ly ++ X₀)))
    (ndz : (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)).Nodup)
    (cwz : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rz Lz)
    (waz : macroWord m az = [(T.L.host,false)]) (wbz : macroWord m bz = [(T.L.host,false)])
    (ndy : (ay :: hy :: (linkLegs ry Ly ++ chainYs Ly)).Nodup)
    (cwy : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) ry Ly)
    (way : macroWord m ay = [(T.L.host,false)])
    (fixed : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly),
      e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd)
    (opp : ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd) :
    ∀ e ∈ (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy).2.1.map Prod.fst,
      (∀ x ∈ macroWord (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy) e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy).2.2.flatMap Prod.snd ∧
      (e,true) ∈ (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy).2.2.flatMap Prod.snd := by
  set ρ := mergeRename (stemPairs az bz Lz) with hρ
  set m₁ := m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz) with hm₁
  obtain ⟨-,wf₁,nodes₁⟩ := T.mergeStem_spec m wf (!s) rz az bz Lz _ hn ndz cwz waz wbz
  have opp₁ := mergeStem_opposite T m wf (!s) rz az bz Lz _ hn ndz cwz waz opp
  have fixE : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly), ρ e = e := fun e he =>
    mergeRename_off_snd _ e (fixed e he).2
  have keepW : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly), macroWord m₁ e = macroWord m e := fun e he =>
    Macro.macroWord_mergeRegion m _ _ _ e (fixed e he).1 (fixed e he).2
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
    refine ⟨fun e he => by rw [keepW e (by simp [he])]; exact cwy.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs Ly := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs Ly := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [keepW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ y₁))),
      keepW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ y₂)))]
    exact cwy.2 l hl
  exact mergeStem_opposite T m₁ wf₁ s ry ay hy Ly _ hn₁ ndy cwy₁ (by rw [keepW ay (by simp)]; exact way) opp₁

end SymPlGH.Record.Direct
