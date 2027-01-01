module

public import SymPlGH.Even.Direct.StemMerge
public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.DrawingSame

/-!
# Identifying ribbons keeps the drawing well formed

Lemma 14.8 (the stem of a degree-two vertex contracts to deltas) and
Lemma 14.23. When a region whose boundary ribbons come in pairs `(a_k, b_k)` is
removed and every `b_k` is merged into `a_k` (`Macro.mergeRegion`), each `a_k` keeps its port outside
the region and receives the outside port of `b_k`; every other ribbon keeps its ports. So the merged
drawing is well formed.

* `count_map_mergeRename_off`, `count_map_mergeRename_pair`.
* `Macro.wellFormed_mergeRegion`.
* `ReplayTable.stemRegion_portList`, `ReplayTable.stemRegion_internal`, `ReplayTable.mergeStem_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Rename

variable (pairs : List (ℕ × ℕ)) (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
include nd

/-- The merge renaming sends a merged name to its partner. -/
theorem mergeRename_snd (p : ℕ × ℕ) (hp : p ∈ pairs) : mergeRename pairs p.2 = p.1 := by
  have ndS := (List.nodup_append.mp nd).2.1
  unfold mergeRename
  cases hfind : pairs.find? (fun q => q.2 = p.2) with
  | none =>
      have := List.find?_eq_none.mp hfind p hp
      simp at this
  | some q =>
      have hq := List.mem_of_find?_eq_some hfind
      have e : q.2 = p.2 := by simpa using List.find?_some hfind
      simp only
      rw [List.inj_on_of_nodup_map ndS hq hp e]

omit nd in
/-- The merge renaming fixes names that are not merged. -/
theorem mergeRename_off_snd (e : ℕ) (he : e ∉ pairs.map Prod.snd) : mergeRename pairs e = e := by
  rcases mergeRename_mem pairs e with h | ⟨q,hq,eq,_⟩
  · exact h
  · exact absurd (eq ▸ List.mem_map_of_mem hq) he

omit nd in
/-- The merge renaming keeps the count of a name outside the pairs. -/
theorem count_map_mergeRename_off (e : ℕ) (hf : e ∉ pairs.map Prod.fst) (hs : e ∉ pairs.map Prod.snd) :
    ∀ L : List ℕ, (L.map (mergeRename pairs)).count e = L.count e := by
  intro L
  induction L with
  | nil => rfl
  | cons y L ih =>
      simp only [List.map_cons,List.count_cons,ih]
      congr 1
      rcases mergeRename_mem pairs y with h | ⟨q,hq,eq,h⟩
      · rw [h]
      · rw [h]
        have qe : q.1 ≠ e := fun h' => hf (h' ▸ List.mem_map_of_mem hq)
        have ye : y ≠ e := fun h' => hs (h' ▸ eq ▸ List.mem_map_of_mem hq)
        simp [qe,ye]

/-- The merge renaming adds the count of the merged name to that of its partner. -/
theorem count_map_mergeRename_pair (a b : ℕ) (hab : (a,b) ∈ pairs) :
    ∀ L : List ℕ, (L.map (mergeRename pairs)).count a = L.count a + L.count b := by
  have ndF := (List.nodup_append.mp nd).1
  have aS : a ∉ pairs.map Prod.snd := fun h =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem (f := Prod.fst) hab) _ h rfl
  have ab : b ≠ a := fun h => aS (h ▸ List.mem_map_of_mem (f := Prod.snd) hab)
  intro L
  induction L with
  | nil => rfl
  | cons y L ih =>
      simp only [List.map_cons,List.count_cons,ih]
      rcases mergeRename_mem pairs y with h | ⟨q,hq,eq,h⟩
      · rw [h]
        by_cases ya : y = a
        · subst ya; simp [ab,Ne.symm ab]; omega
        · have yb : y ≠ b := by
            intro yb
            have := mergeRename_snd pairs nd (a,b) hab
            simp only at this
            rw [← yb,h] at this
            exact ya this
          simp [ya,yb]
      · rw [h]
        by_cases qa : q.1 = a
        · have : q = (a,b) := List.inj_on_of_nodup_map ndF hq hab qa
          subst this
          simp only at eq
          subst eq
          simp [ab,Ne.symm ab]; omega
        · have ya : y ≠ a := fun h' => aS (h' ▸ eq ▸ List.mem_map_of_mem hq)
          have yb : y ≠ b := by
            intro yb
            have := mergeRename_snd pairs nd (a,b) hab
            simp only at this
            rw [← yb,h] at this
            exact qa this
          simp [qa,ya,yb]

end Rename

/-- **Identifying the paired boundary ribbons of a removed region keeps the drawing well formed**
(Section 14): the region has its internal ribbons `I` twice and every ribbon of the pairs once. -/
theorem Macro.wellFormed_mergeRegion (m : Macro) (wf : m.WellFormed) (R : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) (sub : R.Subperm m.2.2)
    (portsR : (portList R).Perm (I ++ (I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd))))
    (nd : (I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd)).Nodup) :
    (m.mergeRegion R I pairs).WellFormed := by
  set ρ := mergeRename pairs with hρ
  obtain ⟨ndI,ndP,disIP⟩ := List.nodup_append.mp nd
  set rest := eraseAll m.2.2 R with hrest
  have perm : (rest ++ R).Perm m.2.2 := eraseAll_append_perm m.2.2 R sub
  have cntR := List.perm_iff_count.mp portsR
  have total : ∀ x, (portList m.2.2).count x = (portList rest).count x + (portList R).count x := by
    intro x
    rw [← List.count_append,← portList_append]
    exact ((perm.flatMap_right _).count_eq x).symm
  have regionIn : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (sub.subset hv) p hp'
  have inR : ∀ x ∈ I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd), x ∈ portList R := fun x hx =>
    portsR.symm.subset (List.mem_append_right _ hx)
  have cnt1 : ∀ x ∈ pairs.map Prod.fst ++ pairs.map Prod.snd, (portList R).count x = 1 := by
    intro x hx
    rw [cntR x,List.count_append,List.count_append,List.count_eq_zero_of_not_mem (fun h => disIP _ h _ hx rfl),
      List.count_eq_one_of_mem ndP hx]
  have cntI : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [cntR x,List.count_append,List.count_append,List.count_eq_one_of_mem ndI hx,
      List.count_eq_zero_of_not_mem (fun h => disIP _ hx _ h rfl)]
  have restCount : ∀ x ∈ m.2.1.map Prod.fst, (portList rest).count x = 2 - (portList R).count x := by
    intro x hx
    have := total x
    have tw : (portList m.2.2).count x = 2 := wf.twice x hx
    omega
  have restIn : ∀ v ∈ rest, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst ∧ p.1 ∉ I := by
    intro v hv p hp
    have mem : v ∈ m.2.2 := perm.subset (List.mem_append_left _ hv)
    have pn := wf.ports v mem p hp
    refine ⟨pn,fun hI => ?_⟩
    have pos : 0 < (portList rest).count p.1 := List.count_pos_iff.mpr
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩)
    rw [restCount _ pn,cntI _ hI] at pos
    exact absurd pos (by norm_num)
  have keepIff : ∀ x, x ∈ (m.mergeRegion R I pairs).2.1.map Prod.fst ↔
      x ∈ m.2.1.map Prod.fst ∧ x ∉ I ∧ x ∉ pairs.map Prod.snd := by
    intro x
    simp only [Macro.mergeRegion,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨r,⟨hr,h1,h2⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,h1,h2⟩
    · rintro ⟨⟨r,hr,rfl⟩,h1,h2⟩
      exact ⟨r,⟨hr,h1,h2⟩,rfl⟩
  have portsMerged : (m.mergeRegion R I pairs).2.2.flatMap (fun v => v.2.map Prod.fst) = (portList rest).map ρ := by
    simp [Macro.mergeRegion,portList,renameNode,List.flatMap_map,List.map_flatMap,Function.comp_def,hρ,hrest]
  have ndP' : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup := ndP
  refine ⟨?_,fun v hv port hp => ?_,fun e he => ?_,fun r hr => ?_,fun v hv recipe hr => ?_⟩
  · show ((m.mergeRegion R I pairs).2.1.map Prod.fst).Nodup
    simp only [Macro.mergeRegion]
    exact wf.names.sublist (List.Sublist.map _ List.filter_sublist)
  · simp only [Macro.mergeRegion,List.mem_map] at hv
    obtain ⟨v₀,hv₀,rfl⟩ := hv
    simp only [renameNode,List.mem_map] at hp
    obtain ⟨p₀,hp₀,rfl⟩ := hp
    show _ ∈ (m.mergeRegion R I pairs).2.1.map Prod.fst
    rw [keepIff]
    obtain ⟨pn,pI⟩ := restIn v₀ hv₀ p₀ hp₀
    by_cases hs : p₀.1 ∈ pairs.map Prod.snd
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp hs
      simp only
      rw [← eq,mergeRename_snd pairs ndP' q hq]
      have qa : q.1 ∈ pairs.map Prod.fst ++ pairs.map Prod.snd := List.mem_append_left _ (List.mem_map_of_mem hq)
      refine ⟨regionIn _ (inR _ (List.mem_append_right _ qa)),fun h => disIP _ h _ qa rfl,fun h =>
        (List.nodup_append.mp ndP').2.2 _ (List.mem_map_of_mem hq) _ h rfl⟩
    · simp only
      rw [mergeRename_off_snd pairs _ hs]
      exact ⟨pn,pI,hs⟩
  · rw [keepIff] at he
    obtain ⟨en,eI,es⟩ := he
    rw [portsMerged]
    by_cases hf : e ∈ pairs.map Prod.fst
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
      rw [count_map_mergeRename_pair pairs ndP' q.1 q.2 hq,restCount _ en,
        restCount _ (regionIn _ (inR _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hq))))),
        cnt1 _ (List.mem_append_left _ hf),cnt1 _ (List.mem_append_right _ (List.mem_map_of_mem hq))]
    · rw [count_map_mergeRename_off pairs e hf es,restCount _ en]
      have : (portList R).count e = 0 := by
        rw [cntR e]
        simp only [List.count_append]
        rw [List.count_eq_zero_of_not_mem eI,List.count_eq_zero_of_not_mem hf,List.count_eq_zero_of_not_mem es]
      rw [this]
  · simp only [Macro.mergeRegion,List.mem_filter] at hr
    exact wf.addresses r hr.1
  · simp only [Macro.mergeRegion,List.mem_map] at hv
    obtain ⟨v₀,hv₀,rfl⟩ := hv
    exact wf.recipes v₀ (perm.subset (List.mem_append_left _ hv₀)) recipe hr

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Merging a region of a permutation `R ++ X` gives the renamed `X`, up to permutation. -/
theorem Macro.mergeRegion_nodes (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (X : List MacroVertex) (hn : m.2.2.Perm (R ++ X)) :
    (m.mergeRegion R I pairs).2.2.Perm (X.map (renameNode (mergeRename pairs))) := by
  simp only [Macro.mergeRegion]
  have := eraseAll_perm R hn
  rw [eraseAll_append_left] at this
  exact this.map _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The region of a stem of a degree-two vertex: its COPY node of one leg, the strips and the corner. -/
def stemRegion (s : Bool) (r₀ a b : ℕ) (links : List StripLink) : List MacroVertex :=
  copyNode T.L [r₀] :: (linkNodes (T.strip s) r₀ links ++ [cornerNode (T.L.corner s) (linkEnd r₀ links) a b])

/-- **The ports of the region of a stem** (Section 14): the legs of the stem twice, then the identified pairs: the two
host ribbons of the corner and the two `Y` ribbons of every strip. -/
theorem stemRegion_portList (s : Bool) (r₀ a b : ℕ) (links : List StripLink) :
    (portList (T.stemRegion s r₀ a b links)).Perm (linkLegs r₀ links ++ (linkLegs r₀ links ++
      ((stemPairs a b links).map Prod.fst ++ (stemPairs a b links).map Prod.snd))) := by
  set L := linkLegs r₀ links with hL
  have dropEnd := linkLegs_dropLast_end r₀ links
  have consTail := linkLegs_eq_cons_tail r₀ links
  rw [List.perm_iff_count]
  intro x
  have chain := List.perm_iff_count.mp (linkNodes_portList (T.strip s) r₀ links) x
  have c₁ := congrArg (List.count x) dropEnd
  have c₂ := congrArg (List.count x) consTail
  have c₃ := count_flatMap_pair links x
  simp only [stemRegion,portList_cons,portList_append,copyNode,cornerNode,stemPairs,List.map_cons,List.map_map,
    List.map_nil,Function.comp_def,List.count_append,List.count_cons,List.count_nil] at chain c₁ c₂ c₃ ⊢
  simp only [portList,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
    List.count_cons,List.count_nil] at chain ⊢
  rw [← hL] at c₁ c₂ chain
  omega

/-- **The legs of a stem are internal to its region** (Section 14): when the two host ribbons and
the legs and `Y` ribbons
of the stem are distinct, the legs and the identified pairs are distinct, and every leg is read twice by the region. -/
theorem stemRegion_internal (s : Bool) (r₀ a b : ℕ) (links : List StripLink)
    (nd : (a :: b :: (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1])).Nodup) :
    (linkLegs r₀ links ++ ((stemPairs a b links).map Prod.fst ++ (stemPairs a b links).map Prod.snd)).Nodup ∧
      ∀ x ∈ linkLegs r₀ links, (portList (T.stemRegion s r₀ a b links)).count x = 2 := by
  have nd' : (linkLegs r₀ links ++
      ((stemPairs a b links).map Prod.fst ++ (stemPairs a b links).map Prod.snd)).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp nd
    rw [List.perm_iff_count]
    intro x
    have c₃ := count_flatMap_pair links x
    simp only [stemPairs,List.map_cons,List.map_map,Function.comp_def,List.count_append,List.count_cons,
      List.count_nil] at c₃ ⊢
    omega
  refine ⟨nd',fun x hx => ?_⟩
  obtain ⟨ndL,-,dis⟩ := List.nodup_append.mp nd'
  rw [List.perm_iff_count.mp (T.stemRegion_portList s r₀ a b links) x,List.count_append,List.count_append,
    List.count_eq_one_of_mem ndL hx,List.count_eq_zero_of_not_mem (fun h => dis _ hx _ h rfl)]

/-- **The stem of a degree-two vertex contracts, as a writer step** (Section 14): its value, its
well-formedness and its nodes. -/
theorem mergeStem_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ a b : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : m.2.2.Perm (T.stemRegion s r₀ a b links ++ X))
    (nd : (a :: b :: (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1])).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.mergeRegion (T.stemRegion s r₀ a b links)
      (linkLegs r₀ links) (stemPairs a b links)) ∧
      (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)).WellFormed ∧
      (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)).2.2.Perm
        (X.map (renameNode (mergeRename (stemPairs a b links)))) := by
  have sub : (T.stemRegion s r₀ a b links).Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  obtain ⟨nd',internal⟩ := T.stemRegion_internal s r₀ a b links nd
  refine ⟨T.macroDenote_mergeStem m wf s r₀ a b links sub internal nd cw wa wb,
    m.wellFormed_mergeRegion wf _ _ _ sub (T.stemRegion_portList s r₀ a b links) nd',
    Macro.mergeRegion_nodes m _ _ _ X hn⟩

end ReplayTable

end SymPlGH.Record.Direct
