module

public import SymPlGH.Even.Direct.StemMerge
public import SymPlGH.Even.Direct.Degree.DegreeTwoMove
public import SymPlGH.Even.Direct.Typed.TypedSteps
public import SymPlGH.Even.Direct.Bigon.BigonSlide

/-!
# A chain of strips on a COPY node of one leg

Lemmas 14.7 and 14.8 (a passage on the one leg of a COPY node visits no other
leg, it reads the identity). The chain of strips on the stem of the one leg `r₀` of a COPY node, summed over the
root leg and the legs between its strips, is the product of the deltas `[y₂ = y₁]` of the wires of its strips, whatever
the colour of its last leg (`oneLegChain_region`). On the drawing the chain contracts: the COPY node and the strips are
removed, the wires merged, and a COPY node of one leg is put on the last leg (`dropChain`, `macroDenote_dropChain`).

* `ReplayTable.oneLegChain_region`, `ReplayTable.oneLegChain_portList`, `ReplayTable.chainLegs_nodup`,
  `ReplayTable.netValue_append_one`.
* `ReplayTable.dropChain`, `ReplayTable.macroDenote_dropChain`, `ReplayTable.dropChain_spec`,
  `ReplayTable.typedStep_dropChain`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The legs of a link chain are nonempty. -/
theorem linkLegs_ne_nil (prev : ℕ) (links : List StripLink) : linkLegs prev links ≠ [] := by
  cases links <;> simp [linkLegs]

/-- The previous leg is among the legs before the end or is the end. -/
theorem head_mem_dropLast_or_end (prev : ℕ) :
    ∀ links : List StripLink, prev ∈ (linkLegs prev links).dropLast ∨ prev = linkEnd prev links
  | [] => Or.inr rfl
  | (_,_,c,_) :: rest => by
      left
      show prev ∈ (prev :: linkLegs c rest).dropLast
      rw [List.dropLast_cons_of_ne_nil (linkLegs_ne_nil c rest)]
      exact List.mem_cons_self

/-- **A chain of strips on a COPY node of one leg** (Section 14): the chain from the root leg `r₀`, summed over its legs
other than the last, is the product of the deltas `[y₂ = y₁]` of the wires of its strips. -/
theorem oneLegChain_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) :
    ∀ (links : List StripLink) (r₀ : ℕ) (c : ℕ → List ℕ),
      (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup →
      ChainWords word T.oldLetters T.letterPath (T.L.strand s) r₀ links →
      Valid T.alphabet.dim (word (linkEnd r₀ links)) (c (linkEnd r₀ links)) →
      (∀ l ∈ links, Valid T.alphabet.dim (word l.1) (c l.1) ∧ Valid T.alphabet.dim (word l.1) (c l.2.1)) →
      regionValue T.alphabet ws word (linkLegs r₀ links).dropLast (linkNodes (T.strip s) r₀ links) c =
        (links.map fun l => if c l.2.1 = c l.1 then (1 : K) else 0).prod := by
  intro links
  induction links with
  | nil =>
      intro r₀ c _ _ _ _
      simp [linkLegs,linkNodes,regionValue,sumCol]
  | cons link rest ih =>
      obtain ⟨y₁,y₂,next,fr⟩ := link
      intro r₀ c nd cw vEnd vl
      have hlegs : linkLegs r₀ ((y₁,y₂,next,fr) :: rest) = r₀ :: linkLegs next rest := rfl
      have hdrop : (linkLegs r₀ ((y₁,y₂,next,fr) :: rest)).dropLast = r₀ :: (linkLegs next rest).dropLast := by
        rw [hlegs,List.dropLast_cons_of_ne_nil (linkLegs_ne_nil next rest)]
      have hend : linkEnd r₀ ((y₁,y₂,next,fr) :: rest) = linkEnd next rest := rfl
      rw [hdrop]
      rw [hend] at vEnd
      set J := linkLegs next rest with hJ
      set J' := J.dropLast with hJ'
      set F := rest.flatMap fun l => [l.1,l.2.1] with hF
      rw [hlegs] at nd
      simp only [List.flatMap_cons,List.cons_append,List.nil_append] at nd
      rw [← hF] at nd
      obtain ⟨rN,ndJ⟩ : r₀ ∉ J ++ y₁ :: y₂ :: F ∧ (J ++ y₁ :: y₂ :: F).Nodup := List.nodup_cons.mp nd
      obtain ⟨Jnd,Ynd,dis⟩ := List.nodup_append.mp ndJ
      have y₁J : y₁ ∉ J := fun h => dis y₁ h y₁ List.mem_cons_self rfl
      have y₂J : y₂ ∉ J := fun h => dis y₂ h y₂ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have nextJ : next ∈ J := head_mem_linkLegs next rest
      have rJ : r₀ ∉ J := fun h => rN (List.mem_append_left _ h)
      have rF : r₀ ∉ F := fun h => rN (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      have ry₁ : r₀ ≠ y₁ := fun h => rN (List.mem_append_right _ (h ▸ List.mem_cons_self))
      have ry₂ : r₀ ≠ y₂ := fun h => rN (List.mem_append_right _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      have y₁₂ : y₁ ≠ y₂ := fun h => (List.nodup_cons.mp Ynd).1 (h ▸ List.mem_cons_self)
      have ny₁ : next ≠ y₁ := fun h => y₁J (h ▸ nextJ)
      have ny₂ : next ≠ y₂ := fun h => y₂J (h ▸ nextJ)
      have rn : r₀ ≠ next := fun h => rJ (h ▸ nextJ)
      have J'sub : J' ⊆ J := fun x hx => List.dropLast_subset _ hx
      have J'nd : J'.Nodup := Jnd.sublist (List.dropLast_sublist _)
      have rJ' : r₀ ∉ J' := fun h => rJ (J'sub h)
      have y₁J' : y₁ ∉ J' := fun h => y₁J (J'sub h)
      have y₂J' : y₂ ∉ J' := fun h => y₂J (J'sub h)
      have ndIH : (J ++ F).Nodup :=
        ndJ.sublist (List.Sublist.append (List.Sublist.refl J) (((List.Sublist.refl F).cons y₂).cons y₁))
      have cwRest : ChainWords word T.oldLetters T.letterPath (T.L.strand s) next rest :=
        ⟨fun e he => cw.1 e (List.mem_cons_of_mem _ he),fun l hl => cw.2 l (List.mem_cons_of_mem _ hl)⟩
      have wr : word r₀ = [(T.L.strand s,false)] := cw.1 r₀ List.mem_cons_self
      have wn : word next = [(T.L.strand s,false)] := cw.1 next (List.mem_cons_of_mem _ nextJ)
      obtain ⟨w₂,oldY,-⟩ := cw.2 (y₁,y₂,next,fr) List.mem_cons_self
      obtain ⟨v₁,v₂⟩ := vl (y₁,y₂,next,fr) List.mem_cons_self
      have step := ih next c ndIH cwRest vEnd fun l hl => vl l (List.mem_cons_of_mem _ hl)
      rw [regionValue_perm_internal T.alphabet ws word _ (List.perm_append_singleton r₀ J').symm
        (List.nodup_cons.mpr ⟨rJ',J'nd⟩)]
      unfold regionValue
      rw [sumCol_append]
      have away : ∀ v ∈ linkNodes (T.strip s) next rest, r₀ ∉ v.2.map Prod.fst := by
        intro v hv hp
        obtain ⟨p,hp',hpr⟩ := List.mem_map.mp hp
        rcases linkNodes_ports _ next rest v hv p hp' with h | h
        · exact rJ (hpr ▸ h)
        · exact rF (hpr ▸ h)
      rw [show (((y₁,y₂,next,fr) :: rest).map fun l => if c l.2.1 = c l.1 then (1 : K) else 0).prod =
          (if c y₂ = c y₁ then (1 : K) else 0) * (rest.map fun l => if c l.2.1 = c l.1 then (1 : K) else 0).prod by
        simp only [List.map_cons,List.prod_cons]]
      rw [← step]
      unfold regionValue
      rw [← sumCol_const_mul]
      refine sumCol_congr T.alphabet.dim word J' J'nd _ _ c fun c₁ v₁' out₁ => ?_
      have nextValid : Valid T.alphabet.dim (word next) (c₁ next) := by
        by_cases h : next ∈ J'
        · exact v₁' next h
        · rcases head_mem_dropLast_or_end next rest with h' | h'
          · exact absurd h' h
          · rw [out₁ next h]; rw [h'] at h ⊢; exact vEnd
      obtain ⟨j,cj,hj⟩ := valid_single T.alphabet.dim (wn ▸ nextValid)
      rw [dim_strand] at hj
      rw [sumCol_cons_single T.alphabet.dim word r₀ (T.L.strand s) wr]
      simp only [sumCol]
      have restSame : ∀ i : ℕ, ((linkNodes (T.strip s) next rest).map
            (vertexTensor T.alphabet ws word (Function.update c₁ r₀ [i]))).prod =
          ((linkNodes (T.strip s) next rest).map (vertexTensor T.alphabet ws word c₁)).prod := fun i =>
        prod_update T.alphabet ws word _ c₁ r₀ [i] away
      simp only [linkNodes,List.map_cons,List.prod_cons,restSame]
      rw [← Finset.sum_mul]
      have strip := sum_strip_root T s ws word c₁ r₀ y₁ y₂ next fr (word y₁) oldY
        (by simp [ry₁,ry₂,rn,y₁₂,Ne.symm ny₁,Ne.symm ny₂]) wr wn rfl w₂ j cj hj
        (by rw [out₁ y₁ y₁J']; exact v₁) (by rw [out₁ y₂ y₂J']; exact v₂)
      rw [strip,out₁ y₁ y₁J',out₁ y₂ y₂J']

/-- The second `Y` ribbon of every strip of a chain, with the first: the pairs merged when the chain is contracted. -/
def chainPairs (links : List StripLink) : List (ℕ × ℕ) := links.map fun l => (l.1,l.2.1)

/-- **The chain on a COPY node of one leg, contracted** (for Lemma 14.13): the COPY node on the root leg `r₀` and the
strips of its chain are removed with the legs other than the last, the second `Y` ribbon of every strip is merged into
the first, and a COPY node of one leg is put on the last leg. -/
def dropChain (m : Macro) (s : Bool) (r₀ : ℕ) (links : List StripLink) : Macro :=
  let m' := m.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links)
  (m'.1,m'.2.1,m'.2.2 ++ [copyNode T.L [linkEnd r₀ links]])

/-- A node whose tensor is one at every assignment valid on the ribbons does not change the value. -/
theorem netValue_append_one (ws : WordProgram) (word : ℕ → Word) (names : List ℕ) (nd : names.Nodup)
    (vs : List MacroVertex) (v : MacroVertex)
    (one : ∀ c : ℕ → List ℕ, (∀ e ∈ names, Valid T.alphabet.dim (word e) (c e)) →
      vertexTensor T.alphabet ws word c v = 1) :
    netValue T.alphabet ws word names (vs ++ [v]) = netValue T.alphabet ws word names vs := by
  unfold netValue
  refine sumCol_congr T.alphabet.dim word names nd _ _ _ fun c vc _ => ?_
  rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,one c vc,mul_one]

/-- The ports of a COPY node of one leg with the chain of strips on its stem: the legs other than the last twice, the
`Y` ribbons once, and the last leg once. -/
theorem count_chainYs_pairs (links : List StripLink) (y : ℕ) : (links.flatMap fun l => [l.1,l.2.1]).count y =
    ((chainPairs links).map Prod.fst).count y + ((chainPairs links).map Prod.snd).count y := by
  induction links with
  | nil => rfl
  | cons l rest ih =>
      simp only [chainPairs,List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil] at ih ⊢
      omega

/-- The ports of a COPY node of one leg with the chain of strips on its stem: the legs other than the last twice, the
`Y` ribbons once, and the last leg once. -/
theorem oneLegChain_portList (s : Bool) (r₀ : ℕ) (links : List StripLink) :
    (portList (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links)).Perm
      ((linkLegs r₀ links).dropLast ++ ((linkLegs r₀ links).dropLast ++
        ((chainPairs links).map Prod.fst ++ (chainPairs links).map Prod.snd ++ [linkEnd r₀ links]))) := by
  rcases links with _ | ⟨⟨y₁,y₂,next,fr⟩,rest⟩
  · simp [linkNodes,linkLegs,linkEnd,chainPairs,portList,ports_copyNode]
  · have p := List.perm_iff_count.mp (linkNodes_portList (T.strip s) r₀ ((y₁,y₂,next,fr) :: rest))
    have legs : linkLegs r₀ ((y₁,y₂,next,fr) :: rest) = r₀ :: linkLegs next rest := rfl
    have drop : (r₀ :: linkLegs next rest).dropLast = r₀ :: (linkLegs next rest).dropLast :=
      List.dropLast_cons_of_ne_nil (linkLegs_ne_nil next rest)
    have hend : linkEnd r₀ ((y₁,y₂,next,fr) :: rest) = linkEnd next rest := rfl
    set D := (linkLegs next rest).dropLast with hD
    have split : linkLegs next rest = D ++ [linkEnd next rest] := by rw [hD]; exact linkLegs_dropLast_end next rest
    rw [List.perm_iff_count]; intro x
    have px := p x
    have ys := count_chainYs_pairs ((y₁,y₂,next,fr) :: rest) x
    rw [legs,drop,List.tail_cons,split] at px
    rw [legs,drop,hend,portList_cons,ports_copyNode,List.count_append,px]
    simp only [List.count_append,List.count_cons,List.count_nil] at ys ⊢
    omega

/-- The legs of a chain other than the last, the two `Y` ribbons of its strips and its last leg are distinct. -/
theorem chainLegs_nodup (r₀ : ℕ) (links : List StripLink)
    (nd : (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup) :
    ((linkLegs r₀ links).dropLast ++ ((chainPairs links).map Prod.fst ++ (chainPairs links).map Prod.snd ++
      [linkEnd r₀ links])).Nodup := by
  refine nodup_of_count_le nd fun x => ?_
  have ys := count_chainYs_pairs links x
  have legs : (linkLegs r₀ links).count x = ((linkLegs r₀ links).dropLast).count x + [linkEnd r₀ links].count x := by
    rw [← List.count_append,← linkLegs_dropLast_end r₀ links]
  simp only [List.count_append]
  omega

/-- **The chain on a COPY node of one leg contracts, on the drawing: well-formedness.** -/
theorem dropChain_wellFormed (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ X))
    (nd : (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup) :
    (T.dropChain m s r₀ links).WellFormed := by
  set R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hR
  set I := (linkLegs r₀ links).dropLast with hI
  set pairs := chainPairs links with hpairs
  set ℓ := linkEnd r₀ links with hℓ
  set ρ := mergeRename pairs with hρ
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have portsR := T.oneLegChain_portList s r₀ links
  have cntR := List.perm_iff_count.mp portsR
  have ndAll : (I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ])).Nodup := chainLegs_nodup r₀ links nd
  obtain ⟨ndI,ndPℓ,disIP⟩ := List.nodup_append.mp ndAll
  obtain ⟨ndP,-,disPℓ⟩ := List.nodup_append.mp ndPℓ
  set rest := eraseAll m.2.2 R with hrest
  have perm : (rest ++ R).Perm m.2.2 := eraseAll_append_perm m.2.2 R sub
  have total : ∀ x, (portList m.2.2).count x = (portList rest).count x + (portList R).count x := by
    intro x
    rw [← List.count_append,← portList_append]
    exact ((perm.flatMap_right _).count_eq x).symm
  have regionIn : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (sub.subset hv) p hp'
  have inR : ∀ x ∈ I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ]), x ∈ portList R := fun x hx =>
    portsR.symm.subset (List.mem_append_right _ hx)
  have cntOne : ∀ x ∈ pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ], (portList R).count x = 1 := by
    intro x hx
    rw [cntR x,List.count_append,List.count_append,List.count_eq_zero_of_not_mem (fun h => disIP _ h _ hx rfl),
      List.count_eq_one_of_mem ndPℓ hx]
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
    refine ⟨pn,fun hpI => ?_⟩
    have pos : 0 < (portList rest).count p.1 := List.count_pos_iff.mpr
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩)
    rw [restCount _ pn,cntI _ hpI] at pos
    exact absurd pos (by norm_num)
  have keepIff : ∀ x, x ∈ (T.dropChain m s r₀ links).2.1.map Prod.fst ↔
      x ∈ m.2.1.map Prod.fst ∧ x ∉ I ∧ x ∉ pairs.map Prod.snd := by
    intro x
    simp only [dropChain,Macro.mergeRegion,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨r,⟨hr,h1,h2⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,h1,h2⟩
    · rintro ⟨⟨r,hr,rfl⟩,h1,h2⟩
      exact ⟨r,⟨hr,h1,h2⟩,rfl⟩
  have ℓI : ℓ ∉ I := fun h => disIP _ h ℓ (by simp) rfl
  have ℓS : ℓ ∉ pairs.map Prod.snd := fun h => disPℓ ℓ (List.mem_append_right _ h) ℓ (List.mem_singleton_self _) rfl
  have ℓF : ℓ ∉ pairs.map Prod.fst := fun h => disPℓ ℓ (List.mem_append_left _ h) ℓ (List.mem_singleton_self _) rfl
  have ℓN : ℓ ∈ m.2.1.map Prod.fst := regionIn ℓ (inR ℓ (by simp))
  have ρℓ : ρ ℓ = ℓ := mergeRename_off_snd pairs ℓ ℓS
  have portsDrop : (T.dropChain m s r₀ links).2.2.flatMap (fun v => v.2.map Prod.fst) =
      (portList rest).map ρ ++ [ℓ] := by
    simp [dropChain,Macro.mergeRegion,portList,renameNode,List.flatMap_map,List.map_flatMap,Function.comp_def,hρ,
      hrest,ports_copyNode]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,fun v hv port hp => ?_,fun e he => ?_,fun r hr => ?_,fun v hv recipe hr => ?_⟩
  · show ((T.dropChain m s r₀ links).2.1.map Prod.fst).Nodup
    simp only [dropChain,Macro.mergeRegion]
    exact wf.names.sublist (List.Sublist.map _ List.filter_sublist)
  · simp only [dropChain,Macro.mergeRegion,List.mem_append,List.mem_map,List.mem_singleton] at hv
    rcases hv with ⟨v₀,hv₀,rfl⟩ | rfl
    · simp only [renameNode,List.mem_map] at hp
      obtain ⟨p₀,hp₀,rfl⟩ := hp
      show _ ∈ (T.dropChain m s r₀ links).2.1.map Prod.fst
      rw [keepIff]
      obtain ⟨pn,pI⟩ := restIn v₀ hv₀ p₀ hp₀
      by_cases hs : p₀.1 ∈ pairs.map Prod.snd
      · obtain ⟨q,hq,eq⟩ := List.mem_map.mp hs
        simp only
        rw [← eq,mergeRename_snd pairs ndP q hq]
        have qa : q.1 ∈ pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ] :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq))
        refine ⟨regionIn _ (inR _ (List.mem_append_right _ qa)),fun h => disIP _ h _ qa rfl,fun h =>
          (List.nodup_append.mp ndP).2.2 _ (List.mem_map_of_mem hq) _ h rfl⟩
      · simp only
        rw [mergeRename_off_snd pairs _ hs]
        exact ⟨pn,pI,hs⟩
    · simp only [copyNode,List.mem_map,List.mem_singleton] at hp
      obtain ⟨_,rfl,rfl⟩ := hp
      show ℓ ∈ (T.dropChain m s r₀ links).2.1.map Prod.fst
      rw [keepIff]; exact ⟨ℓN,ℓI,ℓS⟩
  · rw [keepIff] at he
    obtain ⟨en,eI,es⟩ := he
    rw [portsDrop,List.count_append]
    by_cases hℓe : e = ℓ
    · subst hℓe
      rw [count_map_mergeRename_off pairs ℓ ℓF ℓS,restCount _ en,cntOne ℓ (by simp)]
      simp
    · have one0 : [ℓ].count e = 0 := List.count_eq_zero_of_not_mem (by simpa using hℓe)
      rw [one0,add_zero]
      by_cases hf : e ∈ pairs.map Prod.fst
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
        rw [count_map_mergeRename_pair pairs ndP q.1 q.2 hq,restCount _ en,
          restCount _ (regionIn _ (inR _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map_of_mem hq)))))),
          cntOne _ (List.mem_append_left _ (List.mem_append_left _ hf)),
          cntOne _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq)))]
      · rw [count_map_mergeRename_off pairs e hf es,restCount _ en]
        have : (portList R).count e = 0 := by
          rw [cntR e]
          simp only [List.count_append]
          rw [List.count_eq_zero_of_not_mem eI,List.count_eq_zero_of_not_mem hf,List.count_eq_zero_of_not_mem es,
            List.count_eq_zero_of_not_mem (by simpa using hℓe)]
        rw [this]
  · simp only [dropChain,Macro.mergeRegion,List.mem_filter] at hr
    exact wf.addresses r hr.1
  · simp only [dropChain,Macro.mergeRegion,List.mem_append,List.mem_map,List.mem_singleton] at hv
    rcases hv with ⟨v₀,hv₀,rfl⟩ | rfl
    · exact wf.recipes v₀ (perm.subset (List.mem_append_left _ hv₀)) recipe hr
    · simp [copyNode] at hr

/-- **The chain on a COPY node of one leg contracts, on the drawing: value** (Section 14). -/
theorem macroDenote_dropChain (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ X))
    (nd : (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.dropChain m s r₀ links) := by
  set R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hR
  set I := (linkLegs r₀ links).dropLast with hI
  set pairs := chainPairs links with hpairs
  set ℓ := linkEnd r₀ links with hℓ
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have portsR := T.oneLegChain_portList s r₀ links
  have cntR := List.perm_iff_count.mp portsR
  have regionIn : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (sub.subset hv) p hp'
  have inR : ∀ x ∈ I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ]), x ∈ portList R := fun x hx =>
    portsR.symm.subset (List.mem_append_right _ hx)
  have ndAll : (I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ])).Nodup := chainLegs_nodup r₀ links nd
  obtain ⟨ndI,ndP,disIP⟩ := List.nodup_append.mp ndAll
  have ndSnd : (pairs.map Prod.snd).Nodup :=
    ((List.nodup_append.mp (List.nodup_append.mp ndP).1).2.1)
  have total : ∀ x, (portList m.2.2).count x = (portList (eraseAll m.2.2 R)).count x + (portList R).count x := by
    intro x
    rw [← List.count_append,← portList_append]
    exact (((eraseAll_append_perm m.2.2 R sub).flatMap_right _).count_eq x).symm
  have restPorts : ∀ v ∈ eraseAll m.2.2 R, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst ∧ p.1 ∉ I := by
    intro v hv p hp
    have mem : v ∈ m.2.2 := (eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)
    have pn := wf.ports v mem p hp
    refine ⟨pn,fun hpI => ?_⟩
    have pos : 0 < (portList (eraseAll m.2.2 R)).count p.1 := List.count_pos_iff.mpr
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩)
    have two : (portList R).count p.1 = 2 := by
      rw [cntR p.1,List.count_append,List.count_append,List.count_eq_one_of_mem ndI hpI,
        List.count_eq_zero_of_not_mem (fun h => disIP _ hpI _ h rfl)]
    have := total p.1
    have tw : (portList m.2.2).count p.1 = 2 := wf.twice p.1 pn
    omega
  have words : ∀ p ∈ pairs, macroWord m p.2 = macroWord m p.1 := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact (cw.2 l hl).1
  have value := macroDenote_mergeRegion T.alphabet m R I pairs sub wf.names
    (fun e he => regionIn e (inR e (List.mem_append_left _ he)))
    (fun e he => regionIn e (inR e (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he)))))
    ndI ndSnd (fun e he hI => disIP _ hI _ (List.mem_append_left _ (List.mem_append_right _ he)) rfl)
    (fun p hp h => (List.nodup_append.mp (List.nodup_append.mp ndP).1).2.2 _ (List.mem_map_of_mem hp) _ h rfl)
    (fun p hp => ⟨regionIn _ (inR _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem hp))))),
      fun hI => disIP _ hI _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))) rfl⟩)
    words restPorts (fun c vc => ?_)
  · rw [value]
    unfold macroDenote dropChain
    simp only
    refine (T.netValue_append_one m.1 _ _ ?_ _ _ fun c vc => ?_).symm
    · exact wf.names.sublist (List.Sublist.map _ List.filter_sublist)
    · have ℓI : ℓ ∉ I := fun h => disIP _ h ℓ (by simp) rfl
      have ℓS : ℓ ∉ pairs.map Prod.snd := fun h =>
        (List.nodup_append.mp ndP).2.2 ℓ (List.mem_append_right _ h) ℓ (List.mem_singleton_self _) rfl
      have ℓIn : ℓ ∈ ((m.mergeRegion R I pairs).2.1.map Prod.fst) :=
        (Macro.mem_names_mergeRegion m R I pairs ℓ).mpr ⟨regionIn ℓ (inR ℓ (by simp)),ℓI,ℓS⟩
      have vℓ := vc ℓ ℓIn
      have wℓ : macroWord (m.mergeRegion R I pairs) ℓ = [(T.L.strand s,false)] := by
        rw [Macro.macroWord_mergeRegion m R I pairs ℓ ℓI ℓS]
        exact cw.1 ℓ (linkEnd_mem r₀ links)
      obtain ⟨x,cx,-⟩ := valid_single T.alphabet.dim (wℓ ▸ vℓ)
      exact T.vertexTensor_copy_single m.1 _ c ℓ x cx
  · -- the region: the COPY node of one leg reads one, the chain is the product of the deltas
    have inB : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I → e ∉ pairs.map Prod.snd →
        e ∈ (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I ∧ e ∉ pairs.map Prod.snd)) := fun e he h₁ h₂ => by
      simp [he,h₁,h₂]
    have ℓI : ℓ ∉ I := fun h => disIP _ h ℓ (by simp) rfl
    have ℓS : ℓ ∉ pairs.map Prod.snd := fun h =>
      (List.nodup_append.mp ndP).2.2 ℓ (List.mem_append_right _ h) ℓ (List.mem_singleton_self _) rfl
    have vℓ : Valid T.alphabet.dim (macroWord m ℓ) (c ℓ) :=
      vc ℓ (Or.inl (inB ℓ (regionIn ℓ (inR ℓ (by simp))) ℓI ℓS))
    have vl : ∀ l ∈ links, Valid T.alphabet.dim (macroWord m l.1) (c l.1) ∧
        Valid T.alphabet.dim (macroWord m l.1) (c l.2.1) := by
      intro l hl
      have hf : l.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨(l.1,l.2.1),List.mem_map_of_mem hl,rfl⟩
      have hs : l.2.1 ∈ pairs.map Prod.snd := List.mem_map.mpr ⟨(l.1,l.2.1),List.mem_map_of_mem hl,rfl⟩
      have f₁ : l.1 ∉ I := fun h => disIP _ h _ (List.mem_append_left _ (List.mem_append_left _ hf)) rfl
      have f₂ : l.1 ∉ pairs.map Prod.snd := fun h =>
        (List.nodup_append.mp (List.nodup_append.mp ndP).1).2.2 _ hf _ h rfl
      refine ⟨vc _ (Or.inl (inB _ (regionIn _ (inR _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ hf))))) f₁ f₂)),?_⟩
      rw [← (cw.2 l hl).1]; exact vc _ (Or.inr hs)
    have copyOne : ∀ c' : ℕ → List ℕ, (∀ e ∈ I, Valid T.alphabet.dim (macroWord m e) (c' e)) →
        (∀ e ∉ I, c' e = c e) → vertexTensor T.alphabet m.1 (macroWord m) c' (copyNode T.L [r₀]) = 1 := by
      intro c' vc' out'
      have wr : macroWord m r₀ = [(T.L.strand s,false)] := cw.1 r₀ (head_mem_linkLegs r₀ links)
      have vr : Valid T.alphabet.dim (macroWord m r₀) (c' r₀) := by
        rcases head_mem_dropLast_or_end r₀ links with h | h
        · exact vc' r₀ h
        · rw [out' r₀ (fun h' => ℓI (by rw [show ℓ = r₀ from h.symm]; exact h')),h]; exact vℓ
      obtain ⟨x,cx,-⟩ := valid_single T.alphabet.dim (wr ▸ vr)
      exact T.vertexTensor_copy_single m.1 _ c' r₀ x cx
    have hRsplit : regionValue T.alphabet m.1 (macroWord m) I R c =
        regionValue T.alphabet m.1 (macroWord m) I (linkNodes (T.strip s) r₀ links) c := by
      unfold regionValue
      refine sumCol_congr T.alphabet.dim (macroWord m) I ndI _ _ c fun c' vc' out' => ?_
      simp only [hR,List.map_cons,List.prod_cons,copyOne c' vc' out',one_mul]
    rw [hRsplit,T.oneLegChain_region s m.1 (macroWord m) links r₀ c nd cw vℓ vl]
    simp only [deltaProd,hpairs,chainPairs,List.map_map,Function.comp_def]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    by_cases h : c l.1 = c l.2.1
    · simp [h]
    · simp [h,Ne.symm h]

/-- **The chain on a COPY node of one leg contracts: nodes, names and words** (Section 14): the
other nodes are renamed by
the merge of the `Y` pairs and a COPY node of one leg is put on the last leg; the ribbons outside the inner legs and the
second `Y` ribbons keep their names and words; the word program is kept. -/
theorem dropChain_spec (m : Macro) (s : Bool) (r₀ : ℕ) (links : List StripLink) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ X)) :
    (T.dropChain m s r₀ links).2.2.Perm (X.map (renameNode (mergeRename (chainPairs links))) ++
      [copyNode T.L [linkEnd r₀ links]]) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ (linkLegs r₀ links).dropLast → x ∉ (chainPairs links).map Prod.snd →
      x ∈ (T.dropChain m s r₀ links).2.1.map Prod.fst ∧ macroWord (T.dropChain m s r₀ links) x = macroWord m x) ∧
    (∀ x ∈ (T.dropChain m s r₀ links).2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst) ∧
    (T.dropChain m s r₀ links).1 = m.1 := by
  set R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hR
  set I := (linkLegs r₀ links).dropLast with hI
  set pairs := chainPairs links with hpairs
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have pE : (eraseAll m.2.2 R).Perm X := (List.perm_append_right_iff R).mp
    (((eraseAll_append_perm m.2.2 R sub).trans hn).trans List.perm_append_comm)
  have mw : ∀ x, macroWord (T.dropChain m s r₀ links) x = macroWord (m.mergeRegion R I pairs) x := fun x => rfl
  have mn : (T.dropChain m s r₀ links).2.1 = (m.mergeRegion R I pairs).2.1 := rfl
  refine ⟨?_,fun x hx h₁ h₂ => ?_,fun x hx => ?_,rfl⟩
  · show ((m.mergeRegion R I pairs).2.2 ++ [copyNode T.L [linkEnd r₀ links]]).Perm _
    exact (pE.map _).append_right _
  · rw [mn,Macro.mem_names_mergeRegion,mw,Macro.macroWord_mergeRegion m R I pairs x h₁ h₂]
    exact ⟨⟨hx,h₁,h₂⟩,rfl⟩
  · rw [mn,Macro.mem_names_mergeRegion] at hx
    exact hx.1

/-- **The contraction of a chain on a COPY node of one leg is a typed step** (Section 14): the
merged `Y` ribbons read one
word, and the new COPY node is physical. -/
theorem typedStep_dropChain (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (r₀ : ℕ) (links : List StripLink) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ X))
    (nd : (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links) :
    TypedStep T R m (T.dropChain m s r₀ links) := by
  set Rg := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hRg
  set I := (linkLegs r₀ links).dropLast with hI
  set pairs := chainPairs links with hpairs
  have sub : Rg.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have portsR := T.oneLegChain_portList s r₀ links
  have cntR := List.perm_iff_count.mp portsR
  have ndAll : (I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd ++ [linkEnd r₀ links])).Nodup :=
    chainLegs_nodup r₀ links nd
  obtain ⟨ndI,ndP,disIP⟩ := List.nodup_append.mp ndAll
  have ndFS : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup := (List.nodup_append.mp ndP).1
  have merge := typedStep_mergeRegion T R m wf Rg I pairs sub
    (fun x hx => by
      rw [cntR x,List.count_append,List.count_append,List.count_eq_one_of_mem ndI hx,
        List.count_eq_zero_of_not_mem (fun h => disIP _ hx _ h rfl)])
    (fun p hp => by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      exact (cw.2 l hl).1)
    (fun p hp => ⟨fun h => disIP _ h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))) rfl,
      fun h => (List.nodup_append.mp ndFS).2.2 _ (List.mem_map_of_mem hp) _ h rfl⟩)
    ndFS
  refine merge.trans T ⟨⟨[],by simp [dropChain,Macro.mergeRegion]⟩,fun v hv => ?_⟩
  simp only [dropChain,List.mem_append,List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact Or.inl ⟨v,hv,rfl,rfl⟩
  · exact Or.inr (P.copy _ _)

end ReplayTable

end SymPlGH.Record.Direct
