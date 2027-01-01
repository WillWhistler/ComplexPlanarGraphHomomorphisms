module

public import SymPlGH.Even.Direct.DrawingStep

/-!
# A region replacement keeps the drawing well formed

See Section 14. Replacing the nodes `R` with their internal ribbons
`I` by the nodes `R'` with the new ribbons `fresh` keeps every ribbon at exactly two ports when each
ribbon kept at the boundary has as many ports in `R'` as in `R` and every new ribbon has two ports in
`R'`.

* `Macro.wellFormed_replaceRegion`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The port list is additive over concatenation. -/
theorem portList_append (R S : List MacroVertex) : portList (R ++ S) = portList R ++ portList S := by
  simp [portList]

/-- **A region replacement keeps the drawing well formed** (Section 14). -/
theorem Macro.wellFormed_replaceRegion (m : Macro) (wf : m.WellFormed) (R R' : List MacroVertex) (I : List ℕ)
    (fresh : List (ℕ × ℕ)) (sub : R.Subperm m.2.2)
    (ndFresh : (fresh.map Prod.fst).Nodup) (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (internal : ∀ x ∈ I, (portList R).count x = 2)
    (boundary : ∀ x, x ∉ I → x ∉ fresh.map Prod.fst → (portList R').count x = (portList R).count x)
    (newTwice : ∀ x ∈ fresh.map Prod.fst, (portList R').count x = 2)
    (newPorts : ∀ v ∈ R', ∀ p ∈ v.2, (p.1 ∈ m.2.1.map Prod.fst ∧ p.1 ∉ I) ∨ p.1 ∈ fresh.map Prod.fst)
    (addresses : ∀ r ∈ fresh, r.2 < m.1.length)
    (recipes : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    (m.replaceRegion R R' I fresh).WellFormed := by
  set rest := eraseAll m.2.2 R with hrest
  have perm : (rest ++ R).Perm m.2.2 := eraseAll_append_perm m.2.2 R sub
  have restSub : ∀ v ∈ rest, v ∈ m.2.2 := fun v hv => perm.subset (List.mem_append_left _ hv)
  have countOld : ∀ x, (portList m.2.2).count x = (portList rest).count x + (portList R).count x := by
    intro x
    rw [← List.count_append,← portList_append]
    exact ((perm.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq x).symm
  have restAway : ∀ x ∈ I, (portList rest).count x = 0 := by
    intro x hx
    refine List.count_eq_zero_of_not_mem fun h => ?_
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp h
    exact eraseAll_away m wf R sub x (internal x hx) v hv hp
  have names : (m.replaceRegion R R' I fresh).ribbonNames =
      (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) ++ fresh.map Prod.fst := by
    simp [Macro.replaceRegion,Macro.ribbonNames,List.filter_map,Function.comp_def]
  have nodes : (m.replaceRegion R R' I fresh).2.2 = rest ++ R' := rfl
  have keptNames : ∀ e, e ∈ (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) ↔ e ∈ m.2.1.map Prod.fst ∧ e ∉ I := by
    intro e; simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [names]
    refine List.nodup_append.mpr ⟨wf.names.filter _,ndFresh,fun x hx y hy e => ?_⟩
    subst e
    have k := (keptNames x).mp hx
    exact k.2 (freshOut x hy k.1)
  · intro v hv port hp
    rw [names]
    rw [nodes] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have inN := wf.ports v (restSub v hv) port hp
      have notI : port.1 ∉ I := fun h => eraseAll_away m wf R sub port.1 (internal port.1 h) v hv (List.mem_map_of_mem hp)
      exact List.mem_append_left _ ((keptNames _).mpr ⟨inN,notI⟩)
    · rcases newPorts v hv port hp with h | h
      · exact List.mem_append_left _ ((keptNames _).mpr h)
      · exact List.mem_append_right _ h
  · intro e he
    rw [names] at he
    rw [nodes]
    change (portList (rest ++ R')).count e = 2
    rw [portList_append,List.count_append]
    rcases List.mem_append.mp he with h | h
    · obtain ⟨eN,eI⟩ := (keptNames e).mp h
      by_cases ef : e ∈ fresh.map Prod.fst
      · exact absurd (freshOut e ef eN) eI
      · rw [boundary e eI ef]
        have := wf.twice e eN
        rw [show (m.2.2.flatMap fun v => v.2.map Prod.fst) = portList m.2.2 from rfl,countOld] at this
        exact this
    · rw [newTwice e h]
      by_cases eN : e ∈ m.2.1.map Prod.fst
      · rw [restAway e (freshOut e h eN)]
      · have : (portList rest).count e = 0 := List.count_eq_zero_of_not_mem fun hp => by
          obtain ⟨v,hv,hp'⟩ := List.mem_flatMap.mp hp
          obtain ⟨p,hp'',eq⟩ := List.mem_map.mp hp'
          exact eN (eq ▸ wf.ports v (restSub v hv) p hp'')
        rw [this]
  · intro r hr
    simp only [Macro.replaceRegion,List.mem_append,List.mem_filter] at hr
    rcases hr with ⟨hr,_⟩ | hr
    · exact wf.addresses r hr
    · exact addresses r hr
  · intro v hv recipe hrec
    rw [nodes] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact wf.recipes v (restSub v hv) recipe hrec
    · exact recipes v hv recipe hrec

/-- If `a :: R` is a subpermutation of `l`, then `a` remains in `l` after erasing `R`. -/
theorem mem_eraseAll_of_subperm (l R : List MacroVertex) (a : MacroVertex) (sub : (a :: R).Subperm l) :
    a ∈ eraseAll l R := by
  have subR : R.Subperm l := (List.sublist_cons_self a R).subperm.trans sub
  have perm := eraseAll_append_perm l R subR
  have cnt := List.subperm_ext_iff.mp sub a (List.mem_cons_self)
  rw [← perm.count_eq,List.count_append,List.count_cons_self] at cnt
  exact List.count_pos_iff.mp (by omega)

/-- **A region replacement keeps the drawing well formed**, the ports of the two regions given as
lists: the old region has its internal ribbons twice and the boundary ribbons `Bd`, the new region its
new ribbons twice and the same boundary ribbons. -/
theorem Macro.wellFormed_replaceRegion_ports (m : Macro) (wf : m.WellFormed) (R R' : List MacroVertex) (I : List ℕ)
    (fresh : List (ℕ × ℕ)) (sub : R.Subperm m.2.2) (Bd : List ℕ)
    (portsR : (portList R).Perm (I ++ (I ++ Bd)))
    (portsR' : (portList R').Perm (fresh.map Prod.fst ++ (fresh.map Prod.fst ++ Bd)))
    (ndI : I.Nodup) (ndFresh : (fresh.map Prod.fst).Nodup)
    (IBd : ∀ x ∈ I, x ∉ Bd) (FBd : ∀ x ∈ fresh.map Prod.fst, x ∉ Bd)
    (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (addresses : ∀ r ∈ fresh, r.2 < m.1.length)
    (recipes : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    (m.replaceRegion R R' I fresh).WellFormed := by
  have cntR := List.perm_iff_count.mp portsR
  have cntR' := List.perm_iff_count.mp portsR'
  have regionNames : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (sub.subset hv) p hp'
  refine m.wellFormed_replaceRegion wf R R' I fresh sub ndFresh freshOut
    (fun x hx => by
      rw [cntR x,List.count_append,List.count_append,List.count_eq_one_of_mem ndI hx,
        List.count_eq_zero_of_not_mem (IBd x hx)])
    (fun x xI xF => by
      rw [cntR x,cntR' x]
      simp only [List.count_append,List.count_eq_zero_of_not_mem xI,List.count_eq_zero_of_not_mem xF])
    (fun x hx => by
      rw [cntR' x,List.count_append,List.count_append,List.count_eq_one_of_mem ndFresh hx,
        List.count_eq_zero_of_not_mem (FBd x hx)])
    (fun v hv p hp => by
      have mem : p.1 ∈ portList R' := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
      have := portsR'.subset mem
      rcases List.mem_append.mp this with h | h
      · exact Or.inr h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr h
        · have inR : p.1 ∈ portList R := portsR.symm.subset (List.mem_append_right _ (List.mem_append_right _ h))
          exact Or.inl ⟨regionNames _ inR,fun hI => IBd _ hI h⟩)
    addresses recipes

end SymPlGH.Record.Direct
