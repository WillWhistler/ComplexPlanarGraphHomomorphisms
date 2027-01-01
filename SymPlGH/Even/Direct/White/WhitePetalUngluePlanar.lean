module

public import SymPlGH.Even.Direct.White.WhitePetalUnglue
public import SymPlGH.Even.Direct.White.WhitePetalPlanar

/-!
# The ungluing keeps the drawing plane

Lemma 14.23 (every writer replaces a region by a plane gadget). The
ungluing replaces an owner by the owner with one more port and a vacuum reading the born wire on that port: the new
region contracts along the born wire back to the row of the owner (`unglueWriteLast_isPlanar`,
`unglueWriteFirst_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

/-- The labels of a region read the port names of its nodes. -/
theorem label_name_of_rows {lab : List (List (ℕ × Bool))} {R : List MacroVertex}
    (h : lab.map (List.map Prod.fst) = R.map (fun v => v.2.map Prod.fst)) {y : ℕ × Bool} (hy : y ∈ lab.flatten) :
    ∃ v ∈ R, y.1 ∈ v.2.map Prod.fst := by
  have hm : y.1 ∈ lab.flatten.map Prod.fst := List.mem_map_of_mem hy
  have e : lab.flatten.map Prod.fst = portList R := by
    rw [List.map_flatten,h]
    simp [portList,List.flatMap]
  rw [e] at hm
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hm
  exact ⟨v,hv,hp⟩

/-- **The labels of a region with one born wire added**: fresh labels on a new name keep the labels distinct and
mated. -/
theorem labels_born {lv : List (ℕ × Bool)} {labX : List (List (ℕ × Bool))} {r : ℕ}
    (nd : ([lv] ++ labX).flatten.Nodup) (mate : LabelsMated ([lv] ++ labX))
    (freshR : ∀ y ∈ ([lv] ++ labX).flatten, y.1 ≠ r) (rows' : List (List (ℕ × Bool)))
    (hflat : rows'.flatten.Perm (lv ++ [(r,true),(r,false)])) :
    (rows' ++ labX).flatten.Nodup ∧ LabelsMated (rows' ++ labX) := by
  refine regionLabels_ok [lv] rows' labX lv [] [(r,true),(r,false)] (by simp) (by simpa using hflat) nd mate
    (by simp) ?_ (by simp) ?_
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> simp [flipEnd']
  · intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> exact (freshR y hy).symm

/-- **The ungluing of the last factor keeps the drawing plane** (Section 14). -/
theorem unglueWriteLast_isPlanar (m : Macro) (wf : m.WellFormed) {v : MacroVertex} {Z : List MacroVertex}
    (hn : m.2.2.Perm (v :: Z)) (vb J : Expr) (κ ω x y r : ℕ) (fresh : r ∉ m.2.1.map Prod.fst)
    (planar : m.toMap.IsPlanar) : (unglueWriteLast m v vb J κ ω x y r).toMap.IsPlanar := by
  have nodes := Macro.replaceRegion_nodes (m.extendWords (unglueWords m y)) [v]
    [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])] []
    [(r,m.1.length + 2)]
    Z hn
  refine Macro.isPlanar_of_regionSteps m _ wf [v] _ Z hn (nodes.trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mated
  obtain ⟨lv,l₁,rfl,hlv,hl₁⟩ := List.map_eq_cons_iff.mp hR
  obtain rfl : l₁ = [] := List.map_eq_nil_iff.mp hl₁
  have freshR : ∀ y' ∈ ([lv] ++ labX).flatten, y'.1 ≠ r := by
    intro y' hy' e
    rcases List.mem_append.mp (by simpa [List.flatten_append] using hy' : y' ∈ lv ++ labX.flatten) with h | h
    · have hm : y'.1 ∈ lv.map Prod.fst := List.mem_map_of_mem h
      rw [hlv] at hm
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hm
      exact fresh (e ▸ hq' ▸ wf.ports v (hn.symm.subset List.mem_cons_self) q hq)
    · obtain ⟨w,hw,hp⟩ := label_name_of_rows hX h
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hp
      exact fresh (e ▸ hq' ▸ wf.ports w (hn.symm.subset (List.mem_cons_of_mem _ hw)) q hq)
  obtain ⟨nd',mate'⟩ := labels_born nd mated freshR [lv ++ [(r,true)],[(r,false)]] (by simp)
  refine ⟨[lv ++ [(r,true)],[(r,false)]],lv,?_,nd',mate',LabelSteps.refl _,?_⟩
  · simp [hlv]
  · refine LabelSteps.rotate _ ((r,true) :: lv) _ _ List.isRotated_append ?_
    refine LabelSteps.contract (r,true) lv [] [] [lv] ?_
    rw [List.append_nil]
    exact LabelSteps.refl _

/-- **The ungluing of the first factor keeps the drawing plane** (Section 14). -/
theorem unglueWriteFirst_isPlanar (m : Macro) (wf : m.WellFormed) {v : MacroVertex} {Z : List MacroVertex}
    (hn : m.2.2.Perm (v :: Z)) (va J : Expr) (κ ω x y r : ℕ) (fresh : r ∉ m.2.1.map Prod.fst)
    (planar : m.toMap.IsPlanar) : (unglueWriteFirst m v va J κ ω x y r).toMap.IsPlanar := by
  have nodes := Macro.replaceRegion_nodes (m.extendWords (unglueWords m y)) [v]
    [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])] []
    [(r,m.1.length + 2)]
    Z hn
  refine Macro.isPlanar_of_regionSteps m _ wf [v] _ Z hn (nodes.trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mated
  obtain ⟨lv,l₁,rfl,hlv,hl₁⟩ := List.map_eq_cons_iff.mp hR
  obtain rfl : l₁ = [] := List.map_eq_nil_iff.mp hl₁
  have freshR : ∀ y' ∈ ([lv] ++ labX).flatten, y'.1 ≠ r := by
    intro y' hy' e
    rcases List.mem_append.mp (by simpa [List.flatten_append] using hy' : y' ∈ lv ++ labX.flatten) with h | h
    · have hm : y'.1 ∈ lv.map Prod.fst := List.mem_map_of_mem h
      rw [hlv] at hm
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hm
      exact fresh (e ▸ hq' ▸ wf.ports v (hn.symm.subset List.mem_cons_self) q hq)
    · obtain ⟨w,hw,hp⟩ := label_name_of_rows hX h
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hp
      exact fresh (e ▸ hq' ▸ wf.ports w (hn.symm.subset (List.mem_cons_of_mem _ hw)) q hq)
  obtain ⟨nd',mate'⟩ := labels_born nd mated freshR [(r,true) :: lv,[(r,false)]] (by
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append]
    exact List.perm_middle.symm)
  refine ⟨[(r,true) :: lv,[(r,false)]],lv,?_,nd',mate',LabelSteps.refl _,?_⟩
  · simp [hlv]
  · refine LabelSteps.contract (r,true) lv [] [] [lv] ?_
    rw [List.append_nil]
    exact LabelSteps.refl _

end SymPlGH.Record.Direct
