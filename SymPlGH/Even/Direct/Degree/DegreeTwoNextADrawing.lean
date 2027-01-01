module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAData

/-!
# Auxiliary facts for the drawing after the degree-two move of case A

See Section 14. The moved chain of a clearing is the list of the strips of
the darts at the cleared vertex, each strip read from the new leg of its dart (`stripChain_clearLinks`). In a
well-formed drawing a ribbon met by two given ports meets no other node (`ports_off_of_twice`); after the fusion of
case A the leg of the fused corner and of the fused COPY node is such a ribbon, so the exchange of names of the fusion
fixes every other node of the drawing (`swap_fixes_of_twice`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The cleared leg of a chain headed by another name is the cleared leg of the rest. -/
theorem clearLeg_cons_of_ne (o f w r : ℕ) (rest : List (ℕ × ℕ × ℕ)) (h : o ≠ r) :
    clearLeg ((o,f,w) :: rest) r = clearLeg rest r := by
  simp [clearLeg,List.find?_cons,h]

/-- The cleared leg of a chain headed by its own name is its new name. -/
theorem clearLeg_cons_self (o f w : ℕ) (rest : List (ℕ × ℕ × ℕ)) : clearLeg ((o,f,w) :: rest) o = f := by
  simp [clearLeg,List.find?_cons]

/-- **The moved chain of a clearing**: its strips, each read from the new leg at its old leg. -/
theorem stripChain_clearLinks (label : ℕ) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), (ts.map (·.1)).Nodup →
    stripChain label yIn ts =
      (ts.map (·.1)).flatMap fun r => linkNodes label (clearLeg ts r) ((clearLinks yIn ts).lookup r).toList
  | _, [], _ => rfl
  | yIn, (o,f,w) :: rest, nd => by
      have nd' := List.nodup_cons.mp nd
      simp only [stripChain,List.map_cons,List.flatMap_cons,clearLinks]
      have head : linkNodes label (clearLeg ((o,f,w) :: rest) o)
          (((o,(yIn,w,o,false)) :: clearLinks w rest).lookup o).toList = [stripNode label o yIn w f] := by
        rw [clearLeg_cons_self]
        simp [List.lookup,linkNodes]
      rw [head,stripChain_clearLinks label w rest nd'.2]
      congr 1
      refine List.flatMap_congr fun r hr => ?_
      have ne : o ≠ r := fun h => nd'.1 (h ▸ hr)
      rw [clearLeg_cons_of_ne o f w r rest ne]
      have : (((o,(yIn,w,o,false)) :: clearLinks w rest).lookup r) = (clearLinks w rest).lookup r := by
        simp [List.lookup,Ne.symm ne,beq_false_of_ne (Ne.symm ne)]
      rw [this]

/-- The end of a host path is its start or the outgoing host ribbon of one of its leaves. -/
theorem hostPath_end : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b → b = a ∨ ∃ f ∈ fs, b = f.hostOut
  | [], _, _, h => Or.inl h
  | f :: fs, _, b, ⟨_,path⟩ => by
      rcases hostPath_end fs f.hostOut b path with h | ⟨g,hg,h⟩
      · exact Or.inr ⟨f,List.mem_cons_self,h⟩
      · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,h⟩

/-- **A ribbon met by two given ports meets no other node** of a well-formed drawing. -/
theorem ports_off_of_twice (d : Macro) (wf : d.WellFormed) (X : List MacroVertex) (u v : MacroVertex)
    (hn : d.2.2.Perm (X ++ [u,v])) (e : ℕ) (he : e ∈ d.2.1.map Prod.fst) (hu : e ∈ u.2.map Prod.fst)
    (hv : e ∈ v.2.map Prod.fst) : ∀ x ∈ X, ∀ p ∈ x.2, p.1 ≠ e := by
  intro x hx p hp hpe
  have two := wf.twice e he
  have c := (hn.flatMap_right fun v => v.2.map Prod.fst).count_eq e
  rw [two,List.flatMap_append,List.count_append] at c
  have cX : 1 ≤ (X.flatMap fun v => v.2.map Prod.fst).count e :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨x,hx,hpe ▸ List.mem_map_of_mem hp⟩)
  have cu := List.count_pos_iff.mpr hu
  have cv := List.count_pos_iff.mpr hv
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append] at c
  omega

/-- **The exchange of names of a fusion fixes the other nodes**: if the drawing has the nodes `X` renamed by the
exchange of `a` and `c` and two nodes meeting `c`, and `a` names no ribbon, every node of `X` is fixed by the exchange. -/
theorem swap_fixes_of_twice (d : Macro) (wf : d.WellFormed) (X : List MacroVertex) (u v : MacroVertex) (a c : ℕ)
    (hn : d.2.2.Perm (X.map (renameNode (Equiv.swap a c)) ++ [u,v])) (hc : c ∈ d.2.1.map Prod.fst)
    (hu : c ∈ u.2.map Prod.fst) (hv : c ∈ v.2.map Prod.fst) (ha : a ∉ d.2.1.map Prod.fst) :
    ∀ x ∈ X, renameNode (Equiv.swap a c) x = x := by
  intro x hx
  have off := ports_off_of_twice d wf _ u v hn c hc hu hv
  have xin : renameNode (Equiv.swap a c) x ∈ d.2.2 := hn.symm.subset (List.mem_append_left _ (List.mem_map_of_mem hx))
  refine renameNode_eq_self _ _ fun p hp => ?_
  have hp' : (Equiv.swap a c p.1,p.2) ∈ (renameNode (Equiv.swap a c) x).2 := by
    simp only [renameNode,List.mem_map]; exact ⟨p,hp,rfl⟩
  have n₁ := off _ (List.mem_map_of_mem hx) _ hp'
  have n₂ : Equiv.swap a c p.1 ≠ a := fun h => ha (h ▸ wf.ports _ xin _ hp')
  simp only at n₁ n₂
  have pa : p.1 ≠ c := fun h => n₂ (by rw [h,Equiv.swap_apply_right])
  have pc : p.1 ≠ a := fun h => n₁ (by rw [h,Equiv.swap_apply_left])
  exact Equiv.swap_apply_of_ne_of_ne pc pa

/-- The stem of a dart at a cleared vertex: the moved strip, then the old stem from the old root. -/
theorem linkNodes_clearPrefix (label : ℕ) (r : ℕ) (rest : List StripLink) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    linkNodes label (clearLeg ts r) (((clearLinks yIn ts).lookup r).toList ++ rest) =
      linkNodes label (clearLeg ts r) ((clearLinks yIn ts).lookup r).toList ++ linkNodes label r rest
  | _, [] => by simp [clearLeg,clearLinks,List.lookup,linkNodes]
  | yIn, (o,f,w) :: ts => by
      by_cases h : o = r
      · subst h
        rw [clearLeg_cons_self]
        simp [clearLinks,List.lookup,linkNodes]
      · rw [clearLeg_cons_of_ne o f w r ts h]
        have : (((o,(yIn,w,o,false)) :: clearLinks w ts).lookup r) = (clearLinks w ts).lookup r := by
          simp [List.lookup,Ne.symm h,beq_false_of_ne (Ne.symm h)]
        simp only [clearLinks]
        rw [this]
        exact linkNodes_clearPrefix label r rest w ts

end SymPlGH.Record.Direct
