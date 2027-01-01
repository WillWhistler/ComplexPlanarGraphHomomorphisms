module

public import SymPlGH.Even.Direct.StemChain
public import SymPlGH.Even.Direct.DrawingSame
public import SymPlGH.Even.Direct.Degree.DegreeTwoMove

/-!
# Contracting a stem keeps the drawing plane

Lemmas 14.8 and 14.23 (the writers replace a region by a plane gadget, so
the drawing stays plane). The contraction of the stem of a corner (`Macro.mergeRegion` of its stem region, with the
identifications of its `Y` ribbons and its host ribbons) keeps a plane drawing plane (`mergeStem_isPlanar`): on the
port label rows, the stem contracts along its legs and its identified ports dissolve (`stemContract`), and the
remaining rows are the label rows of the contracted drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Contracting a stem keeps the drawing plane** (Section 14). -/
theorem mergeStem_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ a b : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : m.2.2.Perm (T.stemRegion s r₀ a b links ++ X))
    (nd : (a :: b :: (linkLegs r₀ links ++ chainYs links)).Nodup) (planar : m.toMap.IsPlanar) :
    (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)).toMap.IsPlanar := by
  set R := T.stemRegion s r₀ a b links with hR
  set ρ := mergeRename (stemPairs a b links) with hρ
  -- the drawing with the stem first
  set m₀ : Macro := (m.1,(m.2.1,R ++ X)) with hm₀
  obtain ⟨lab₀,-,pl₀,planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf) (show m₀.2.2.Perm m.2.2 from hn.symm)
    planar
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  -- the label rows of the stem and of the rest
  have names := pl₀.names
  simp only [hm₀,hR,ReplayTable.stemRegion,List.cons_append,List.map_cons,List.map_append,List.append_assoc]
    at names
  obtain ⟨c,rest₁,rfl,hc,hrest₁⟩ := List.map_eq_cons_iff.mp names
  obtain ⟨labs,rest₂,rfl,hlabs,hrest₂⟩ := List.map_eq_append_iff.mp hrest₁
  obtain ⟨cl,Xlab,rfl,hcl,hX⟩ := List.map_eq_cons_iff.mp (by simpa using hrest₂)
  obtain ⟨c₀,rfl,hc₀⟩ : ∃ c₀ : ℕ × Bool, c = [c₀] ∧ c₀.1 = r₀ := by
    match c, hc with
    | [c₀], hc => exact ⟨c₀,rfl,by simpa [copyNode] using hc⟩
  have hcl' : cl.map Prod.fst = [linkEnd r₀ links,a,b] := by simpa [cornerNode] using hcl
  obtain ⟨X',rowsX,namesX⟩ := stemContract (T.strip s) r₀ a b links c₀ labs cl Xlab hc₀ hlabs hcl' nd
    (by simpa using rows₀)
  -- the contracted rest, in the order of `X`
  set mX : Macro := (m.1,(m.2.1,X.map (renameNode ρ))) with hmX
  have plX : mX.PortLabels X' := by
    refine ⟨?_,rowsX.nodup,fun r f hrf => by
      have := rowsX.mate (r,f) hrf
      simpa [flipEnd'] using this⟩
    rw [namesX,hX]
    simp only [hmX,List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp [renameNode,List.map_map,Function.comp_def,hρ]
  have planarX : mX.toMap.IsPlanar := (mX.isPlanar_iff_rowsPlanar plX).mpr rowsX
  -- the contracted drawing has the nodes of `mX` in another order
  have perm : (m.mergeRegion R (linkLegs r₀ links) (stemPairs a b links)).2.2.Perm mX.2.2 := by
    simp only [Macro.mergeRegion,hmX]
    refine List.Perm.map _ ?_
    have := eraseAll_perm R hn
    rwa [eraseAll_append_left] at this
  obtain ⟨-,-,-,done⟩ := Macro.isPlanar_of_perm plX perm planarX
  exact done

/-- **The two contractions of a degree-two move keep the drawing plane** (Section 14). -/
theorem degreeTwoLeaf_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (rz : ℕ) (Lz : List StripLink)
    (az bz : ℕ) (ry : ℕ) (Ly : List StripLink) (ay hy : ℕ) (X₀ : List MacroVertex)
    (hn : m.2.2.Perm (T.stemRegion (!s) rz az bz Lz ++ (T.stemRegion s ry ay hy Ly ++ X₀)))
    (ndz : (az :: bz :: (linkLegs rz Lz ++ chainYs Lz)).Nodup)
    (cwz : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (!s)) rz Lz)
    (waz : macroWord m az = [(T.L.host,false)]) (wbz : macroWord m bz = [(T.L.host,false)])
    (ndy : (ay :: hy :: (linkLegs ry Ly ++ chainYs Ly)).Nodup)
    (fixed : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly),
      e ∉ linkLegs rz Lz ∧ e ∉ (stemPairs az bz Lz).map Prod.snd)
    (planar : m.toMap.IsPlanar) : (T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy).toMap.IsPlanar := by
  set ρ := mergeRename (stemPairs az bz Lz) with hρ
  set m₁ := m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz) with hm₁
  obtain ⟨-,wf₁,nodes₁⟩ := T.mergeStem_spec m wf (!s) rz az bz Lz _ hn ndz cwz waz wbz
  have planar₁ : m₁.toMap.IsPlanar := mergeStem_isPlanar T m wf (!s) rz az bz Lz _ hn ndz planar
  have fixE : ∀ e ∈ ay :: hy :: (linkLegs ry Ly ++ chainYs Ly), ρ e = e := fun e he =>
    mergeRename_off_snd _ e (fixed e he).2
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
  exact mergeStem_isPlanar T m₁ wf₁ s ry ay hy Ly _ hn₁ ndy planar₁

end SymPlGH.Record.Direct
