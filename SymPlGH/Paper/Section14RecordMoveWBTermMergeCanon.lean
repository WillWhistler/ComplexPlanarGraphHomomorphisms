module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeGhosts

/-!
# The unshaded bigon on records: the cleaned readings after the merge (Theorem 14.10)

The decorations of the state after the merge, marks stripped and ghosts removed (`OState.canonBase`), are those of
the state before it read through the cut, with the white corner beyond the stem of the deleted `P` merged
(`mgCanonDeco`, `merge_canon_deco`); a face that does not read that corner reads as before (`merge_canon_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The cleaned decorations after the merge, at the original addresses**: the corner names of the merge, the
contents of the white corners of the merge with the marks and the legs of the ghosts `G` dropped, the fringes of the
black faces cleaned. -/
def mgCanonDeco (st : OState D) (pl : MergePlan D) (G : List ℕ) : Deco D :=
  ⟨st.S.right, st.C.shore, st.mgCname pl, fun x => ((st.mgSeg pl x).filter notMark).filter (ghostKeep G),
    fun x => if x ∈ st.blacks.flatten then fringeClean (st.fringes x) else st.fringes x⟩

section Canon

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **A surviving dart lies in a black face after the merge exactly when it did before.** -/
theorem merge_mem_blacks (e : (move.cut st.C).Dart) :
    e ∈ (st.mgNext Kt move).blacks.flatten ↔ (move.cut st.C).flag e ∈ st.blacks.flatten := by
  set f := (move.cut st.C).flag
  have hc := (move.cut_flag_iff st.C (f e)).mp ⟨e, rfl⟩
  show e ∈ (((pl.Fx ++ pl.Fy) :: pl.restB).map (pullList f)).flatten ↔ _
  rw [dat.blacks]
  simp only [List.mem_flatten, List.mem_map, List.mem_cons]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, he⟩
    rw [mem_pullList] at he
    rcases hL with rfl | hL
    · rcases List.mem_append.mp he with h | h
      · exact ⟨_, .inl rfl, List.mem_cons_of_mem _ h⟩
      · exact ⟨_, .inr (.inl rfl), List.mem_cons_of_mem _ h⟩
    · exact ⟨L, .inr (.inr hL), he⟩
  · rintro ⟨L, hL, he⟩
    rcases hL with rfl | rfl | hL
    · rcases List.mem_cons.mp he with h | h
      · exact absurd h hc.2.2.1
      · exact ⟨_, ⟨_, .inl rfl, rfl⟩, by rw [mem_pullList]; exact List.mem_append_left _ h⟩
    · rcases List.mem_cons.mp he with h | h
      · exact absurd h hc.2.2.2
      · exact ⟨_, ⟨_, .inl rfl, rfl⟩, by rw [mem_pullList]; exact List.mem_append_right _ h⟩
    · exact ⟨_, ⟨L, .inr hL, rfl⟩, by rw [mem_pullList]; exact he⟩

include inv dat in
/-- **The cleaned decorations after the merge** are `mgCanonDeco` read through the cut. -/
theorem merge_canon_deco :
    (st.mgNext Kt move).strip.canonBase.deco =
      (mgCanonDeco st pl st.strip.ghostLegsAll).comap (move.cut st.C).flag (move.cut st.C).map.right
        (move.cut st.C).colouring.shore := by
  have hG := merge_ghostList inv dat move (Kt := Kt)
  show (⟨_, _, _, fun x => ((st.mgNext Kt move).strip.seg x).filter (ghostKeep (st.mgNext Kt move).strip.ghostLegsAll),
    fun x => if x ∈ (st.mgNext Kt move).strip.blacks.flatten then fringeClean ((st.mgNext Kt move).strip.fringes x)
      else (st.mgNext Kt move).strip.fringes x⟩ : Deco _) = _
  simp only [Deco.comap, mgCanonDeco]
  congr 1
  · funext x
    simp only [Function.comp_apply, OState.ghostLegsAll, hG]
    rfl
  · funext x
    simp only [Function.comp_apply]
    have hm := merge_mem_blacks inv dat move (Kt := Kt) x
    show (if x ∈ (st.mgNext Kt move).blacks.flatten then fringeClean (st.fringes ((move.cut st.C).flag x))
      else st.fringes ((move.cut st.C).flag x)) = _
    by_cases h : x ∈ (st.mgNext Kt move).blacks.flatten
    · simp only [h, hm.mp h, if_true]
    · have h' : (move.cut st.C).flag x ∉ st.blacks.flatten := fun h' => h (hm.mpr h')
      simp only [h, h', if_false]

include inv dat in
/-- **The cleaned reading after the merge** is the reading of `mgCanonDeco` at the original addresses. -/
theorem merge_canon_reading_eq (L : List (move.cut st.C).Dart) :
    (st.mgNext Kt move).strip.canonBase.deco.reading L =
      (mgCanonDeco st pl st.strip.ghostLegsAll).reading (L.map (move.cut st.C).flag) := by
  rw [merge_canon_deco inv dat move]
  exact Deco.comap_reading _ (move.cut st.C).flag (fun e => (move.cut st.C).mate e) L

/-- The decorations of the cleaned state before the merge. -/
theorem canonBase_deco_eq (t : OState D) :
    t.strip.canonBase.deco = ⟨t.S.right, t.C.shore, t.cname,
      fun x => ((t.seg x).filter notMark).filter (ghostKeep t.strip.ghostLegsAll),
      fun x => if x ∈ t.blacks.flatten then fringeClean (t.fringes x) else t.fringes x⟩ := rfl

/-- **A face that does not read the corner beyond the stem reads, cleaned, as before the merge.** -/
theorem merge_canon_reading {L : List D} (hL : ∀ w ∈ L, st.S.right w ≠ st.mgBeyond pl) :
    (mgCanonDeco st pl st.strip.ghostLegsAll).reading L = st.strip.canonBase.deco.reading L := by
  rw [canonBase_deco_eq]
  apply Deco.reading_congr_seg
  · rfl
  · rfl
  intro w hw
  show ((st.mgSeg pl (st.S.right w)).filter notMark).filter (ghostKeep st.strip.ghostLegsAll) = _
  simp only [OState.mgSeg, Function.update_of_ne (hL w hw)]

include inv dat in
/-- **The legs moved or removed by the merge are not legs of ghosts**: the first side of the root strip of `x` and the
two sides of the stack lie in the cleaned tree of `x`, whose legs are distinct and in no other tree. -/
theorem acd_not_ghost {n : ℕ} (hn : n ∈ pl.acd) : n ∉ st.strip.ghostLegsAll := by
  obtain ⟨hrest, hTy, hfr, -⟩ := dat.legs_off_x inv hn
  have hx := (dat.acd_ok inv).2.1 n hn
  intro h
  obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨v, hv, hgv⟩ := List.mem_flatMap.mp hg
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    have hgl : n ∈ v₀.tree.legs := by
      have := (ghosts_subperm_legs v₀.tree.stripMarks).subset (List.mem_flatMap.mpr ⟨g, hgv, hng⟩)
      rwa [CTree.legs_stripMarks] at this
    rw [dat.verts] at hv₀
    rcases List.mem_cons.mp hv₀ with rfl | hv₀
    · -- the tree of `x`: `n` is a leg of its cleaned tree and of one of its ghosts
      have hnd : (st.mgX pl).tree.stripMarks.legs.Nodup := by
        rw [CTree.legs_stripMarks]; exact (dat.legsX_ok inv).1
      have hp := CTree.legs_perm_gclean (st.mgX pl).tree.stripMarks
      obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
      obtain ⟨hgA, hngA⟩ := gclean_stackOn_leaf (st.cname (st.mgKz pl)) pl.ps
      obtain ⟨e₁, -⟩ := cleanTree_copy (stripMarks_stackOn_leaf_of_ne hk₁ hk₂ pl.ps) hgA hngA pl.Tr
      have hcl : n ∈ (st.mgX pl).tree.stripMarks.gclean.legs := by
        show n ∈ (CTree.strip pl.W pl.a pl.b
          (.copy (.cons (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr))).stripMarks.gclean.legs
        have hs₁ : (CTree.strip pl.W pl.a pl.b
            (.copy (.cons (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr))).stripMarks.gclean =
            .strip pl.W pl.a pl.b (CTree.copy (.cons (SymPlGH.Decision.Even.Open.stackOn pl.ps
              (.leaf (st.cname (st.mgKz pl)))) pl.Tr)).stripMarks.gclean :=
          rfl
        rw [hs₁, stackOn_open, e₁, ← stackOn_open]
        have hn' : n ∈ pl.a ∨ n ∈ stackFirst pl.ps ∨ n ∈ stackSecond pl.ps := by
          simpa [MergePlan.acd, List.mem_append] using hn
        simp only [CTree.legs, CForest.legs, legs_stackOn_leaf, List.mem_append]
        tauto
      have hgh : n ∈ (st.mgX pl).tree.stripMarks.ghosts.flatMap CTree.legs := List.mem_flatMap.mpr ⟨g, hgv, hng⟩
      have := (hp.nodup_iff.mp hnd)
      exact (List.nodup_append.mp this).2.2 n hcl n hgh rfl
    · rcases List.mem_cons.mp hv₀ with rfl | hv₀
      · apply hTy
        simpa [OState.mgY, CTree.legs, CForest.legs] using hgl
      · exact hrest v₀ hv₀ hgl
  · obtain ⟨e, he, hge⟩ := List.mem_flatMap.mp hg
    exact hfr e he ((fringeGhosts_subperm _).subset (List.mem_flatMap.mpr ⟨g, hge, hng⟩))

end Canon

end SymPlGH.Paper.Section14Record
