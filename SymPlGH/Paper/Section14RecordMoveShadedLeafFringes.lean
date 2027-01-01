module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafTrees
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDarts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape

/-!
# The fringes after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

The state after the shaded doubled leaf keeps the fringe of every surviving dart (`SLCase.Valid.final_fringes`), and
the record after the move keeps the stretch of every surviving dart, renumbered; so the fringes of the state after the
move match the stretches of the record after the move (`SLCase.Valid.fringes_match`), under any extension of the
program and the naming after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D] {st : OState D}
  {c y : D}

/-- **The darts that survive the shaded doubled leaf are kept by the code.** -/
theorem SLCase.Valid.keep {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) (hde : DenotesE Kt K r nm e st) (z : k.Dart) :
    ubKeep r.graph (e y) (e ((k.move₁.cut k.S₀.C).flag z)) = true := by
  obtain ⟨-, ⟨hL, hR, hS, hC, -⟩, -⟩ := hde
  cases h with
  | lx pl he fresh move₁ dat => ?_
  | lxo pl he fresh move₁ dat w L hWo => ?_
  | ly pl he fresh move₁ dat => ?_
  | lyo pl he fresh move₁ dat w L hWo => ?_
  | lyd pl he fresh move₁ dat => ?_
  all_goals
    obtain ⟨-, -, -, -, -, -, h6⟩ := ubCode_leaf_cut' (C := ((st.liftAt c).blNorm y _).C) e hL hR hS hC move₁
      (n := (e y).val) (by rw [he])
    exact (h6 _).1 ⟨z, rfl⟩

/-- **The state after the shaded doubled leaf keeps the fringe of every surviving dart**, when the state before is
clean. -/
theorem SLCase.Valid.final_fringes {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) (hde : DenotesE Kt K r nm e st) (hrun : RunInv K r)
    (hu : UInv Kt letters decs PM st) (hc : st.Clean) (z : k.Dart) :
    (k.final Kt).fringes z = st.fringes ((k.move₁.cut k.S₀.C).flag z) := by
  have hfr : (k.next Kt).strip.fringes z = st.fringes ((k.move₁.cut k.S₀.C).flag z) := by cases h <;> rfl
  have hany : (st.fringes ((k.move₁.cut k.S₀.C).flag z)).any fringeHasGhost = false := by
    by_cases hb : (k.move₁.cut k.S₀.C).flag z ∈ st.blacks.flatten
    · exact hc.1.2 _ hb
    · have hw : st.C.faceColour ((k.move₁.cut k.S₀.C).flag z) = false := by
        cases hcol : st.C.faceColour ((k.move₁.cut k.S₀.C).flag z)
        · rfl
        · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
      rw [fringes_nil_of_white hde hrun hw]
      rfl
  show ((k.next Kt).strip.clean₃ Kt).fringes z = _
  rw [clean₃_fringes Kt _ z (by rw [hfr]; exact hasGhost_of_fringe hany), hfr]
  split_ifs
  · exact filter_notGhostF_of hany
  · rfl

/-- **The fringes of the state after the shaded doubled leaf match the stretches of the record after the move**,
under any extension of the program and the naming after the move, at the enumeration of the darts by the ranks of
their old numbers. -/
theorem SLCase.Valid.fringes_match {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) (hde : DenotesE Kt K r nm e st) (hrun : RunInv K r)
    (hu : UInv Kt letters decs PM st) (hc : st.Clean) (ha : Applies r .shadedLeaf (e y).val)
    (zpx zpy zLx zLy : List ℕ) (more : WordProgram)
    (e' : k.Dart ≃ Fin (ubCode r.graph (e y)).count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z))) (z : k.Dart) :
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.program ++ more) (slNaming r (e y) nm zpx zpy zLx zLy)))
      ((k.final Kt).fringes z)
      ((((r.stretches.filter fun s => ubKeep r.graph (e y) s.1).map
        fun s => (rankBelow (ubKeep r.graph (e y)) s.1, s.2)).lookup (e' z).val).getD []) := by
  set w := (k.move₁.cut k.S₀.C).flag z with hw
  have hkeep := SLCase.Valid.keep h hde z
  rw [SLCase.Valid.final_fringes h hde hrun hu hc z, he', lookup_filter_rank _ hkeep]
  obtain ⟨y', y₁, hy, hy'd, two, -, -, he₁, -, hcase⟩ := sl_bigon_of_applies hde hu ha
  have hd' := hde
  obtain ⟨-, ⟨hL, hR, -, hC, -, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have hinj : ∀ a b : D, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hyy : y' = y := hinj _ _ hy'd
  subst hyy
  have hJ : (r.sbParts (e y')).J = (r.stretches.lookup (e (facePerm st.S y₁)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ (e y'))).getD [] = _
    rw [hF, he₁]; rfl
  have hI' : (r.sbParts (e y')).I = (r.stretches.lookup (e y₁).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ (e y'))).getD [] = _
    rw [he₁]
  have hJI : stretchLegs r.program nm ((r.sbParts (e y')).J ++ (r.sbParts (e y')).I) =
      st.deco.fringeLegs (facePerm st.S y₁) ++ st.deco.fringeLegs y₁ := by
    rw [stretchLegs_append, hJ, hI', stretchLegs_lookup hde, stretchLegs_lookup hde]
  have hk := (ubKeep_iff r.graph (e y') _).mp hkeep
  rw [← hw] at hk
  have hfy : facePerm st.S y' = st.S.right (st.S.left y') := hy.2.2.1
  have hff : facePerm st.S (facePerm st.S y') = y' := by
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y'))) = y'
    rw [st.C.pairInvolutive]; exact hy.1.second_to_first
  have hz₁ : w ≠ y₁ ∧ w ≠ facePerm st.S y₁ := by
    have hFy : r.graph.F (e y') = (e (facePerm st.S y')).val := (hF y').symm
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨fun h => hk.1 (by rw [h]), fun h => hk.2.1 (by rw [h, hFy])⟩
    · exact ⟨fun h => hk.2.1 (by rw [h, hFy]), fun h => hk.1 (by rw [h, hff])⟩
  have key : ∀ g ∈ (r.stretches.lookup (e w).val).getD [],
      g.2.toCTree (r.program ++ more) (slNaming r (e y') nm zpx zpy zLx zLy) = g.2.toCTree r.program nm := by
    intro g hg
    cases hl : r.stretches.lookup (e w).val with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      have hgt : g.2 ∈ r.trees := by
        unfold Record.trees
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup' hl, List.mem_map_of_mem hg⟩)
      refine sl_toCTree_keep (hI := hrun) (d := (e y').val) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx)
        (zLy := zLy) more hgt fun n hn hnJI => ?_
      have hzl : n ∈ st.deco.fringeLegs w := by
        rw [← stretchLegs_lookup hde w, hl, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
      have hzb : w ∈ st.blacks.flatten := by
        refine (mem_blacks_iff_m2d hu w).mpr ?_
        rw [hC]
        exact hrun.stretchesShaded _ (mem_of_lookup' hl)
      rw [hJI] at hnJI
      rcases List.mem_append.mp hnJI with h₁ | h₁
      · by_cases hb : facePerm st.S y₁ ∈ st.blacks.flatten
        · exact fringeLegs_disjoint hu hzb hb hz₁.2 hzl h₁
        · have hw' : st.C.faceColour (facePerm st.S y₁) = false := by
            cases hcol : st.C.faceColour (facePerm st.S y₁)
            · rfl
            · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
          rw [deco_fringeLegs_m2d, show st.fringes (facePerm st.S y₁) = [] from fringes_nil_of_white hde hrun hw']
            at h₁
          simp at h₁
      · by_cases hb : y₁ ∈ st.blacks.flatten
        · exact fringeLegs_disjoint hu hzb hb hz₁.1 hzl h₁
        · have hw' : st.C.faceColour y₁ = false := by
            cases hcol : st.C.faceColour y₁
            · rfl
            · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
          rw [deco_fringeLegs_m2d, show st.fringes y₁ = [] from fringes_nil_of_white hde hrun hw'] at h₁
          simp at h₁
  exact forall₂_matches_congr (hFr w) key

end SymPlGH.Paper.Section14Record
