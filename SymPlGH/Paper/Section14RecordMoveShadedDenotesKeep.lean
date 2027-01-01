module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape
public import SymPlGH.Paper.Section14RecordMoveShadedDarts
public import SymPlGH.Paper.Section14RecordMoveShadedTreesNames
public import SymPlGH.Paper.Section14RecordMoveShadedTreesParts
public import SymPlGH.Paper.Section14RecordMoveShadedTreesYg
public import SymPlGH.Paper.Section14RecordMoveM2DenotesNext

/-!
# The trees that the shaded bigon keeps, and the fringes after the move (Lemma 14.9(a), proof of Lemma 14.23)

The legs of the fringes on distinct black darts are distinct, and distinct from the legs of the root trees
(`fringeLegs_disjoint`, `vert_fringe_disjoint`); the legs of a stretch of a record are those of the fringe on its dart
(`stretchLegs_lookup`). So the renaming `sbσ` of the move fixes the legs of every tree other than the hanging trees of
the bigon, and such a tree stands for the same tree of the diagram after the move (`sb_toCTree_keep`).

The state after the shaded bigon keeps the fringe of every surviving dart (`SBCase.Valid.final_fringes`), and the
record after the move keeps the stretch of every surviving dart, renumbered (`Record.sb_stretch_lookup`); so the
fringes of the state after the move match the stretches of the record after the move (`SBCase.Valid.fringes_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Distinct legs in the state -/

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} (hu : UInv Kt letters decs PM st)
include hu

theorem objLegs_nodup_sb : st.objLegs.Nodup := hu.legs_obj.nodup_iff.mpr hu.legs_nodup

/-- **The fringes on distinct black darts have distinct legs.** -/
theorem fringeLegs_disjoint {z w : D} (hz : z ∈ st.blacks.flatten) (hw : w ∈ st.blacks.flatten) (hne : z ≠ w)
    {x : ℕ} (hx : x ∈ st.deco.fringeLegs z) : x ∉ st.deco.fringeLegs w := by
  intro hx'
  have hnd := objLegs_nodup_sb hu
  unfold OState.objLegs at hnd
  have h₂ := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  exact keys_disjoint_m2d h₂ hz hw hne hx hx'

/-- **The legs of a root tree are not legs of a fringe on a black dart.** -/
theorem vert_fringe_disjoint {v : VRec D} (hv : v ∈ st.verts) {w : D} (hw : w ∈ st.blacks.flatten) {x : ℕ}
    (hx : x ∈ v.tree.legs) : x ∉ st.deco.fringeLegs w := by
  intro hx'
  have hnd := objLegs_nodup_sb hu
  unfold OState.objLegs at hnd
  have h₁ := (List.nodup_append.mp hnd).1
  exact (List.nodup_append.mp h₁).2.2 x (List.mem_flatMap.mpr ⟨v, hv, hx⟩) x
    (List.mem_flatMap.mpr ⟨w, hw, hx'⟩) rfl

end Legs

/-! ## Stretches and fringes -/

section Stretch

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

theorem stretchLegs_forall₂ {ws : WordProgram} {nm : Naming} :
    ∀ {F : List (Bool × CTree)} {G : List (Bool × RTree)}, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) =>
      f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) F G →
      stretchLegs ws nm G = F.flatMap fun f => f.2.legs
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    rw [stretchLegs_cons, List.flatMap_cons, stretchLegs_forall₂ hs, h.2.1.legs]

/-- **The legs of the stretch on the edge of a dart are the legs of its fringe.** -/
theorem stretchLegs_lookup {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {st : OState D}
    (hd : DenotesE Kt K r nm e st) (z : D) :
    stretchLegs r.program nm ((r.stretches.lookup (e z).val).getD []) = st.deco.fringeLegs z := by
  obtain ⟨-, ⟨-, -, -, -, -, -, hFr, -⟩, -⟩ := hd
  exact stretchLegs_forall₂ (hFr z)

/-- **A dart off the black faces has no fringe** in a state that a record describes. -/
theorem fringes_nil_of_white {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {st : OState D}
    (hd : DenotesE Kt K r nm e st) (hrun : RunInv K r) {z : D} (hz : st.C.faceColour z = false) :
    st.fringes z = [] := by
  obtain ⟨-, ⟨-, -, -, hC, -, -, hFr, -⟩, -⟩ := hd
  have hl : r.stretches.lookup (e z).val = none := by
    cases hl : r.stretches.lookup (e z).val with
    | none => rfl
    | some l =>
      exfalso
      have := hrun.stretchesShaded _ (mem_of_lookup' hl)
      rw [← hC, hz] at this
      exact Bool.false_ne_true this
  have := hFr z
  rw [hl, Option.getD_none] at this
  exact List.forall₂_nil_right_iff.mp this

end Stretch

/-! ## The trees that the move keeps -/

section Keep

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ)

theorem stretchLegs_filter_sub (ws : WordProgram) (p : Bool × RTree → Bool) (fs : List (Bool × RTree)) {n : ℕ}
    (h : n ∈ stretchLegs ws nm (fs.filter p)) : n ∈ stretchLegs ws nm fs := by
  unfold stretchLegs at h ⊢
  obtain ⟨f, hf, hn⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨f, List.mem_of_mem_filter hf, hn⟩

/-- **The renaming of the move fixes every leg off the hanging trees of the bigon.** -/
theorem sbσ_fix {n : ℕ} (hn : n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    sbσ r d nm zpy zLx n = n := by
  show sbRename r.program nm (r.sbParts d).J (r.sbParts d).I zpy zLx n = n
  unfold sbRename
  rw [_root_.if_neg (fun h => hn (stretchLegs_filter_sub nm _ _ _ h))]
  refine renameTo_not_mem_sb fun h => hn ?_
  rw [stretchLegs_append]
  exact List.mem_append_right _ h

include hI in
/-- The naming after the move below the fresh key is the naming before the normal forms. -/
theorem sb_naming_low_keep {κ : ℕ} (hκ : κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) :
    sbNaming r d nm zpx zpy zLx zLy κ = sbNaming₀ r d nm zpx zpy zLx zLy κ := by
  have hx := Record.sb_norm_x hI d shadedKit₀ false
  have hy := Record.sb_norm_y hI d shadedKit₀ false
  unfold sbNaming
  rw [SBParts.steps, normNaming_append, hy.naming _ κ (.inl (by have := hx.keys; omega)),
    hx.naming _ κ (.inl hκ)]

include hI in
/-- **A tree that the move does not touch stands for the same tree of the diagram after the move**: the program grows
and the naming changes only at fresh keys and at the legs of the hanging trees of the bigon. -/
theorem sb_toCTree_keep {t : RTree} (ht : t ∈ r.trees)
    (hfix : ∀ n ∈ (t.toCTree r.program nm).legs, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    t.toCTree (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) = t.toCTree r.program nm := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  rw [hmore]
  have hk := Record.keys_lt_sbKeyBound r t ht
  rw [RTree.toCTree_append r.program more hI.backward (renameNaming (sbσ r d nm zpy zLx) nm)
    (sbNaming r d nm zpx zpy zLx zLy) t (hI.treesBelow t ht) fun κ hκ s i => by
      rw [sb_naming_low_keep hI d nm zpx zpy zLx zLy (by have := hk κ hκ; omega),
        sbNaming₀_lt_b r d nm zpx zpy zLx zLy (hk κ hκ)]]
  rw [RTree.toCTree_rename]
  exact CTree.mapLegs_of_fix _ _ fun n hn => sbσ_fix d nm zpy zLx (hfix n hn)

end Keep

/-! ## The stretches after the move -/

theorem lookup_filter_rank {β : Type} (keep : ℕ → Bool) {i : ℕ} (hi : keep i = true) :
    ∀ l : List (ℕ × β), ((l.filter fun s => keep s.1).map fun s => (rankBelow keep s.1, s.2)).lookup
      (rankBelow keep i) = l.lookup i
  | [] => rfl
  | (k, c) :: l => by
    have ih := lookup_filter_rank keep hi l
    by_cases hk : keep k = true
    · rw [List.filter_cons_of_pos (by simpa using hk), List.map_cons]
      by_cases hik : i = k
      · subst hik
        simp [List.lookup]
      · have h₁ : (rankBelow keep i == rankBelow keep k) = false := by
          simpa using fun e => hik (rankBelow_injective keep hi hk e)
        have h₂ : (i == k) = false := by simpa using hik
        simp only [List.lookup, h₁, h₂]
        exact ih
    · rw [List.filter_cons_of_neg (by simpa using hk)]
      have hik : i ≠ k := fun e => hk (e ▸ hi)
      have h₂ : (i == k) = false := by simpa using hik
      simp only [List.lookup, h₂]
      exact ih

/-- **The record after the move keeps the stretch of a surviving dart**, renumbered. -/
theorem Record.sb_stretch_lookup (r : Record) (d : ℕ) {i : ℕ} (hi : ubKeep r.graph d i = true) :
    (r.sb d).stretches.lookup (rankBelow (ubKeep r.graph d) i) = r.stretches.lookup i := by
  rw [Record.sb_stretches]
  exact lookup_filter_rank _ hi r.stretches

/-! ## The fringes after the move -/

section Final

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D] {st : OState D}
  {c e₀ : D}

theorem forall₂_matches_congr {ws ws' : WordProgram} {nm nm' : Naming} :
    ∀ {F : List (Bool × CTree)} {G : List (Bool × RTree)}, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) =>
      f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) F G →
      (∀ g ∈ G, g.2.toCTree ws' nm' = g.2.toCTree ws nm) →
      List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) =>
        f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree ws' nm')) F G
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, key =>
    .cons ⟨h.1, by rw [key _ List.mem_cons_self]; exact h.2⟩
      (forall₂_matches_congr hs fun g hg => key g (List.mem_cons_of_mem _ hg))

/-- **The darts that survive the shaded bigon are kept by the code.** -/
theorem SBCase.Valid.keep {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {d : ℕ} {k : SBCase D}
    (h : SBCase.Valid Kt st c e₀ k) (hde : DenotesE Kt K r nm e st) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hFF : r.graph.F (r.graph.F d) = d) (y : k.Dart) :
    ubKeep r.graph d (e ((k.move₁.cut k.S₀.C).flag y)) = true := by
  obtain ⟨-, ⟨hL, hR, -, -, -, -⟩, -⟩ := hde
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  cases h with
  | inner pl move₁ _ _ _ _ he => ?_
  | out₁ pl move₁ _ _ _ _ _ _ _ _ he => ?_
  | out₂ pl move₁ _ _ _ _ _ _ _ _ he => ?_
  all_goals
    subst he
    have hd : (e pl.e₁).val = d ∨ (e (facePerm st.S pl.e₁)).val = d := by
      rw [hF, he₀]
      unfold DartCode.sbE₁
      split
      · exact Or.inr hFF
      · exact Or.inl rfl
    exact (ubKeep_flag move₁ r.graph e hL hR hd _).1 ⟨y, rfl⟩

/-- **The state after the shaded bigon keeps the fringe of every surviving dart**, when the state before is clean. -/
theorem SBCase.Valid.final_fringes {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {k : SBCase D}
    (h : SBCase.Valid Kt st c e₀ k) (hde : DenotesE Kt K r nm e st) (hrun : RunInv K r)
    (hu : UInv Kt letters decs PM st) (hc : st.Clean) (y : k.Dart) :
    (k.final Kt).fringes y = st.fringes ((k.move₁.cut k.S₀.C).flag y) := by
  have hfr : (k.next Kt).strip.fringes y = st.fringes ((k.move₁.cut k.S₀.C).flag y) := by cases h <;> rfl
  have hany : (st.fringes ((k.move₁.cut k.S₀.C).flag y)).any fringeHasGhost = false := by
    by_cases hb : (k.move₁.cut k.S₀.C).flag y ∈ st.blacks.flatten
    · exact hc.1.2 _ hb
    · have hw : st.C.faceColour ((k.move₁.cut k.S₀.C).flag y) = false := by
        cases hcol : st.C.faceColour ((k.move₁.cut k.S₀.C).flag y)
        · rfl
        · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
      rw [fringes_nil_of_white hde hrun hw]
      rfl
  show ((k.next Kt).strip.clean₃ Kt).fringes y = _
  rw [clean₃_fringes Kt _ y (by rw [hfr]; exact hasGhost_of_fringe hany), hfr]
  split_ifs
  · exact filter_notGhostF_of hany
  · rfl

/-- **The fringes of the state after the shaded bigon match the stretches of the record after the move**, under its
program and naming, at the enumeration of the darts by the ranks of their old numbers. -/
theorem SBCase.Valid.fringes_match {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {d : ℕ} {k : SBCase D}
    (h : SBCase.Valid Kt st c e₀ k) (hde : DenotesE Kt K r nm e st) (hrun : RunInv K r)
    (hu : UInv Kt letters decs PM st) (hc : st.Clean) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hFF : r.graph.F (r.graph.F d) = d) (hFne : r.graph.F d ≠ d)
    (e' : k.Dart ≃ Fin (ubCode r.graph d).count)
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag y))) (y : k.Dart) :
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)))
      ((k.final Kt).fringes y) (((r.sb d).stretches.lookup (e' y).val).getD []) := by
  set z := (k.move₁.cut k.S₀.C).flag y with hz
  have hkeep := SBCase.Valid.keep h hde he₀ hFF y
  rw [SBCase.Valid.final_fringes h hde hrun hu hc y, he', Record.sb_stretch_lookup r d hkeep]
  have hd' := hde
  obtain ⟨-, ⟨hL, hR, -, hC, -, -, hFr, -⟩, -⟩ := hd'
  -- the darts of the bigon edges at `e₁`, `e₂`
  have hF : ∀ w, (e (facePerm st.S w)).val = r.graph.F (e w) := sb_enum_face hL hR
  have hinj : ∀ a b : D, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hJ : (r.sbParts d).J = (r.stretches.lookup (e (facePerm st.S e₀)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
    rw [hF, he₀]; rfl
  have hI' : (r.sbParts d).I = (r.stretches.lookup (e e₀).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
    rw [he₀]
  have hJI : stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) =
      st.deco.fringeLegs (facePerm st.S e₀) ++ st.deco.fringeLegs e₀ := by
    rw [stretchLegs_append, hJ, hI', stretchLegs_lookup hde, stretchLegs_lookup hde]
  -- `z` is neither `e₀` nor `φ e₀`
  have hE : ((e e₀).val = d ∧ (e (facePerm st.S e₀)).val = r.graph.F d) ∨
      ((e e₀).val = r.graph.F d ∧ (e (facePerm st.S e₀)).val = d) := by
    unfold DartCode.sbE₁ at he₀
    split at he₀
    · exact .inr ⟨he₀, by rw [hF, he₀, hFF]⟩
    · exact .inl ⟨he₀, by rw [hF, he₀]⟩
  have hk := (ubKeep_iff r.graph d _).mp hkeep
  rw [← hz] at hk
  have hz₁ : z ≠ e₀ ∧ z ≠ facePerm st.S e₀ := by
    constructor
    · intro hze
      have := congrArg (fun w => (e w).val) hze
      -- the numbers of the darts agree
      rcases hE with ⟨a, -⟩ | ⟨a, -⟩
      · exact hk.1 (this.trans a)
      · exact hk.2.1 (this.trans a)
    · intro hze
      have := congrArg (fun w => (e w).val) hze
      -- the numbers of the darts agree
      rcases hE with ⟨-, a⟩ | ⟨-, a⟩
      · exact hk.2.1 (this.trans a)
      · exact hk.1 (this.trans a)
  -- transfer each matching pair
  have key : ∀ g ∈ (r.stretches.lookup (e z).val).getD [],
      g.2.toCTree (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) =
        g.2.toCTree r.program nm := by
    intro g hg
    cases hl : r.stretches.lookup (e z).val with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      have hgt : g.2 ∈ r.trees := by
        unfold Record.trees
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup' hl, List.mem_map_of_mem hg⟩)
      refine sb_toCTree_keep hrun d nm _ _ _ _ hgt fun n hn hnJI => ?_
      have hzl : n ∈ st.deco.fringeLegs z := by
        rw [← stretchLegs_lookup hde z, hl, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
      have hzb : z ∈ st.blacks.flatten := by
        refine (mem_blacks_iff_m2d hu z).mpr ?_
        rw [hC]
        exact hrun.stretchesShaded _ (mem_of_lookup' hl)
      rw [hJI] at hnJI
      rcases List.mem_append.mp hnJI with h₁ | h₁
      · by_cases hb : facePerm st.S e₀ ∈ st.blacks.flatten
        · exact fringeLegs_disjoint hu hzb hb hz₁.2 hzl h₁
        · have hw : st.C.faceColour (facePerm st.S e₀) = false := by
            cases hcol : st.C.faceColour (facePerm st.S e₀)
            · rfl
            · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
          rw [deco_fringeLegs_m2d, show st.fringes (facePerm st.S e₀) = [] from fringes_nil_of_white hde hrun hw]
            at h₁
          simp at h₁
      · by_cases hb : e₀ ∈ st.blacks.flatten
        · exact fringeLegs_disjoint hu hzb hb hz₁.1 hzl h₁
        · have hw : st.C.faceColour e₀ = false := by
            cases hcol : st.C.faceColour e₀
            · rfl
            · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
          rw [deco_fringeLegs_m2d, show st.fringes e₀ = [] from fringes_nil_of_white hde hrun hw] at h₁
          simp at h₁
  exact forall₂_matches_congr (hFr z) key

end Final

end SymPlGH.Paper.Section14Record
