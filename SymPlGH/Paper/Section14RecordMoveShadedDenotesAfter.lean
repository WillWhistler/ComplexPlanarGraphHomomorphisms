module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases
public import SymPlGH.Paper.Section14RecordMoveShadedDarts
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesKeep

/-!
# The record after the shaded bigon describes the state after it: darts and fringes (Lemma 14.9(a), Lemma 14.23)

The trees of the record after the shaded bigon read the same trees of the diagram on its longer program with the
forms (`Record.sbF_toCTree`). The darts of the state after the black bigon (`SBCase.final`) are enumerated by the
dart code of the record after the move (`SbAt.after_darts`), and its fringes match the stretches of that record under
its program with the forms and the naming of the move (`SbAt.after_fringes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **A tree after the shaded bigon reads the same tree of the diagram on the program with the forms.** -/
theorem sbF_toCTree (hI : RunInv K r) {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (g : Naming) {t : RTree} (ht : t ∈ (r.sb d).trees) :
    t.toCTree (r.sbF d ops).program g = t.toCTree (r.sb d).program g := by
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  rw [hm]
  exact RTree.toCTree_append _ more (Record.sb_backward hI d) g g t (sb_trees_fine hI d t ht).1
    fun _ _ _ _ => rfl

end Record

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- The bigon has two distinct darts. -/
theorem F_ne (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) : r.graph.F d ≠ d := by
  intro hF
  apply h.faceShape.ne
  have e₁ : r.graph.sbE₁ d = d := by
    unfold DartCode.sbE₁; split
    · exact hF
    · rfl
  have e₂ : r.graph.sbE₂ d = d := by
    show r.graph.F (r.graph.sbE₁ d) = d
    rw [e₁, hF]
  show Section14Record.faceOf r (r.graph.R (r.graph.sbE₁ d)) = Section14Record.faceOf r (r.graph.R (r.graph.sbE₂ d))
  rw [e₁, e₂]

/-- **The darts of the state after the shaded bigon are enumerated by the dart code of the record after the move.** -/
theorem after_darts (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    ∃ e' : k.Dart ≃ Fin (r.sbF d ops).graph.count,
      (∀ y, (e' y).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag y))) ∧
      (∀ y, (e' ((k.final Kt).S.left y)).val = (r.sbF d ops).graph.left.getD (e' y) 0) ∧
      (∀ y, (e' ((k.final Kt).S.right y)).val = (r.sbF d ops).graph.right.getD (e' y) 0) ∧
      (∀ y, (k.final Kt).C.shore y = (r.sbF d ops).graph.shore.getD (e' y) false) ∧
      (∀ y, (k.final Kt).C.faceColour y = (r.sbF d ops).graph.shaded.getD (e' y) false) ∧
      (∀ y, (k.final Kt).black y = true →
        (k.final Kt).cname y = (r.sbF d ops).graph.cornerNames.getD (e' y) 0) :=
  SBCase.Valid.darts hv h.den h.dart h.faceShape.FF

/-- **The fringes of the state after the shaded bigon match the stretches of the record after the move**, under its
program with the forms and the naming of the move. -/
theorem after_fringes (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (e' : k.Dart ≃ Fin (r.sbF d ops).graph.count)
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag y))) (y : k.Dart) :
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.sbF d ops).program
        (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)))
      ((k.final Kt).fringes y) (((r.sbF d ops).stretches.lookup (e' y).val).getD []) := by
  have hm := SBCase.Valid.fringes_match hv h.den h.run h.uinv h.clean h.dart h.faceShape.FF h.F_ne e' he' y
  refine forall₂_matches_congr hm fun g hg => Record.sbF_toCTree h.run ops _ ?_
  cases hl : (r.sb d).stretches.lookup (e' y).val with
  | none => rw [show (r.sbF d ops).stretches = (r.sb d).stretches from rfl, hl] at hg; simp at hg
  | some l =>
    rw [show (r.sbF d ops).stretches = (r.sb d).stretches from rfl, hl] at hg
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup' hl, List.mem_map_of_mem hg⟩)

end SbAt

end SymPlGH.Paper.Section14Record
