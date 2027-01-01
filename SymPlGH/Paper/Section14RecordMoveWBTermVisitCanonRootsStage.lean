module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRoots
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUSimilar

/-!
# The cleaned states across the host visit of the deleted `Q`, empty roots skipped (proof of Theorem 14.10)

At a cleared white bigon `[d, φ d]`, the host visit of the deleted `Q` (`OState.visitNext`) relates the canonical
cleaned state before it to the canonical cleaned state after it (`OState.canon₃`: the ghosts removed, the ghost roots
wrapped, every ghost removed at once) as a host visit read by names, with the plan of the visit cleaned and skipping
the empty roots (`OState.visitNext_canon₃Facts`); and so to the cleaning after it, `OState.clean₃`, up to similarity
(`OState.visitNext_clean₃Facts`). The roots of the cleaned state before the visit are no ghosts other than the empty
COPY vertex, and the visit skipping the empty roots visits some leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Stage

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {s : OState D} {d : D}

/-- **The canonical cleaned states across the host visit of the deleted `Q`, with the empty roots skipped**: the
canonical cleaned state after the visit with its ghost roots wrapped and its ghosts removed again. -/
theorem OState.visitNext_dropRootsFacts (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsy : List D} {psQ : StripStack} {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false) {ds₀ : List D}
    (hp : s.pieces = [.face ds₀])
    (hroot : ∀ v ∈ (s.canon Kt).verts, v.tree.isGhost = true → v.tree = .copy .nil)
    (hne : (s.canon Kt).visitList (s.wbVisitPlan d dsy psQ resty).L (s.wbVisitPlan d dsy psQ resty).fsd
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd ≠ []) :
    VisitFacts Kt.dim (s.canon Kt) (((s.visitNext d dsy psQ resty).canon Kt).wrapRoot.canonU Kt)
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)) := by
  have dat := OState.visitNext_data inv hsup h hy
  have vf := OState.visitNext_canonFacts inv hsup h hy hfr hp
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hu' : UInv Kt letters decs PM ((s.visitNext d dsy psQ resty).canon Kt) := uinv_canon_visitHost inv hsup hp dat
  have hng : ∀ v ∈ (s.canon Kt).verts, v.tree.hasGhost = false := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact CTree.hasGhost_gclean _
  have hT₀ : (s.wbVisitPlan d dsy psQ resty).canon.T₀.gclean = (s.wbVisitPlan d dsy psQ resty).canon.T₀ ∧
      (s.wbVisitPlan d dsy psQ resty).canon.T₀.ghosts = [] ∧ (s.wbVisitPlan d dsy psQ resty).canon.T₀.isGhost = false := by
    obtain ⟨g₁, g₂⟩ := CTree.gclean_of_noGhost (CTree.hasGhost_gclean (s.wbVisitPlan d dsy psQ resty).T₀.stripMarks)
    obtain ⟨R, hR, -⟩ := OState.wbVisitPlan_canon_T₀ inv h hy
    exact ⟨g₁, g₂, by rw [hR]; rfl⟩
  have hbl : ∀ e ∈ ((s.visitNext d dsy psQ resty).canon Kt).blacks.flatten,
      (((s.visitNext d dsy psQ resty).canon Kt).fringes e).any fringeHasGhost = false := by
    intro e he
    unfold OState.visitNext at he ⊢
    rw [canon_visit_fringes hfr e]
    exact replayFringes_noGhost _ _ _ (hfr e ((hostFrom_mem_blacks e).mp he))
  exact vf.dropRoots_facts hu hu' hng hroot hT₀ hbl hne hp

/-- **The canonical cleaned states across the host visit of the deleted `Q`** (proof of Theorem 14.10, `The diagram`):
the canonical cleaned state after the visit, `OState.canon₃` of its strip, is the host visit, read by names, of the
canonical cleaned state before it, with the plan of the visit cleaned and skipping the empty roots. -/
theorem OState.visitNext_canon₃Facts (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsy : List D} {psQ : StripStack} {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false) {ds₀ : List D}
    (hp : s.pieces = [.face ds₀])
    (hroot : ∀ v ∈ (s.canon Kt).verts, v.tree.isGhost = true → v.tree = .copy .nil)
    (hne : (s.canon Kt).visitList (s.wbVisitPlan d dsy psQ resty).L (s.wbVisitPlan d dsy psQ resty).fsd
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd ≠ []) :
    VisitFacts Kt.dim (s.canon Kt) ((s.visitNext d dsy psQ resty).strip.canon₃ Kt)
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)) := by
  have dat := OState.visitNext_data inv hsup h hy
  have hX : UInv Kt letters decs PM (s.visitNext d dsy psQ resty).strip :=
    OState.uinv_strip ((inv.hostFrom _).visitHost dat) hsup hp
  exact (OState.visitNext_dropRootsFacts inv hsup h hy hfr hp hroot hne).of_similar
    (canon₃_similar_canonU_wrap hX hp)

/-- **The cleaning after the host visit of the deleted `Q`** is, up to similarity, the host visit read by names of
the canonical cleaned state before it, with the plan of the visit cleaned and skipping the empty roots. -/
theorem OState.visitNext_clean₃Facts (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsy : List D} {psQ : StripStack} {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false) {ds₀ : List D}
    (hp : s.pieces = [.face ds₀])
    (hroot : ∀ v ∈ (s.canon Kt).verts, v.tree.isGhost = true → v.tree = .copy .nil)
    (hne : (s.canon Kt).visitList (s.wbVisitPlan d dsy psQ resty).L (s.wbVisitPlan d dsy psQ resty).fsd
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd ≠ []) :
    VisitFacts Kt.dim (s.canon Kt) ((s.visitNext d dsy psQ resty).strip.clean₃ Kt)
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)) := by
  have dat := OState.visitNext_data inv hsup h hy
  have hX : UInv Kt letters decs PM (s.visitNext d dsy psQ resty).strip :=
    OState.uinv_strip ((inv.hostFrom _).visitHost dat) hsup hp
  exact (OState.visitNext_dropRootsFacts inv hsup h hy hfr hp hroot hne).of_similar
    (clean₃_similar_canonU_wrap hX hp)

end Stage

end SymPlGH.Decision.Even.Open
