module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanon
public import SymPlGH.Decision.Even.Open.StateWBVisit
public import SymPlGH.Decision.Even.Open.StateWBStep

/-!
# The canonical cleaned states across the host visit of the deleted `Q` (proof of Theorem 14.10, `The diagram`)

At a cleared white bigon `[d, φ d]`, the host visit of the deleted `Q` (`OState.visitNext`) relates the canonical
cleaned states before and after it as a host visit read by names, with the plan `OState.wbVisitPlan` cleaned
(`OState.visitNext_canonFacts`), when the fringes of the black faces hold no ghost. The tree of `φ d` in the cleaned
plan is one COPY vertex over the leaf of the deleted corner and the other children, which do not hold that leaf
(`OState.wbVisitPlan_canon_T₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Stage

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {s : OState D} {d : D}

/-- The leaf of the deleted corner at `φ d` is not a leaf of the other children of its tree. -/
theorem OState.wbKb_not_rest (inv : StateInv Kt letters decs PM s) {dsy : List D} {psQ : StripStack}
    {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts) :
    s.cname (s.S.left⁻¹ (s.S.right d)) ∉ (CForest.ofList resty).leaves := by
  have hpp := listSplit_spec hy
  have hnd := inv.leaves_nodup
  rw [hpp, List.flatMap_append, List.flatMap_cons] at hnd
  have h' := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  simp only [CTree.leaves, CForest.ofList, CForest.leaves, leaves_stackOn, List.singleton_append] at h'
  exact (List.nodup_cons.mp h').1

/-- **The tree of `φ d` in the cleaned plan of the host visit**: one COPY vertex over the leaf of the deleted corner
and the other children, which do not hold that leaf. -/
theorem OState.wbVisitPlan_canon_T₀ (inv : StateInv Kt letters decs PM s) (h : WBAt s d) {dsy : List D}
    {psQ : StripStack} {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts) :
    ∃ R : CForest, (s.wbVisitPlan d dsy psQ resty).canon.T₀ =
      .copy (.cons (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) R) ∧
        s.cname (s.S.left⁻¹ (s.S.right d)) ∉ R.leaves := by
  set k := s.cname (s.S.left⁻¹ (s.S.right d)) with hkdef
  have hk := inv.cname_mark _ h.black_kb
  have hk₁ : k ≠ markOne := hk.1
  have hk₂ : k ≠ markTwo := hk.2
  have hnot := OState.wbKb_not_rest inv hy
  have hsub : ∀ (cs : CForest) (m : ℕ), ((cs.substAt m (.copy .nil)).leaves).Sublist cs.leaves := by
    intro cs m
    have := leaves_substAt_nil m (.copy cs)
    simp only [CTree.substAt, CTree.leaves] at this
    rw [this]
    exact flatMap_ite_sublist m _
  refine ⟨(((CForest.ofList resty).substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)).gclean, ?_, ?_⟩
  · show (CTree.copy (CForest.ofList (.leaf k :: resty))).stripMarks.gclean = _
    simp only [CTree.stripMarks, CForest.ofList, CTree.substAt, CForest.substAt, hk₁, hk₂,
      CTree.gclean, CForest.gclean, CTree.isGhost, Bool.false_eq_true, ↓reduceIte]
  · rw [CForest.leaves_gclean]
    exact fun hm => hnot ((hsub _ _).trans (hsub _ _) |>.subset hm)

/-- **The data of the host visit of the deleted `Q`.** -/
theorem OState.visitNext_data (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsy : List D} {psQ : StripStack} {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts) :
    VisitData (s.hostFrom (s.S.left (s.S.left⁻¹ (s.S.right d)))) (s.wbVisitPlan d dsy psQ resty) := by
  set kb := s.S.left⁻¹ (s.S.right d) with hkbdef
  have hkb₁ : s.S.left kb = s.S.right d := WBAt.left_left_inv s _
  have hdkb : d ≠ kb := by
    intro e
    have := congrArg s.C.shore e
    rw [h.shoreL, h.shore_kb] at this
    exact absurd this (by decide)
  have hcol₁ : s.C.faceColour (s.S.right d) = true := by rw [s.C.colourAcrossEdge, h.white]; rfl
  obtain ⟨L, hL, hdL⟩ := inv.mem_blacks_of_colour hcol₁
  have hpp := listSplit_spec hy
  have hk' : s.cname kb ∉ (CForest.ofList resty).leaves := OState.wbKb_not_rest inv hy
  have hT : (CTree.copy (CForest.ofList (.leaf (s.cname kb) :: resty))).substAt (s.cname kb)
      (stackOn psQ (.leaf (s.cname kb))) = .copy (CForest.ofList (stackOn psQ (.leaf (s.cname kb)) :: resty)) := by
    simp only [CForest.ofList, CTree.substAt, CForest.substAt, CForest.substAt_of_not_mem _ _ _ hk']
    simp
  have hverts : s.verts = (listSplit s.verts (s.wbRecQ d dsy psQ resty)).1 ++
      ⟨facePerm s.S d, s.S.right d :: kb :: dsy, (CTree.copy (CForest.ofList (.leaf (s.cname kb) :: resty))).substAt
        (s.cname kb) (stackOn psQ (.leaf (s.cname kb)))⟩ :: (listSplit s.verts (s.wbRecQ d dsy psQ resty)).2 := by
    rw [hT]; exact hpp
  have hne' : ∃ e ∈ L, s.fringes e ≠ [] ∨ s.S.right e ≠ kb :=
    ⟨s.S.right d, hdL, .inr (by rw [s.C.pairInvolutive]; exact hdkb)⟩
  exact inv.visitChoice_spec hsup hverts (by simp [hkbdef]) h.black_kb h.shore_kb hL (by rw [hkb₁]; exact hdL) hne'

/-- **The canonical cleaned states across the host visit of the deleted `Q`** are a host visit read by names, with
the plan of the visit cleaned, when the fringes of the black faces hold no ghost. -/
theorem OState.visitNext_canonFacts (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsy : List D} {psQ : StripStack} {resty : List CTree}
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false) {ds₀ : List D}
    (hp : s.pieces = [.face ds₀]) :
    VisitFactsAll Kt.dim (s.canon Kt) ((s.visitNext d dsy psQ resty).canon Kt) (s.wbVisitPlan d dsy psQ resty).canon :=
  (OState.visitNext_data inv hsup h hy).canon_visitFacts inv hfr hp

/-- **The vacuum step of a term keeps the fringes and the black faces.** -/
theorem OState.wbVacStage_fringes_blacks (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (c : OState D) (d : D)
    (dsy : List D) (psx psy : StripStack) (resty : List CTree) (τ : NFTerm) :
    (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.fringes = c.fringes ∧
      (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.blacks = c.blacks := by
  unfold OState.wbVacStage
  split <;> exact ⟨rfl, rfl⟩

/-- **The fringes after the vacuum step hold no ghost** when those of the cleared state hold none. -/
theorem OState.wbVacStage_fringes_ghostFree (Kt : OpenKit) (vac : Letter → ℕ → ℂ) {c : OState D} (d : D)
    (dsy : List D) (psx psy : StripStack) (resty : List CTree) (τ : NFTerm)
    (hc : ∀ e ∈ c.blacks.flatten, (c.fringes e).any fringeHasGhost = false) :
    ∀ e ∈ (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.blacks.flatten,
      ((OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.fringes e).any fringeHasGhost = false := by
  obtain ⟨h₁, h₂⟩ := OState.wbVacStage_fringes_blacks Kt vac c d dsy psx psy resty τ
  rw [h₁, h₂]
  exact hc

end Stage

end SymPlGH.Decision.Even.Open
