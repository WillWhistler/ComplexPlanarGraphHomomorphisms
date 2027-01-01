module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverOther
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverMerged
public import SymPlGH.Paper.Section14RecordPlusRunsCoveredShrink
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubCount
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDart

/-!
# The faces after the shaded doubled leaf, assembled (proof of Lemma 14.23)

In the final digon the record after the shaded doubled leaf has one face with the empty reading. Away from it, the
faces other than `W` are covered after the fold of the normal forms, and the merged face is covered when its content
ends on identities; what is left is the merged face in the bare case, where the removed crossings of the hub, its white
corner and the block of the closed tree of the leaf are all empty (`shadedLeafOpAt_faceCover_of`). At a record of the
run the hypotheses of the fold come from the state (`slCoverPlus_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The bare case of the merged face**: away from the final digon, with the removed crossings of the hub, its
white corner and the block of the closed tree of the leaf all empty. -/
def SLBare (r : Record) (d : ℕ) : Prop := r.slStubsH d = [] ∧ r.slSegR d = [] ∧ r.slV d = []

section Op

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The record after the shaded doubled leaf keeps the cover of the faces**, from the record with the program of
the normal forms, the runs of the faces other than `W` before the normal forms, and the merged face in the bare
case. -/
theorem shadedLeafOpAt_faceCover_of {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d)) (hGG : Record.GrowInv K (r.slGrow d))
    (hI' : RunInv K r') (hon' : ∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p))
    (hP' : PlusInv Cat K r')
    (hpc : r.graph.slFinal d = false → PiecesOK (treesState (r.slPreTrees d) (r.sbS₀ d)).cits (r.slPreFaces d))
    (hfree : r.graph.slFinal d = false → ∀ g ∈ r.slPreFaces d, ∀ its ∈ g.2.1, ∀ it ∈ its,
      it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst)
    (hbare : r.graph.slFinal d = false → SLBare r d → faceOf r (r.graph.L d) < r.faces.length →
      FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d))) :
    FaceCover Cat K r' := by
  have hS' : StageInv K letters r' := hI'.stageInv hon'
  cases hf : r.graph.slFinal d
  · obtain ⟨N, -, -, -, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
    obtain ⟨⟨mws, hmws, -⟩, -⟩ := shadedLeafOp_grows ops test scale h
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    have hcov : r.Covered Cat K :=
      Record.covered_shrink (r' := r.slGrow d) hCat hK hI.backward hI.exprsBelow ⟨m₀, hm₀⟩ rfl hPG.covered
    have hgrow : Record.ProgGrow (r.slGrow d) ({ r with program := r'.program } : Record) :=
      ⟨⟨mws, hmws⟩, rfl, rfl, rfl, rfl, rfl⟩
    have hFC : FaceCover Cat K ({ r with program := r'.program } : Record) :=
      faceCover_extend hCat hNew hK hGG hgrow hPG hFCG
    intro f hf'
    by_cases hfW : f = faceOf r (r.graph.L d)
    · subst hfW
      have hlt : faceOf r (r.graph.L d) < r.faces.length := by
        rw [hfa, List.length_mapIdx] at hf'; exact hf'
      by_cases hb : SLBare r d
      · exact hbare hf hb hlt
      · refine shadedLeafOpAt_mergedCover ops test scale h hf hS' (hWL _) (hOW _) hP'.covered ?_ hlt
        unfold SLBare at hb
        by_cases h₁ : r.slStubsH d = []
        · by_cases h₂ : r.slSegR d = []
          · exact .inr (.inr fun h₃ => hb ⟨h₁, h₂, h₃⟩)
          · exact .inr (.inl h₂)
        · exact .inl h₁
    · exact shadedLeafOpAt_otherCover ops test scale h hf hI hS hcnt hCat hNew hK hF hcov hFC (hpc hf) (hfree hf)
        hI' f hf' hfW
  · exact shadedLeafOpAt_faceCover_final ops test scale h hf hS' (hWL _) (hOW _) hP'.covered

end Op

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The cover of the faces goes over to the record after the shaded doubled leaf** (Lemma 14.23), for a move of
the run, from the growth invariants of the record with the program of the normal forms, the runs and the unread
removals of the faces other than `W` before the normal forms, and the merged face in the bare case. -/
theorem slCoverPlus_of_parts (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hG : ∀ (r : Record) (d : ℕ), RunInv K r → (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
      Record.GrowInv K (r.slGrow d))
    (hpc : ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      r.graph.slFinal d = false → PiecesOK (treesState (r.slPreTrees d) (r.sbS₀ d)).cits (r.slPreFaces d))
    (hfree : ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      r.graph.slFinal d = false → ∀ g ∈ r.slPreFaces d, ∀ its ∈ g.2.1, ∀ it ∈ its,
        it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst)
    (hbare : ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
      Holds D K Kt letters decs PM x r' → PlusInv Cat K r' → r.graph.slFinal d = false → SLBare r d →
      faceOf r (r.graph.L d) < r.faces.length → FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d))) :
    SLCoverPlus D Cat K Kt letters decs PM ops test scale := by
  intro x r d hH hA hPG hFCG r' hop hP'
  have hM' := hM x r d hH hA
  rw [hop] at hM'
  have hH' := hM'.1
  have hI := hH.1
  have hI' := hH'.1
  have hH₁ := hH'
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', -, -, -, hon', -, -⟩ := hH₁
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', -, -, -⟩ := sl_applies_slDart hde hu hA
  have hop' : shadedLeafOpAt ops test scale r (r.graph.slDart d) = some r' := hop
  exact shadedLeafOpAt_faceCover_of ops test scale hop' hI (slShape_of_denotes hde hu hI ha')
    (sl_hub_counts hde hu ha') hCat hNew hK hF hWL hOW hPG hFCG (hG r _ hI hon) hI' hon' hP'
    (hpc x r _ hH ha') (hfree x r _ hH ha') (hbare x r r' _ hH ha' hPG hFCG hop' hH' hP')

end Run

end SymPlGH.Paper.Section14Record
