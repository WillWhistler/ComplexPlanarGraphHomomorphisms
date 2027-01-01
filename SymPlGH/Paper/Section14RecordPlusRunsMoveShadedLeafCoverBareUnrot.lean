module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBare
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareGraft
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsMerged

/-!
# The merged face in the bare case with `W` unrotated (proof of Lemma 14.23)

In the bare case (no removed crossing of the hub, no white corner of the hub, an empty block) with no item after
`L d` and an empty stretch on the edge of `L d`, the merged content juxtaposes the old content of `W` with the box of
the leaf (`Record.slCl_bare_juxt`); when the merged reading before the normal forms is the reading of `W` re-keyed,
the merged face is covered (`shadedLeafOpAt_bare_unrotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Content

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **In the bare case with `W` unrotated the merged content juxtaposes the old content of `W` with a box.** -/
theorem Record.slCl_bare_juxt (r : Record) (d N : ℕ) (hst : r.slStubsH d = []) (hseg : r.slSegR d = [])
    (hV : r.slV d = []) (hY : r.slY₀ d = []) (hA : r.slA d = []) :
    ∃ b, (r.slCl ops scale d N).1.exprs[(r.slCl ops scale d N).2.1.node]? = some (.juxt (r.slW d).2.2 b) := by
  have h₂ : r.slRf₂ ops d = r.slRf₀ d := by
    unfold Record.slRf₂; rw [hY, hA]; rfl
  have hn : (r.slRf₂ ops d).2.node = (r.slW d).2.2 := by
    rw [h₂]; exact Record.slFormOf_node r _
  unfold Record.slCl
  rw [hst]
  simp only [slStubCloses]
  unfold Record.slRf₄
  rw [hseg]
  simp only [List.map_nil, slRotItems]
  unfold Record.slRf₃ slRetire
  rw [hV]
  simp only [slRegroupNodes, List.map_nil, slRotItems, slCloseItems]
  rw [← hn]
  exact ⟨_, slJuxtStep_getElem ops _ _⟩

end Content

section Unrot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The merged face in the bare case with `W` unrotated is covered**, when the reading of `W` is its rest, the graft
at the hub carries no items, and the faces before the normal forms with `W` last are runs of the contour reading no
removed crossing with items below the first fresh key. -/
theorem shadedLeafOpAt_bare_unrotated {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = false) (hI : RunInv K r) (hS : SLShape r d) (hFS : SLFaceShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hcov : r.Covered Cat K) (hFC : FaceCover Cat K ({ r with program := r'.program } : Record))
    (hst : r.slStubsH d = []) (hseg : r.slSegR d = []) (hV : r.slV d = []) (hY : r.slY₀ d = []) (hA : r.slA d = [])
    (hWr : Record.faceReading (r.slW d) = r.slRho d) (hgh : (r.slGh d).ritems = [])
    (hpc : PiecesOK (treesState (r.slPreTrees d) (r.sbS₀ d)).cits (r.slPreX d))
    (hfree : ∀ g ∈ r.slPreX d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst)
    (hitems : ∀ g ∈ r.slPreX d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key < (r.sbS₀ d).2)
    (hI' : RunInv K r') (hon' : ∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p))
    (hP' : PlusInv Cat K r') :
    FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d)) := by
  have hS' : StageInv K letters r' := hI'.stageInv hon'
  have hread : Record.faceReading (r.slWx d) = (Record.faceReading (r.slW d)).map (r.slRR d) := by
    have e : Record.faceReading (r.slWx d) = r.slReading₀ d := rfl
    rw [e, Record.sl_reading₀_eq hI d hFS, hgh, hseg, hWr]
    simp
  have hW := shadedLeafOpAt_wCover ops test scale h hf hI hS hcnt hCat hNew hK hF hcov hFC hread hFS.W_lt hpc
    hfree hitems hst hI'
  obtain ⟨N, -, -, he, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
  have hlt' : faceOf r (r.graph.L d) < r'.faces.length := by rw [hfa, List.length_mapIdx]; exact hFS.W_lt
  obtain ⟨b, hb⟩ := Record.slCl_bare_juxt ops scale r d N hst hseg hV hY hA
  have hc : Record.faceContent r' (faceOf r (r.graph.L d)) = (r.slCl ops scale d N).2.1.node := by
    unfold Record.faceContent
    rw [hfa, List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hFS.W_lt), List.getElem_mapIdx, if_pos rfl]
    rfl
  refine shadedLeafOpAt_mergedCover_juxt hS' (hWL _) (hOW _) hP'.covered hlt' (b := b) ?_ hW
  rw [hc, he]; exact hb

end Unrot

end SymPlGH.Paper.Section14Record
