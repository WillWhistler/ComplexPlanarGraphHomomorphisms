module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxLinkInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs

/-!
# The runs of the shaded doubled leaf: the box regrouped along its output list, at a record of the run (proof of
Lemma 14.23, Lemma 14.39(d))

At a record of the run where the shaded doubled leaf applies, the box regrouped along its output list keeps the runs
of the diagram (`Record.slUncupped_regroup_run`), given the facts of the box: its content composed with the
identities on the nodes written for the output list, the lengths of the targets of the contents, a key absent from the
record, and the ports of the target of the box with the occurrences of its content chained to them. All other facts
come from the record of the run: the programs, the strings written by the move, the keys of the record before the box,
the items of the box face (`Record.slUncupped_hItems`, `Record.slUncupped_hkeyed`, `Record.slUncupped_hVfar`), the
nodes of the trees and the contents after the cups are absorbed (`Record.slUncupped_low`,
`Record.slUncupped_absent`), the ports of the items of the box face (`Record.slUncupped_portsX`,
`Record.slUncupped_portsY`) and the items of the closed tree of the leaf (`Record.slTu₀_nodes`,
`Record.slBox_occ_item`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Run

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box regrouped along its output list keeps the runs, at a record of the run** (see the head of the
file). -/
theorem Record.slUncupped_regroup_run (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hRS : r.ReadoutsSplit) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (htgt : (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d))
    -- the facts of the box
    {X : CExpr Pd.R.signature} {tX : List Item} {K₀ : ℕ}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale r' d N))
    (hT : (r.slUncupped ops scale r' d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale r' d N) (r.slCoarse ops scale d N).2.node X tX)
    (tgtLen : ∀ f < (r.slUncupped ops scale r' d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale r' d N).program)
        (Record.tagF Cat K (r.slUncupped ops scale r' d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale r' d N) f).length)
    (tgtLen' : (runTgt (Cat.plusProgram (r.slUncupped ops scale r' d N).program)
      (Record.tagF Cat K (r.slRegrouped ops scale r' d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slRegrouped ops scale r' d N) r.faces.length).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems (r.slUncupped ops scale r' d N))
    (hK₀r : ∀ p d', (K₀, p, d') ∉ Record.readoutItems (r.slUncupped ops scale r' d N))
    (hK₀s : ∀ f < (r.slUncupped ops scale r' d N).faces.length,
      ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale r' d N) f, t.1 ≠ K₀)
    {S : Record} (hSp : S.program = r'.program) {wp : ℕ → ℕ × Bool}
    (hP : Record.BoxPorts Cat S (r.slTu₀ d) wp (r.slCoarse ops scale d N).1.program.length) {W : List (ℕ × Bool)}
    (hW : boxPortList (r.slTu₀ d) wp = W)
    (hFr : ∀ q, q < (r.slCoarse ops scale d N).1.program.length →
      FreshRepX Cat r'.program (Record.tagF Cat K (r.slUncupped ops scale r' d N) r.faces.length) W
        (Cat.flatAddr r'.program q)) :
    Record.RunLink Cat K (r.slUncupped ops scale r' d N) (r.slRegrouped ops scale r' d N) := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  have hdarts : (r.stretches.map Prod.fst).Nodup := hI.stretchesKeyed.1
  have F := slUncupFacts_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp x r r' d N
    hH hA hfs hPG hFCG hop hH' hcov' hidx hdarts hE hkeys hitems hslot htgt
  have hRprog : ∃ more, r'.program = (r.slBoxR ops scale d N).1.program ++ more :=
    (Record.slBoxR_ext_out ops scale test hop hN).program
  have hRext := Record.slR_ext_sL ops scale hI hcs hRprog
  have hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems := by
    obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
    have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by
      rw [hMs]; simp only [List.mem_append] at hit ⊢; tauto
    simp only [List.mem_append] at this ⊢; tauto
  have hRP : (r.slProgram d).length ≤ r'.program.length := by
    obtain ⟨m₀, hm₀⟩ := hRprog
    obtain ⟨m₁, hm₁⟩ := slRegroupNodes_prog (r.slCoarse ops scale d N).1.program (r.slOutList d)
    obtain ⟨-, ⟨m₂, hm₂⟩⟩ := Record.slCoarse_good ops scale hI d N
    obtain ⟨m₃, hm₃⟩ := Record.slRf₂_prog_ex ops r d
    rw [hm₀, Record.slBoxR_program ops scale r d N hcs, hm₁, hm₂, hm₃]; simp
  obtain ⟨hlowC, hlowR⟩ := Record.slUncupped_low ops scale hI d N r'
  exact Record.slUncupped_regroup_runLink' ops scale r r' d N hcs hc hext hT hX tgtLen tgtLen' hK₀c hK₀r hK₀s
    hI.backward hI'.backward hF hRprog hRext (Record.slOutList_lt ops scale hI d N) (Record.slStretch_contour_lt hI d)
    (Record.slUncupped_hItems ops scale F hI h hseg hRP) (Record.slUncupped_hnode ops scale N hkeys)
    (Record.slUncupped_hkeyed ops scale F)
    hlowC hlowR
    (Record.slUncupped_absent ops scale hCat hNew hK hI hWE (Record.slBoxR_ext_out ops scale test hop hN)
      hI'.exprBackward hcov' hRext)
    (Record.slUncupped_hVfar ops scale F)
    (fun hs => Record.slUncupped_portsX (Cat := Cat) (N := N) ops scale hI h hkeys hs)
    (fun hs => Record.slUncupped_portsY (Cat := Cat) (N := N) ops scale hI h hkeys hs)
    (Record.slBox_occ_item hSp hP hW hFr) (Record.slTu₀_nodes hI d)

end Run

end SymPlGH.Paper.Section14Record
