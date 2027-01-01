module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupRun

/-!
# The runs of the shaded doubled leaf: the box regrouped, from the nodes before the normal forms (proof of Lemma 14.23)

The items `C_r` that the box face reads stand on nodes written before the normal forms (`Record.slBoxCr_node_lt`), so
no node from there on occurs at their ports (`Record.slCr_partB`). Hence the occurrences of the content of the box
need to be chained to its target only for the nodes before the normal forms (`Record.slUncupped_regroup_runLink_low`,
`Record.slUncupped_regroup_run_low`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

variable {r d} in
/-- **The items that the box face reads stand on nodes written before the normal forms.** -/
theorem slBoxCr_node_lt (hI : RunInv K r) : ∀ it ∈ r.slBoxCr d, it.node < (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨mP, hmP⟩, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hP : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmP]; simp
  have hsI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.sbParts d).sLL.2.length := fun p hp => by
    have := (Record.sb_sI_spec hI d).2.2 p hp
    rw [hmI]; simp only [List.length_append]; omega
  have hsL : ∀ p, some p ∈ (r.sbParts d).sL.1 → p < (r.sbParts d).sLL.2.length := fun p hp => by
    have := (Record.sb_sL_spec hI d).2.2 p hp
    rw [hmL]; simp only [List.length_append]; omega
  have htree : ∀ f ∈ r.sbJI d, ∀ it ∈ f.2.ritems, it.node < (r.sbParts d).sLL.2.length := fun f hf it hit => by
    have := (RTree.mem_ritems f.2 (Record.sb_JI_fine hI d f hf).1 it hit).2; omega
  have hside : ∀ c, ∀ it ∈ r.sbSide2b d c, it.node < (r.sbParts d).sLL.2.length := by
    intro c it hit
    unfold Record.sbSide2b at hit
    cases hp : (r.sbParts d).sI.1 with
    | none => rw [hp] at hit; simp at hit
    | some p =>
      rw [hp] at hit
      simp only [List.mem_singleton] at hit
      subst hit; exact hsI p hp
  intro it hit
  cases hs : r.graph.slSide d
  · rw [slBoxCr_x r d hs] at hit
    simp only [slNI, slFL] at hit
    rcases List.mem_append.mp hit with h | h
    · obtain ⟨it₀, h0, rfl⟩ := List.mem_map.mp h
      rw [slRl, relabel_node]
      rcases sbStretchNear_mem_ex _ _ _ it₀ h0 with ⟨f, hf, h'⟩ | h'
      · exact htree f (List.mem_append_right _ hf) it₀ h'
      · exact hsL _ (List.mem_of_mem_drop h')
    · obtain ⟨it₀, h0, rfl⟩ := List.mem_map.mp h
      rw [slRl, relabel_node]
      exact hsL _ (sbStretchFar_mem_ex _ _ _ it₀ h0)
  · rw [slBoxCr_y r d hs] at hit
    simp only [slLI, slB2] at hit
    rcases List.mem_append.mp hit with h | h
    · obtain ⟨it₀, h0, rfl⟩ := List.mem_map.mp h
      rw [slRl, relabel_node]
      unfold Record.sbLeftItems at h0
      obtain ⟨f, hf, h'⟩ := List.mem_flatMap.mp h0
      exact htree f (List.mem_filter.mp hf).1 it₀ h'
    · obtain ⟨it₀, h0, rfl⟩ := List.mem_map.mp h
      rw [slRl, relabel_node]
      exact hside true it₀ h0

variable {r d} in
/-- **No node written from the normal forms on occurs at the ports of the items that the box face reads.** -/
theorem slCr_partB (hI : RunInv K r) (hBR : Backward R.program) (hF : Cat.FlatCat) :
    ∀ q, (r.sbParts d).sLL.2.length ≤ q → q < R.program.length →
      ∀ w ∈ (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program),
        portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = [] := by
  intro q hq hqR w hw
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hw
  have hlt := slBoxCr_node_lt hI it hit
  exact portOccs_of_lt _ ((hF R.program hBR it.node (by omega) q hqR).2.2 (by omega))

/-- **The box regrouped along its output list keeps the runs of the diagram** (see the head of the file), from the
strings written by the move, the occurrences in the box chained to its target for the nodes before the normal
forms. -/
theorem slUncupped_regroup_runLink_low {X : CExpr P.R.signature} {tX : List Item} {K₀ : ℕ}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (tgtLen : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length)
    (tgtLen' : (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
      (Record.tagF Cat K (r.slRegrouped ops scale R d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slRegrouped ops scale R d N) r.faces.length).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems (r.slUncupped ops scale R d N))
    (hK₀r : ∀ p d', (K₀, p, d') ∉ Record.readoutItems (r.slUncupped ops scale R d N))
    (hK₀s : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale R d N) f, t.1 ≠ K₀)
    (hBr : Backward r.program) (hB : Backward R.program) (hF : Cat.FlatCat)
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
    (hRext : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
    (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
    (hStr : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < r.program.length)
    (hItems : ∀ it ∈ r.slBoxCr d ++ r.slVFar ops R d, it.node < R.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∧ it.sideCode < 2) ∨
        (∃ d', (it.key, it.node, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N) ∧ it.sideCode = 2)))
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₁, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) →
      ((κ, p₂) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₂, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length)[j]? = some (κ, c, k) → j = b + k)
    (hlowC : ∀ x ∈ Record.crossingItems (r.slUncupped ops scale R d N),
      x.2 < (r.slCoarse ops scale d N).1.program.length)
    (hlowR : ∀ x ∈ Record.readoutItems (r.slUncupped ops scale R d N),
      x.2.1 < (r.slCoarse ops scale d N).1.program.length)
    (habs : ∀ q, (r.slCoarse ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slUncupped ops scale R d N).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram R.program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) (Cat.flatAddr R.program q) B)
    (hVfar : (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
    (hx : r.graph.slSide d = false →
      (∀ f ∈ (r.sbParts d).I, f.1 = true →
        f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
          f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
      ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 →
        Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some false, p⟩) =
          (Cat.flatAddr R.program p, false) ∧
        Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some true, p⟩) =
          (Cat.flatAddr R.program p, true))
    (hy : r.graph.slSide d = true →
      (∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false →
        f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
          f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
      ∀ p, (r.sbParts d).sI.1 = some p → Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program
        (r.slRl d ⟨2 * r.sbKeyBound, some true, p⟩) = (Cat.flatAddr R.program p, true))
    (hXocc : ∀ q, q < (r.sbParts d).sLL.2.length →
      (∃ B, OccAt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.flatAddr R.program q) B) →
      ∃ it ∈ (r.slTu₀ d).ritems, ∃ b, portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
        (Cat.flatAddr R.program it.node, b) ≠ [])
    (hTu : ∀ it ∈ (r.slTu₀ d).ritems, it.node < r.program.length ∨
      (r.graph.slSide d = false ∧ (r.sbParts d).sI.1 = some it.node) ∨
      (r.graph.slSide d = true ∧ some it.node ∈ (r.sbParts d).sL.1))
    (hI : RunInv K r) :
    Record.RunLink Cat K (r.slUncupped ops scale R d N) (r.slRegrouped ops scale R d N) := by
  have hP := slCr_ports ops scale r R d N hBr hB hF hRext hStr hx hy
  have hn₀ : (r.slCoarse ops scale d N).1.program.length ≤ R.program.length := by
    obtain ⟨m, hm⟩ := hRprog
    have := slCoarse_le_slBoxR ops scale r d N hcs
    rw [hm]; simp; omega
  have hn₁ : (r.sbParts d).sLL.2.length ≤ R.program.length := by
    have h1 := Record.sl_sLL_le hI d
    obtain ⟨-, ⟨mc, hmc⟩⟩ := slCoarse_good ops scale hI d N
    obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
    have e1 := congrArg List.length hmc
    have e2 := congrArg List.length hm₂
    simp only [List.length_append] at e1 e2
    omega
  exact slUncupped_regroup_runLink ops scale r R d N hcs hc hext hT hX hB hF hRprog hDlt hItems hVfar hP.2
    (slCfine_lt r d hStr) hP.1 tgtLen tgtLen' hK₀c hK₀r hK₀s hnode hkeyed hlowC hlowR habs
    (fun q hqa hq hXq => by
      by_cases hql : q < (r.sbParts d).sLL.2.length
      · exact slCr_partA ops scale r R d N hBr hB hF hRext hStr hx hy hn₁ hXocc hTu q hqa hql hXq
      · exact slCr_partB ops scale R N hI hB hF q (by omega) (by omega))

end Record

section Run

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box regrouped along its output list keeps the runs, at a record of the run**, the ports of the target of the
box given for the nodes before the normal forms (see the head of the file). -/
theorem Record.slUncupped_regroup_run_low (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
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
    (hP : Record.BoxPorts Cat S (r.slTu₀ d) wp (r.sbParts d).sLL.2.length) {W : List (ℕ × Bool)}
    (hW : boxPortList (r.slTu₀ d) wp = W)
    (hFr : ∀ q, q < (r.sbParts d).sLL.2.length →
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
  exact Record.slUncupped_regroup_runLink_low ops scale r r' d N hcs hc hext hT hX tgtLen tgtLen' hK₀c hK₀r hK₀s
    hI.backward hI'.backward hF hRprog hRext (Record.slOutList_lt ops scale hI d N) (Record.slStretch_contour_lt hI d)
    (Record.slUncupped_hItems ops scale F hI h hseg hRP) (Record.slUncupped_hnode ops scale N hkeys)
    (Record.slUncupped_hkeyed ops scale F)
    hlowC hlowR
    (Record.slUncupped_absent ops scale hCat hNew hK hI hWE (Record.slBoxR_ext_out ops scale test hop hN)
      hI'.exprBackward hcov' hRext)
    (Record.slUncupped_hVfar ops scale F)
    (fun hs => Record.slUncupped_portsX (Cat := Cat) (N := N) ops scale hI h hkeys hs)
    (fun hs => Record.slUncupped_portsY (Cat := Cat) (N := N) ops scale hI h hkeys hs)
    (Record.slBox_occ_item hSp hP hW hFr) (Record.slTu₀_nodes hI d) hI

end Run

end SymPlGH.Paper.Section14Record
