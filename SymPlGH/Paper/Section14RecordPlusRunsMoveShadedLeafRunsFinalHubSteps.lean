module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubPipe
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubSpot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalLayout

/-!
# The final digon: the steps of the box of the hub (Lemma 14.39(d))

At a record of the run in the final digon, with the keys of the trees around the box of the hub distinct
(`SLHubKeys`) and the box of the closed tree of the hub as a step of the row (`SLHubTreeBoxed`), the re-noding of the
fresh crossings of the hub is a step of the row too (`Record.slHubBoxed_renodeLink`): the pipeline facts of the box
come from the final digon (`SlAt.hub_pipe`), the reading of `W` from `sl_final_reading` and the trees from
`sl_final_layout`. So the steps of the box of the hub hold (`slHubBoxSteps_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Steps

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The keys around the box of the hub are distinct**: those of the closed tree of the hub, of the trees of the
record with it as one tree, and of the trees after the first retirement. -/
def SLHubKeys : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
    Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' → r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      (r.slTh₀ d).keys.Nodup ∧ ((r.slHubRec ops scale r' d N).trees.flatMap RTree.keys).Nodup ∧
        ((r.slFin₁ ops scale r' d N).trees.flatMap RTree.keys).Nodup

/-- **The box of the closed tree of the hub is a step of the row.** -/
def SLHubTreeBoxed : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      Record.RunLink Cat K (r.slHubRec ops scale r' d N) (r.slHubBoxed ops scale r' d N N')

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The steps of the box of the hub** (see the head of the file). -/
theorem slHubBoxSteps_of (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hKeys : SLHubKeys D Cat K Kt letters decs PM ops test scale)
    (hTB : SLHubTreeBoxed D Cat K Kt letters decs PM ops test scale) :
    SLHubBoxSteps D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨hk, hkT, hk₁⟩ := hKeys x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN'
  refine ⟨hk₁, hTB x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN', ?_⟩
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  have h4 : r.graph.count = 4 := by
    obtain ⟨-, hg, -, -, hcase'⟩ := shadedLeafOp_some ops test scale hop
    have hvt : r'.vertexTrees = [] := by
      rcases hcase' with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
      · exact hv
      · rw [hfin] at hf'; cases hf'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
    have h0 := count_zero_of_denotes hden' hu' hvt
    have := slCode_count hde ha
    rw [← hg, h0] at this; omega
  obtain ⟨h2, hst⟩ := sl_final_layout hde hu hI ha hfin h4
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, hbox, hbe, hc₀⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨hX, ⟨more, hmore⟩⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
    (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hSext : (r.slBoxH ops scale d N N').1.Extends r' := by
    obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hX
    exact ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  exact Record.slHubBoxed_renodeLink ops scale r r' d N N' hCat hNew hK hF h2 hS.ix_lt hS.iy_lt hS.ix_ne hst
    (sl_final_reading hH ha hfin hside) hk hkT hc₀ hSext ⟨more, by rw [hp']; exact hmore⟩
    (slRetBox_wlpGood hbox) hok.sound.1 hbe hbox.sound.1 hI'.backward hI'.exprBackward hcov'

end Steps

end SymPlGH.Paper.Section14Record
