module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubTreeBoxed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsCoarse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxPortsUnit

/-!
# The final digon: the ports of the target of the box of the hub (Lemma 14.39(d))

At a record of the run in the final digon with the leaf at `y`, the box of the hub reads its target port by port as
the closed tree `th₀` of the hub reads its items, below the cutoff of the normal form of the hub
(`slHubBox_ports`): in both forms of the box (`coarseBox_boxPorts`, `unitCoarse_boxPorts`), with the passages of the
crossings of `th₀` those of the record with `th₀` as one tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The box of the hub reads its target port by port as the closed tree of the hub reads its items** (see the
head of the file). -/
theorem slHubBox_ports (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hFC : Cat.FlatCat)
    (x : Input D) (r r' : Record) (d N N' : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    ∃ wp : ℕ → ℕ × Bool,
      Record.BoxPorts Cat (r.slHubRec ops scale r' d N) (r.slTh₀ d) wp (r.sbParts d).sLL.2.length ∧
      ∀ ta, (r.slHubRec ops scale r' d N).exprLegs K (r.slBoxH ops scale d N N').2.node = some ([], ta) →
        boxPortList (r.slTh₀ d) wp = Cat.ports (r.slHubRec ops scale r' d N).program ta := by
  have hI := hH.1
  obtain ⟨hi, hkeys, -⟩ :=
    slHubRec_link_inputs D Cat K Kt letters decs PM ops test scale hWL hOW x r r' d N hH ha hR hop hH' hcov' hfin hside
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨-, hcont, -, -, -⟩ := hAt.th₀_facts hfin hside
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hSp : (r.slHubRec ops scale r' d N).program = r'.program := rfl
  have hle : (r.slProgram d).length ≤ (r.slHubRec ops scale r' d N).program.length := by
    rw [hSp, hmore, List.length_append]; omega
  have hmem : r.slTh₀ d ∈ (r.slHubRec ops scale r' d N).trees :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩)
  have hlook := tree_lookup_of_mem hmem hkeys
  have hlt : ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slHubRec ops scale r' d N).program.length :=
    fun x hx => lt_of_lt_of_le (hcont x hx) hle
  have hwne : ∀ x ∈ (r.slTh₀ d).contour, (r.slHubRec ops scale r' d N).program.word x.1 ≠ [] :=
    fun x hx => hH'.1.wordsNonempty x.1 (hlt x hx)
  obtain ⟨m3, hm3⟩ := Record.slRf₃_prog ops scale r d N
  have hn₀ : (r.sbParts d).sLL.2.length ≤ (r.slRf₃ ops scale d N).1.program.length := by
    have := Record.sl_sLL_le hI d
    rw [hm3, List.length_append]; omega
  cases hne0 : (r.slHubTree d).isEmptyEquality
  · obtain ⟨hne, hnd0, hcl, hk, hmine, hRext, hT, hsome, hcol, hok, hw, -, -, hBk, -⟩ :=
      slHubBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    rw [slBoxH_eq ops scale r d N N' hne0]
    exact coarseBox_boxPorts ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
      (r.slRf₃ ops scale d N).1 hne hnd0 hcl hk hmine hRext hT hsome hcol hok hw hFC hBk hn₀ hwne hlook hlt
  · obtain ⟨hcs, hnd0, hk, hmine, hRext, hT, hsome, -⟩ :=
      slHubBox_unit_inputs D Cat K Kt letters decs PM ops test scale laws hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    rw [slBoxH_eq_unit ops scale r d N N' hne0]
    exact unitCoarse_boxPorts ops (r.slTh₀ d) (r.slStubs d) (r.slRf₃ ops scale d N).1 hcs hnd0 hk hmine hRext hT hsome
      hFC hH'.1.backward hn₀ hwne hlook hlt

end Row

end SymPlGH.Paper.Section14Record
