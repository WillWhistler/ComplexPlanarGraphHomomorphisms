module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubBoxFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedOfBox

/-!
# The final digon: the closed tree of the hub put into its box (Lemma 14.39(d))

At a record of the run in the final digon with the leaf at `y`, the box of the hub is the box of the closed tree `th₀`
of the hub regrouped along its contour with its cups, or the box with no legs when the tree of the hub in normal form
is the empty equality tensor (`slBoxH_eq`, `slBoxH_eq_unit`). With the facts of the record with `th₀` as one tree
(`slHubRec_link_inputs`), the facts of the box (`slHubBox_coarse_inputs`, `slHubBox_unit_inputs`), and the facts of
the box at the nodes from the cutoff `n₀` of the normal form of the hub on (`SLHubBoxAt`: the ports of the target of
the box, the maps of the ports of the tree of the hub, the chains of the nodes from `n₀` on, the codes of the markers
and the absence of the letters from `n₀` on), putting `th₀` into the box keeps the runs (`slHubTreeBoxed_of`).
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

/-- **The facts of the box of the hub when its tree in normal form is the empty equality tensor.** -/
theorem slHubBox_unit_inputs (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N N' : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (hu : (r.slHubTree d).isEmptyEquality = true) :
    (r.slTh₀ d).clearStubs.contour = [] ∧
      (∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slRf₃ ops scale d N).1.program.length) ∧
      (r.slTh₀ d).keys.Nodup ∧
      (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTh₀ d).keys)) = (r.slTh₀ d).deadCross ∧
      (unitCoarse ops (r.slTh₀ d) (r.slStubs d) (r.slRf₃ ops scale d N).1).1.Extends (r.slHubRec ops scale r' d N) ∧
      (r.slHubRec ops scale r' d N).WellTyped K ∧
      (∀ j, j < (r.slHubRec ops scale r' d N).exprs.length → ∃ x, Record.plusAt Cat
        (Cat.legTag (r.slHubRec ops scale r' d N).program) K (r.slHubRec ops scale r' d N) j = some x) ∧
      WidthOK Cat (r.slHubRec ops scale r' d N).program (r.slTh₀ d) := by
  have hI := hH.1
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit⟩ := hAt.hub_box laws hBF hfin hside hN'
  obtain ⟨hTb0, hcont, -, hk, hmine⟩ := hAt.th₀_facts hfin hside
  obtain ⟨m3, hm3⟩ := Record.slRf₃_prog ops scale r d N
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨hX, -⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
    (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hSext : (r.slBoxH ops scale d N N').1.Extends r' := by
    obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hX
    exact ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  have hUext : (unitCoarse ops (r.slTh₀ d) (r.slStubs d) (r.slRf₃ ops scale d N).1).1.Extends r' := by
    have h := hSext; rw [slBoxH_eq_unit ops scale r d N N' hu] at h; exact h
  have hT : (r.slHubRec ops scale r' d N).WellTyped K := wellTyped_congr_pe (r := r') rfl rfl hH'.1.typed
  have hExp : Record.ExpOK Cat K (r.slHubRec ops scale r' d N) := ⟨hWL _, hOW _, hT, hcov'⟩
  have hSp : (r.slHubRec ops scale r' d N).program = r'.program := rfl
  have hle : (r.slProgram d).length ≤ (r.slHubRec ops scale r' d N).program.length := by
    rw [hSp, hmore, List.length_append]; omega
  have hth : r.slTh₀ d = r.slTx d := Record.slTh₀_side_true r d hside hfin
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit (r.slHubRec ops scale r' d N).program := by
    intro u hu'
    rw [hSp, hmore, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hR u hu')
  have hRs₀ : (r.slTh₀ d).ReadoutsSplit (r.slHubRec ops scale r' d N).program := by
    rw [hth]; exact RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d)
  refine ⟨hunit hu, fun x hx => ?_, hk, hmine, ?_, hT, fun j hj => ?_,
    widthOK_of_split _ (RTree.nodesBelow_le hle _ hTb0) (fun o ho => (hRs₀ o ho).2)⟩
  · have := hcont x hx; rw [hm3, List.length_append]; omega
  · obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hUext
    exact ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩
  · obtain ⟨src, tgt, hl, -⟩ := hT j hj
    exact ⟨_, hExp.plusAt hl⟩

/-- **The facts of the box of the hub at the nodes from the cutoff of the normal form of the hub on**, at the records
of the run in the final digon with the leaf at `y`: the cutoff `n₀` is the length of the program handed to the normal
form of the tree of the hub; the ports of the target of the box are read item by item; when the tree of the hub in
normal form is not the empty equality tensor, its maps of ports to the regrouped nodes and back; the chains of the
nodes from `n₀` on through the box; the codes of the markers of the box; and no letter from `n₀` on in the faces, the
box or at the nodes of the items. -/
def SLHubBoxAt : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true → r.graph.slSide d = true →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
    ∃ wp : ℕ → ℕ × Bool,
      Record.BoxPorts Cat (r.slHubRec ops scale r' d N) (r.slTh₀ d) wp (r.sbParts d).sLL.2.length ∧
      (∀ ta, (r.slHubRec ops scale r' d N).exprLegs K (r.slBoxH ops scale d N N').2.node = some ([], ta) →
        boxPortList (r.slTh₀ d) wp = Cat.ports (r.slHubRec ops scale r' d N).program ta) ∧
      ((r.slHubTree d).isEmptyEquality = false →
        (∀ q, q < (r.sbParts d).sLL.2.length → ∀ l, (r.slHubTree d).items = some l →
          PortMap Cat (r.slHubRec ops scale r' d N).program
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
            (Cat.ports (r.slHubRec ops scale r' d N).program (dualItems l))
            ((slRegroupNodes (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N'
                (r.slRf₃ ops scale d N).1).1.program (r.slTh₀ d).clearStubs.contour.reverse).1.map
              fun q' => (Cat.flatAddr (r.slHubRec ops scale r' d N).program q', false))) ∧
        (∀ q, q < (r.sbParts d).sLL.2.length → ∀ l, (r.slHubTree d).items = some l →
          PortMap Cat (r.slHubRec ops scale r' d N).program
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
            ((slRegroupNodes (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N'
                (r.slRf₃ ops scale d N).1).1.program (r.slTh₀ d).clearStubs.contour.reverse).1.map
              fun q' => (Cat.flatAddr (r.slHubRec ops scale r' d N).program q', false))
            (Cat.ports (r.slHubRec ops scale r' d N).program (dualItems l)))) ∧
      (PlusRunInvW Cat K (r.slHubRec ops scale r' d N) → ∀ π,
        Record.TreeBox Cat K (r.slHubRec ops scale r' d N) (r.slHubBoxed ops scale r' d N N') (r.slTh₀ d)
          (r.slHubKf ops scale r' d N) π →
        ∀ q, (r.sbParts d).sLL.2.length ≤ q → q < (r.slHubRec ops scale r' d N).program.length → ∀ B B',
          Record.WBlockAt Cat K (r.slHubBoxed ops scale r' d N N') q B →
          Record.WBlockAt Cat K (r.slHubBoxed ops scale r' d N N') q B' →
          Record.WChainLinked Cat K (r.slHubBoxed ops scale r' d N N') q B B') ∧
      (∀ e e', e ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) →
        e' ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) →
        e.2.1 = e'.2.1 → e = e') ∧
      (∀ f, f < (r.slHubRec ops scale r' d N).faces.length →
        ∀ e ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N)
          (Record.faceContent (r.slHubRec ops scale r' d N) f)),
        ∀ e' ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node),
          e.2.1 ≠ e'.2.1) ∧
      (∀ q, (r.sbParts d).sLL.2.length ≤ q →
        (∃ c o, (r.slHubRec ops scale r' d N).program.getD q .empty = .letter c o) →
        (∀ f, f < (r.slHubRec ops scale r' d N).faces.length → ∀ p x,
          ¬ OccLetter (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
            (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (Record.faceContent (r.slHubRec ops scale r' d N) f))
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) p x) ∧
        (∀ B, ¬ OccAtO Cat (r.slHubRec ops scale r' d N).program
          (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) 0
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) B) ∧
        (∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems (r.slHubRec ops scale r' d N)) ∨
            (∃ κ d', (κ, p', d') ∈ Record.readoutItems (r.slHubRec ops scale r' d N)) ∨
            ∃ j, j < (r.slTh₀ d).ritems.length ∧ p' = (tItem (r.slTh₀ d) j).node) →
          ∀ b, portOccs (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
            (Cat.flatAddr (r.slHubRec ops scale r' d N).program p', b) = []))

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The box of the closed tree of the hub is a step of the row** (see the head of the file). -/
theorem slHubTreeBoxed_of (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hla : Cat.LettersApart) (htr : Cat.TransColour)
    (hFC : Cat.FlatCat) (hAt : SLHubBoxAt D Cat K Kt letters decs PM ops test scale) :
    SLHubTreeBoxed D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  have hI := hH.1
  obtain ⟨hi, hkeys, hslot, hread, hinj, hfk, hfr, hE, hnodes⟩ :=
    slHubRec_link_inputs D Cat K Kt letters decs PM ops test scale hWL hOW x r r' d N hH ha hR hop hH' hcov' hfin hside
  obtain ⟨wp, hP, hW, hshape, hNch, hcbox, hcdisj, hnew⟩ :=
    hAt x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hn₀ : (r.sbParts d).sLL.2.length ≤ (r.slHubRec ops scale r' d N).program.length := by
    have h1 := Record.sl_sLL_le hI d
    show _ ≤ r'.program.length
    rw [hmore, List.length_append]; omega
  unfold Record.slHubBoxed
  cases hne0 : (r.slHubTree d).isEmptyEquality
  · -- the box regrouped along the contour of the closed tree
    obtain ⟨hne, hnd0, hcl, hk, hmine, hRext, hT, hsome, hcol, hok, hw, hw₀, hnorm, hBk, hcov⟩ :=
      slHubBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    obtain ⟨hM, hM'⟩ := hshape hne0
    have hns : (r.slHubTree d).ReadoutsNodeShape (r.slHubRec ops scale r' d N).program :=
      Record.slHubTree_readoutsNodeShape hI hR hNS d ⟨more, hmore⟩
    have hbox := coarseBox_treeBoxed_inputs (Cat := Cat) ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
      (r.slStubs d) (r.slRf₃ ops scale d N).1 hne hnd0 hcl hk hmine hRext hT hsome hcol hok hw hw₀ hnorm hFC hBk
      hcov hns hn₀ hM hM'
    rw [← slBoxH_eq ops scale r d N N' hne0] at hbox
    exact Record.treeBoxed_runLink_of_box hi hkeys hslot hBk hread hinj hfk hfr hla htr hE (hnodes _) hn₀ hbox wp hP
      hW hNch hcbox hcdisj hnew
  · -- the box with no legs
    obtain ⟨hcs, hnd0, hk, hmine, hRext, hT, hsome, hw₀⟩ :=
      slHubBox_unit_inputs D Cat K Kt letters decs PM ops test scale laws hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    obtain ⟨xb, ta, hx, hs, hwb, hF, hRr, hG⟩ := unitCoarse_facts (Cat := Cat) ops (r.slTh₀ d) (r.slStubs d)
      (r.slRf₃ ops scale d N).1 hcs hnd0 hk hmine hRext hT hsome hw₀ hn₀
    have hbox := treeBoxed_inputs_of_facts hn₀ hx hs hwb hF hRr hG
    rw [← slBoxH_eq_unit ops scale r d N N' hne0] at hbox
    exact Record.treeBoxed_runLink_of_box hi hkeys hslot hH'.1.backward hread hinj hfk hfr hla htr hE (hnodes _) hn₀
      hbox wp hP hW hNch hcbox hcdisj hnew

end Row

end SymPlGH.Paper.Section14Record
