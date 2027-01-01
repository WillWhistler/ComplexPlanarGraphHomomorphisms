module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxLinkInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalReading
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLegs

/-!
# The final digon: the facts of the record with the closed tree of the hub as one tree (proof of Lemma 14.23, Step
'the wiring record' (d))

At a record of the run in the final digon with the leaf at `y`, the record after the first retirement with the closed
tree of the hub as one tree (`Record.slHubRec`) has the facts that put the closed tree of the hub into its box
(`slHubRec_link_inputs`): the closed tree at the place of the tree of `x`, distinct keys, the slots of the closed tree
on the program, every item of the one reading an item of the closed tree (the reading of `W` is the list of items of
the closed tree, `sl_final_reading`), fresh keys from the key bound of the first retirement on, the expansions of its
nodes, and the nodes of its items kept by the box.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The tree of `x` before its normal form has its slots on every program extending the program of the normal
forms**, when the readout leaves of the record are split. -/
theorem slTx_slotOK (hI : RunInv K r) (hR : r.ReadoutsSplit) {S : Record}
    (hext : ∃ more, S.program = r.slProgram d ++ more) : SlotOK S (r.slTx d) := by
  obtain ⟨more, hm⟩ := hext
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hle : (r.slProgram d).length ≤ S.program.length := by rw [hm, List.length_append]; omega
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit S.program := by
    intro u hu
    rw [hm, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hR u hu)
  exact slotOK_of_split _ (RTree.nodesBelow_le hle _ (Record.sl_slTx_below hI d))
    (RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d))

end Record

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the record with the closed tree of the hub as one tree for its box**, at a record of the run in
the final digon with the leaf at `y` and its readout leaves split (see the head of the file). -/
theorem slHubRec_link_inputs (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d)
    (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true) :
    (r.slHubRec ops scale r' d N).vertexTrees[(r.sbParts d).ix]? = some ((r.sbParts d).vx.1.1, r.slTh₀ d) ∧
      ((r.slHubRec ops scale r' d N).trees.flatMap RTree.keys).Nodup ∧
      SlotOK (r.slHubRec ops scale r' d N) (r.slTh₀ d) ∧
      (∀ f, f < (r.slHubRec ops scale r' d N).faces.length →
        ∀ it ∈ Record.faceReading ((r.slHubRec ops scale r' d N).faces.getD f ([], [], 0)), it.key ∈ (r.slTh₀ d).keys →
        ∃ it' ∈ (r.slTh₀ d).ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode) ∧
      (∀ j j', j < (r.slTh₀ d).ritems.length → j' < (r.slTh₀ d).ritems.length →
        r.slHubKf ops scale r' d N j = r.slHubKf ops scale r' d N j' → j = j') ∧
      (∀ j, j < (r.slTh₀ d).ritems.length →
        r.slHubKf ops scale r' d N j ∉ (r.slHubRec ops scale r' d N).trees.flatMap RTree.keys) ∧
      (∀ j, j < (r.slTh₀ d).ritems.length → ∀ f, f < (r.slHubRec ops scale r' d N).faces.length →
        ∀ it ∈ Record.faceReading ((r.slHubRec ops scale r' d N).faces.getD f ([], [], 0)),
          it.key ≠ r.slHubKf ops scale r' d N j) ∧
      Record.ExpOK Cat K (r.slHubRec ops scale r' d N) ∧
      (∀ (c p : ℕ), p ∈ Record.itemNodes ((r.slHubRec ops scale r' d N).treeBoxed (r.sbParts d).ix (r.slTh₀ d)
        (r.slHubKf ops scale r' d N) c) ↔ p ∈ Record.itemNodes (r.slHubRec ops scale r' d N)) := by
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  have hE := sl_sbE_ne hde hu ha
  obtain ⟨-, hkH, hkF⟩ := sl_hub_keys_facts (D := D) (K := K) (Kt := Kt) (letters := letters) (decs := decs)
    (PM := PM) ops scale x r r' d N hH ha hside
  set S := r.slHubRec ops scale r' d N with hSdef
  set F := r.slFin₁ ops scale r' d N with hFdef
  -- the closed tree at its place
  have hi : S.vertexTrees[(r.sbParts d).ix]? = some ((r.sbParts d).vx.1.1, r.slTh₀ d) := by
    show ((((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, .equality .nil)).set
      (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTh₀ d)))[(r.sbParts d).ix]? = _
    exact List.getElem?_set_self (by simpa [Record.sbRrTrees] using hS.ix_lt)
  -- the one reading is the list of items of the closed tree
  have hfaces : S.faces = [((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
      [r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d], (r.slRf₃ ops scale d N).2.node)] := rfl
  have hread : ∀ f, f < S.faces.length → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)),
      it ∈ (r.slTh₀ d).ritems := by
    intro f hf it hit
    rw [hfaces] at hf hit
    simp only [List.length_singleton, Nat.lt_one_iff] at hf
    subst hf
    simp only [List.getD_cons_zero, faceReading_single] at hit
    rwa [sl_final_reading hH ha hfin hside] at hit
  -- keys and the key bound of the first retirement
  have hpk := Record.slHubRec_perm ops scale r r' d N treeAdd_keys hside hS.ix_lt hS.ix_ne hI.stretchesKeyed.1 hE
  have hB0 : ∀ κ ∈ S.trees.flatMap RTree.keys, κ < F.sbKeyBound := fun κ hκ =>
    lt_foldr_max_succ _ κ (List.mem_append_left _ (hpk.subset hκ))
  have hBi : ∀ f, f < S.faces.length → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)),
      it.key < F.sbKeyBound := by
    intro f hf it hit
    have hmem : it ∈ F.allItems := mem_allItems_of_faceReading (r := F) (g := f) hit
    exact lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, hmem, rfl⟩))
  -- the slots of the closed tree
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hslot : SlotOK S (r.slTh₀ d) := by
    rw [Record.slTh₀_side_true r d hside hfin]
    exact Record.slTx_slotOK hI hR ⟨more, hmore⟩
  have hkf : ∀ j, r.slHubKf ops scale r' d N j = F.sbKeyBound + j := fun j => rfl
  refine ⟨hi, hkH, hslot, fun f hf it hit _ => ⟨it, hread f hf it hit, rfl, rfl⟩,
    fun j j' _ _ h => by rw [hkf, hkf] at h; omega,
    fun j _ hj => by rw [hkf] at hj; have := hB0 _ hj; omega,
    fun j _ f hf it hit he => by rw [hkf] at he; have := hBi f hf it hit; omega,
    ⟨hWL _, hOW _, wellTyped_congr_pe (r := r') rfl rfl hH'.1.typed, hcov'⟩,
    fun c p => Record.treeBoxed_itemNodes hi hkH p⟩

end Row

end SymPlGH.Paper.Section14Record
